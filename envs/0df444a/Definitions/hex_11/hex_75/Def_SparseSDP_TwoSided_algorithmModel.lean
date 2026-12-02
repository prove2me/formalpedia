-- Prove2me | Definitions.hex_11.hex_75.Def_SparseSDP_TwoSided_algorithmModel
-- name    : SparseSDP_TwoSided_algorithmModel
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-02T15:46:42.174364+00:00
-- url     : https://prove2.me/theorems/1175978f-9709-5fd3-b3f2-ba61918e910e
-- title:
--   Algorithm 7: the pure tape-driven trajectory model
-- statement:
--   This module specifies the exact value and tape-position evolution of Algorithm 7 after erasing its operation counter and replacing sparse row implementations by their represented matrices. In each round starting at cursor $c$, the categorical constraint draw uses slot $c$, the normalized Gaussian direction uses slots $c+1,\ldots,c+d$, and coordinate sampling uses slot $c+d+1$. Thus the next round starts at
--
--   $$
--   c'=c+d+2.
--   $$
--
--   The model retains the same Hamiltonian count/dense representation, exponential-weights update, canonical Lánczos response, clipping, and round records as the charged program. It is a deterministic function of the supplied tape. A separate correctness theorem identifies it with the concrete program for every row reader satisfying its specification. The model supports proofs of finite-prefix dependence, conditional laws, and operation-count invariants without altering the original solver.
-- source:
--   Brandão, Dalzell, Gilyén, Vasconcelos, Solving Sparse SDPs in Sublinear Time, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/197.pdf, Algorithm 7, p. 46, Eqs. (248), (350)–(352), pp. 50, 61–62; operational model of the published Prog and tape implementation.

import Mathlib
import Definitions.hex_ff.hex_66.Def_SparseSDP_TwoSided_Trajectory
open Matrix
namespace SparseSDP.TwoSided.Model
abbrev State (d k : ℕ) := Vec k × HRep d k × List (Round d k)

noncomputable def catScan {k : ℕ} (w : Vec k) (rr : ℝ) :
    List (Fin k) → ℝ × Fin k → (ℝ × Fin k) × ℕ
  | [],st => (st,0)
  | i::xs,st =>
    if rr < st.1+w i then ((st.1+w i,i),1)
    else let out := catScan w rr xs (st.1+w i,st.2); (out.1,out.2+1)


noncomputable def catChoice {k : ℕ} [NeZero k] (w : Vec k) (v : unitInterval) : Fin k :=
  (catScan w (v.val * ∑ i,w i) (List.finRange k) (0,0)).1.2


def gaussianBlock (d cur : ℕ) (tape : Tape) : Vec d := fun i => (tape (cur+i.val)).1


noncomputable def pushRepModel {d k : ℕ} (M : Fin k → Mat d) (a : ℝ) (rep : HRep d k) (J : Fin k) : HRep d k :=
  ⟨Function.update rep.cnt J (rep.cnt J+1),if rep.cnt J=0 then J::rep.S else rep.S,
    rep.dense.map (fun H => H+a • M J)⟩


noncomputable def prepRepModel {d k : ℕ} (M : Fin k → Mat d) (a : ℝ) (s idx : ℕ)
    (rep : HRep d k) : HRep d k :=
  if rep.dense.isNone ∧ d ≤ s*min idx k then
    {rep with dense := some (rep.S.map (fun j => (a*rep.cnt j) • M j)).sum}
  else rep


noncomputable def roundModel {d k : ℕ} [NeZero d] [NeZero k]
    (P : Consts) (M : Fin k → Mat d) (s : ℕ) (ω R r : ℝ) (T : ℕ) (δ ηX B ηy : ℝ)
    (idx : ℕ) (st : State d k) (tape : Tape) (cur : ℕ) : State d k :=
  let rep := prepRepModel M r s idx st.2.1
  let H := ((st.2.2.map (fun x => x.J)).map (fun j => r • M j)).sum
  let p := softmaxV (-ηy • st.1)
  let J := catChoice p (tape cur).2
  let u := sphereNormalize (gaussianBlock d (cur+1) tape)
  let kt := kRound P d T r ω δ (idx+1)
  let ψ := sphereNormalize (lanczosExp ((ηX/2) • H) u kt)
  let I := catChoice (fun i => ψ i^2) (tape (cur+1+d)).2
  let c := fun j => clip B (R*((M j *ᵥ ψ) I/ψ I))
  (c+st.1,pushRepModel M r rep J,st.2.2++[⟨p,J,u,kt,ψ,I,c⟩])


noncomputable def runRoundModels {d k : ℕ} [NeZero d] [NeZero k]
    (P : Consts) (M : Fin k → Mat d) (s : ℕ) (ω R r : ℝ) (T : ℕ) (δ ηX B ηy : ℝ) :
    List ℕ → State d k → Tape → ℕ → State d k
  | [],st,_,_ => st
  | idx::xs,st,tape,cur => runRoundModels P M s ω R r T δ ηX B ηy xs
      (roundModel P M s ω R r T δ ηX B ηy idx st tape cur) tape (cur+d+2)


noncomputable def algModel {d k : ℕ} [NeZero d] [NeZero k]
    (P : Consts) (M : Fin k → Mat d) (s : ℕ) (ω R r : ℝ) (T : ℕ) (δ : ℝ) (tape : Tape) (cur : ℕ) : Alg7Out d k :=
  let st := runRoundModels P M s ω R r T δ (etaX d T r ω) (clipLevel P k d T R ω δ)
    (etaY P k d T R ω δ) (List.range T) (0,⟨0,[],none⟩,[]) tape cur
  ⟨st.2.2,st.2.1⟩


end SparseSDP.TwoSided.Model


