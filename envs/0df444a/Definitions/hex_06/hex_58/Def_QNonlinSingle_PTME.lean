-- Prove2me | Definitions.hex_06.hex_58.Def_QNonlinSingle_PTME
-- name    : QNonlinSingle_PTME
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:50.52867+00:00
-- url     : https://prove2.me/theorems/06589f21-7e0d-5aa0-88b4-f2e403c3471f
-- title:
--   Partial transpose, ζ^PT_k, the swap POVM, the signed collision estimator and Algorithm 2
-- statement:
--   Subsystem $A=A_1A_2$ has $n_{A_1}+n_B$ qubits and $B$ has $n_B$ qubits: $d_{A_1}=2^{n_{A_1}}$, $d_{A_2}=d_B=2^{n_B}$, $d_A=d_{A_1}d_B$ (`dimA`), so $d_A\ge d_B$; operators on $\mathcal H_A\otimes\mathcal H_B$ (`OpAB`) are indexed by $[d_A]\times[d_B]$ and `splitA` splits an $A$ index into its $A_1$ and $A_2$ parts.
--
--   - `partialTransposeB ρ` $=\rho^{\top_B}$ (transpose in the computational basis of $B$); `ptMoment ρ k` $=p^{PT}_k=\operatorname{tr}[(\rho^{\top_B})^k]$.
--   - `ptPermOp π` $=(R_\pi)_A\otimes(R_\pi^\top)_B$ on $(\mathcal H_A\otimes\mathcal H_B)^{\otimes k}$; `zetaPT ρ k` $=\zeta^{PT}_k=\frac1{k!}\sum_{\pi\in S_k}\operatorname{tr}\{\rho^{\otimes k}[(R_\pi)_A\otimes(R_\pi^\top)_B]\}$ (16).
--   - `ptmePovm (b,r)` $=|b\rangle\langle b|_{A_1}\otimes G_r$ with $G_\pm=(I\pm S)/2$, $S$ the swap of $A_2$ and $B$; `sgn` maps $r$ (a Boolean) to $\pm1$; `ptmeProb ρ U (b,r)` $=\operatorname{tr}[\rho_U(|b\rangle\langle b|_{A_1}\otimes G_r)]$, $\rho_U=(U\otimes I_B)\rho(U\otimes I_B)^\dagger$ (S108). `ptmeSetting`, `ptmeLaw` are the setting and data laws.
--   - `Lamhat k x` $=\hat\Lambda^U_k=\binom{N_M}{k}^{-1}\frac{d_A^k}{k!\,d_{A_1}}\sum_{i_1<\cdots<i_k}(\hat r_{i_1}\cdots\hat r_{i_k})\mathbb 1\{\hat b_{i_1}=\cdots=\hat b_{i_k}\}$ (15), (S106); `zetaPTHat ω k` $=\frac1{N_U}\sum_s\hat\Lambda^{U_s}_k$; `pPTHat ω k` = `invZeta (zetaPTHat ω) k` (Step 11: the inversion of the cycle-type expansion of $\zeta^{PT}_k$ in the PT moments, Eq. (17)).
--   - `ptAncExtend ρ ρ_a` $=\rho_{AB}\otimes\rho_a$ with $n_a$ ancilla qubits joined to $A$ (to its part $A_1$, so $A_2$ still matches $B$).
-- source:
--   arXiv:2605.09958v2, p. 4; Eqs. (15)–(17) and Algorithm 2, pp. 6–7; SM (S106)–(S108), (S116), pp. 19–21 (PDF 29–31)

import Mathlib
import Definitions.hex_e8.hex_5d.Def_RandomGateDesign_MasterBound_Moments
import Definitions.hex_54.hex_8d.Def_QNonlinSingle_Basic
import Definitions.hex_e1.hex_a2.Def_QNonlinSingle_Experiment
import Definitions.hex_4e.hex_f8.Def_QNonlinSingle_CBNE

open MeasureTheory Matrix

noncomputable section

namespace QNonlinSingle

open RandomGateDesign.MasterBound

/-! The PTME protocol (arXiv:2605.09958v2, pp. 4, 6–7: Eqs. (15)–(17), Algorithm 2;
SM Sec. S5, Eqs. (S106)–(S108), (S116)). Subsystem `A = A₁A₂` has `n_{A₁} + n_B` qubits and
`B` has `n_B` qubits, so `d_{A₂} = d_B` and `d_A = d_{A₁} d_B ≥ d_B`; the joint basis is
`Fin d_A × Fin d_B`, and an `A`-index splits as `(a₁, a₂) ∈ Fin d_{A₁} × Fin d_B`. -/

/-- `d_A = d_{A₁} d_{A₂}` with `d_{A₁} = 2^{n_{A₁}}`, `d_{A₂} = d_B = 2^{n_B}`. -/
abbrev dimA (nA1 nB : ℕ) : ℕ := 2 ^ nA1 * 2 ^ nB

/-- Operators on `H_A ⊗ H_B`. -/
abbrev OpAB (nA1 nB : ℕ) := Matrix (Fin (dimA nA1 nB) × Fin (2 ^ nB))
  (Fin (dimA nA1 nB) × Fin (2 ^ nB)) ℂ

/-- Splitting of an `A` index into its `A₁` and `A₂` parts. -/
def splitA (nA1 nB : ℕ) : Fin (dimA nA1 nB) ≃ Fin (2 ^ nA1) × Fin (2 ^ nB) :=
  finProdFinEquiv.symm

/-- `r̂ ∈ {+1, −1}`, encoded by a Boolean (`true ↦ +1`, `false ↦ −1`). -/
def sgn (r : Bool) : ℝ := if r then 1 else -1

/-- The partial transpose `ρ^{⊤_B}` in the computational basis of `B`. -/
def partialTransposeB {nA1 nB : ℕ} (ρ : OpAB nA1 nB) : OpAB nA1 nB :=
  fun x y => ρ (x.1, y.2) (y.1, x.2)

/-- The PT moment `p^{PT}_k = tr[(ρ^{⊤_B})^k]`. -/
def ptMoment {nA1 nB : ℕ} (ρ : OpAB nA1 nB) (k : ℕ) : ℝ :=
  moment (partialTransposeB ρ) k

/-- `(R_π)_A ⊗ (R_π^⊤)_B` on `(H_A ⊗ H_B)^{⊗k}`. -/
def ptPermOp {nA1 nB k : ℕ} (π : Equiv.Perm (Fin k)) :
    Matrix (Fin k → Fin (dimA nA1 nB) × Fin (2 ^ nB))
      (Fin k → Fin (dimA nA1 nB) × Fin (2 ^ nB)) ℂ :=
  fun x y => permOp π (fun l => (x l).1) (fun l => (y l).1) *
    permOp π (fun l => (y l).2) (fun l => (x l).2)

/-- `ζ^{PT}_k = (1/k!) Σ_{π ∈ S_k} tr{ρ^{⊗k} [(R_π)_A ⊗ (R_π^⊤)_B]}` (Eq. (16)); real part. -/
def zetaPT {nA1 nB : ℕ} (ρ : OpAB nA1 nB) (k : ℕ) : ℝ :=
  ((k.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin k),
    (tensorProd (fun _ => ρ) * ptPermOp (nA1 := nA1) (nB := nB) π).trace).re

/-- The POVM element `|b⟩⟨b|_{A₁} ⊗ G_r`, `G_± = (I ± S)/2` with `S` the swap of `A₂` and `B`. -/
def ptmePovm {nA1 nB : ℕ} (x : Fin (2 ^ nA1) × Bool) : OpAB nA1 nB :=
  fun p q =>
    if (splitA nA1 nB p.1).1 = x.1 ∧ (splitA nA1 nB q.1).1 = x.1 then
      ((if (splitA nA1 nB p.1).2 = (splitA nA1 nB q.1).2 ∧ p.2 = q.2 then 1 else 0) +
        (sgn x.2 : ℂ) * (if (splitA nA1 nB p.1).2 = q.2 ∧ p.2 = (splitA nA1 nB q.1).2
          then 1 else 0)) / 2
    else 0

/-- Born probability (S108) of the outcome `(b̂, r̂)` after `U ⊗ I_B`:
`tr[ρ_U (|b⟩⟨b|_{A₁} ⊗ (I ± S)/2)]`, `ρ_U = (U ⊗ I_B) ρ (U ⊗ I_B)†`. -/
def ptmeProb {nA1 nB : ℕ} (ρ : OpAB nA1 nB) (V : U (dimA nA1 nB))
    (x : Fin (2 ^ nA1) × Bool) : ℝ :=
  let W : OpAB nA1 nB := Matrix.kroneckerMap (· * ·) (V : Matrix (Fin (dimA nA1 nB))
    (Fin (dimA nA1 nB)) ℂ) (1 : Matrix (Fin (2 ^ nB)) (Fin (2 ^ nB)) ℂ)
  (W * ρ * star W * ptmePovm x).trace.re

/-- Law of one PTME setting: `U ∼ ν` on `H_A` and `N_M` outcomes `(b̂_i, r̂_i)`. -/
def ptmeSetting {nA1 nB : ℕ} (ν : Measure (U (dimA nA1 nB))) (ρ : OpAB nA1 nB) (NM : ℕ) :
    Measure (U (dimA nA1 nB) × (Fin NM → Fin (2 ^ nA1) × Bool)) :=
  settingLaw ν (ptmeProb ρ) NM

/-- Law of the PTME data with `N_U` settings and `N_M` shots per setting. -/
def ptmeLaw {nA1 nB : ℕ} (ν : Measure (U (dimA nA1 nB))) [SigmaFinite ν] (ρ : OpAB nA1 nB)
    (NU NM : ℕ) :
    Measure ((Fin NU → U (dimA nA1 nB)) × (Fin NU → Fin NM → Fin (2 ^ nA1) × Bool)) :=
  experimentLaw ν (ptmeProb ρ) NU NM

/-- The signed collision estimator (15)/(S106):
`Λ̂^U_k = binom(N_M,k)^{-1} d_A^k/(k! d_{A₁}) Σ_{i₁<⋯<i_k} (r̂_{i₁}⋯r̂_{i_k}) 1{b̂_{i₁} = ⋯ = b̂_{i_k}}`. -/
def Lamhat {nA1 nB NM : ℕ} (k : ℕ) (x : Fin NM → Fin (2 ^ nA1) × Bool) : ℝ :=
  ((NM.choose k : ℝ))⁻¹ * ((dimA nA1 nB : ℝ) ^ k / ((k.factorial : ℝ) * (2 ^ nA1 : ℝ))) *
    ∑ S ∈ kSubsets NM k,
      (∏ i ∈ S, sgn (x i).2) * (if AllEqualOn (fun i => (x i).1) S then 1 else 0)

/-- `ζ̂^{PT}_k = (1/N_U) Σ_s Λ̂^{U_s}_k` (Step 10 of Algorithm 2). -/
def zetaPTHat {nA1 nB NU NM : ℕ}
    (ω : (Fin NU → U (dimA nA1 nB)) × (Fin NU → Fin NM → Fin (2 ^ nA1) × Bool)) (k : ℕ) : ℝ :=
  (NU : ℝ)⁻¹ * ∑ s, Lamhat (nB := nB) k (ω.2 s)

/-- Algorithm 2 output `p̂^{PT}_k` (Step 11): the sequential inversion of the cycle-type
expansion of `ζ^{PT}_k` in the PT moments (Eq. (17)), i.e. `invZeta` applied to `ζ̂^{PT}`. -/
def pPTHat {nA1 nB NU NM : ℕ}
    (ω : (Fin NU → U (dimA nA1 nB)) × (Fin NU → Fin NM → Fin (2 ^ nA1) × Bool)) (k : ℕ) : ℝ :=
  invZeta (zetaPTHat ω) k

/-- `ρ̃ = ρ_{AB} ⊗ ρ_a` with `n_a` ancilla qubits joined to subsystem `A` (to its `A₁` part,
so that `A₂` still matches `B`): an index of `Ã₁` is a pair (index of `A₁`, ancilla index). -/
def ptAncExtend {nA1 nB na : ℕ} (ρ : OpAB nA1 nB)
    (ρa : Matrix (Fin (2 ^ na)) (Fin (2 ^ na)) ℂ) : OpAB (nA1 + na) nB :=
  fun p q =>
    let p1 := (qubitSplit nA1 na).symm (splitA (nA1 + na) nB p.1).1
    let q1 := (qubitSplit nA1 na).symm (splitA (nA1 + na) nB q.1).1
    ρ ((splitA nA1 nB).symm (p1.1, (splitA (nA1 + na) nB p.1).2), p.2)
      ((splitA nA1 nB).symm (q1.1, (splitA (nA1 + na) nB q.1).2), q.2) * ρa p1.2 q1.2

end QNonlinSingle


