-- Prove2me | Definitions.hex_44.hex_13.Def_StratAnalogMech_Procurement
-- name    : StratAnalogMech_Procurement
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:22:33.599667+00:00
-- url     : https://prove2.me/theorems/4413758f-896c-5202-8798-06549fbae95d
-- title:
--   First-score procurement auctions L(λ) and R(λ)
-- statement:
--   **Environment (Section 5.2).** $N$ sellers with costs $c_i\in\mathcal T_i=\mathbb R$; outcomes $(w,p)\in\{1,\dots,N\}\times\mathbb R$; $u_i(c_i,(w,p))=p-c_i$ if $w=i$ and $0$ otherwise.
--
--   **First-score auctions.** Seller $i$ bids a price $b_i$; with public quality scores $q_i$ and weight $\lambda$, her score is $S_\lambda(b)_i=\lambda S_p(b_i,b_{-i})+(1-\lambda)q_i$. The contract goes to the seller chosen by a common fixed tie-breaking rule $\rho$ among the highest scorers, and the winner is paid her bid: $\Phi(b)=(w(b),b_{w(b)})$. **Linear** $L(\lambda)$: $\mathcal A_i=\mathbb R$, $S_\lambda(b)_i=-\lambda b_i+(1-\lambda)q_i$. **Ratio** $R(\lambda)$: $\mathcal A_i=\mathbb R_{++}$, $S_\lambda(b)_i=\lambda\min_j b_j/b_i+(1-\lambda)q_i$.
--
--   **Formalization Note** A tie-breaking rule is a choice of one seller from every nonempty set of tied sellers, a parameter shared by all members of a family. Outcomes are deterministic (Dirac kernels, proved measurable). $q_i>0$ and $\lambda\in(0,1)$ are hypotheses of the results.
-- source:
--   Feffer and Tokarski, Strategically Analogous Mechanisms, arXiv:2605.12802v2, Section 5.2, p. 25

import Mathlib
import Definitions.hex_6b.hex_f5.Def_StratAnalogMech_Model
import Definitions.hex_38.hex_b9.Def_StratAnalogMech_Auctions

open MeasureTheory ProbabilityTheory

namespace StratAnalogMech

/-!
# First-score procurement auctions `L(λ)` and `R(λ)`

Feffer and Tokarski, *Strategically Analogous Mechanisms*, arXiv:2605.12802v2, Section 5.2
(p. 25).

**Formalization Note.**
* Environment: sellers `Fin N`, costs `T_i = ℝ`, outcomes `Y = {1, …, N} × ℝ` (winner, payment),
  `u_i(c_i, (w, p)) = p − c_i` if `w = i` and `0` otherwise.
* "A common fixed tie-breaking rule" is a parameter `ρ : TieRule N`, a choice of one seller from
  every nonempty set of highest scorers, shared by all members of a family; the results quantify
  over every such rule.
* `L(λ)`: `A_i = ℝ`, `S_λ(b)_i = −λ b_i + (1 − λ) q_i`. `R(λ)`: `A_i = ℝ_{++}` (the subtype of
  positive reals), `S_λ(b)_i = λ (min_j b_j) / b_i + (1 − λ) q_i`. The winner `w(b)` is `ρ` applied
  to the set of highest scorers and is paid her bid: `Φ(b) = (w(b), b_{w(b)})`, a deterministic
  outcome (Dirac kernel; measurability is proved here).
* Quality scores `q : Fin N → ℝ` and the weight `λ` are parameters; `q_i > 0` and `λ ∈ (0, 1)` are
  hypotheses of the results.
-/

/-- Procurement outcomes `(w, p)`: the winning seller and the payment. -/
abbrev ProcOutcome (N : ℕ) : Type := Fin N × ℝ

/-- The procurement environment of Section 5.2 (p. 25). -/
noncomputable def procEnv (N : ℕ) : Environment (Fin N) (ProcOutcome N) (fun _ => ℝ) where
  u i c y := if y.1 = i then y.2 - c else 0
  measurable_u i _ := Measurable.ite (measurable_fst (measurableSet_singleton i))
    (measurable_snd.sub measurable_const) measurable_const

/-- A fixed tie-breaking rule: it selects one seller from every nonempty set of tied sellers. -/
structure TieRule (N : ℕ) where
  /-- the selected seller -/
  choose : Finset (Fin N) → Fin N
  /-- the selected seller belongs to the tied set -/
  choose_mem : ∀ S : Finset (Fin N), S.Nonempty → choose S ∈ S

variable {N : ℕ}

/-- The highest scorers. -/
noncomputable def topScorers (s : Fin N → ℝ) : Finset (Fin N) :=
  Finset.univ.filter (fun i => ∀ j, s j ≤ s i)

lemma measurable_firstScore {A : Type} [MeasurableSpace A] (ρ : TieRule N)
    (score : (Fin N → A) → Fin N → ℝ) (hscore : ∀ i, Measurable (fun b => score b i))
    (price : A → ℝ) (hprice : Measurable price) :
    Measurable (fun b : Fin N → A =>
      ((ρ.choose (topScorers (score b)), price (b (ρ.choose (topScorers (score b))))) :
        ProcOutcome N)) := by
  classical
  let key : (Fin N → A) → (Fin N → Bool) := fun b i => decide (i ∈ topScorers (score b))
  have hkey : Measurable key := by
    refine measurable_pi_lambda _ fun i => measurable_decide_of_measurableSet _ ?_
    have : {b : Fin N → A | i ∈ topScorers (score b)} = ⋂ j, {b | score b j ≤ score b i} := by
      ext b; simp [topScorers]
    rw [this]
    exact MeasurableSet.iInter fun j => measurableSet_le (hscore j) (hscore i)
  let g : (Fin N → Bool) → (Fin N → A) → ProcOutcome N := fun k b =>
    (ρ.choose (Finset.univ.filter fun i => k i = true),
      price (b (ρ.choose (Finset.univ.filter fun i => k i = true))))
  have hg : ∀ k, Measurable (g k) := fun k =>
    measurable_const.prodMk (hprice.comp (measurable_pi_apply _))
  have : (fun b : Fin N → A =>
      ((ρ.choose (topScorers (score b)), price (b (ρ.choose (topScorers (score b))))) :
        ProcOutcome N)) = fun b => g (key b) b := by
    funext b
    simp only [g, key, decide_eq_true_eq]
    congr <;> ext i <;> simp
  rw [this]
  exact measurable_of_countable_key key hkey g hg

/-- A first-score mechanism: actions `A`, score rule `score`, bids paid as `price`. -/
noncomputable def firstScoreMechanism (ρ : TieRule N) (A : Type) [MeasurableSpace A]
    (score : (Fin N → A) → Fin N → ℝ) (hscore : ∀ i, Measurable (fun b => score b i))
    (price : A → ℝ) (hprice : Measurable price) : Mechanism (procEnv N) where
  A := fun _ => A
  Φ := Kernel.deterministic _ (measurable_firstScore ρ score hscore price hprice)

/-- The linear score `S_λ(b)_i = −λ b_i + (1 − λ) q_i`. -/
def linearScore (q : Fin N → ℝ) (lam : ℝ) (b : Fin N → ℝ) (i : Fin N) : ℝ :=
  -lam * b i + (1 - lam) * q i

/-- The ratio score `S_λ(b)_i = λ (min_j b_j) / b_i + (1 − λ) q_i`. -/
noncomputable def ratioScore (q : Fin N → ℝ) (lam : ℝ) (b : Fin N → {x : ℝ // 0 < x})
    (i : Fin N) : ℝ :=
  lam * (⨅ j, (b j : ℝ)) / (b i : ℝ) + (1 - lam) * q i

/-- The linear-score auction `L(λ)` (Section 5.2, p. 25). -/
noncomputable def linearScoreAuction (q : Fin N → ℝ) (ρ : TieRule N) (lam : ℝ) :
    Mechanism (procEnv N) :=
  firstScoreMechanism ρ ℝ (linearScore q lam)
    (fun i => ((measurable_const.mul (measurable_pi_apply i)).add measurable_const))
    id measurable_id

/-- The ratio-score auction `R(λ)` (Section 5.2, p. 25). -/
noncomputable def ratioScoreAuction (q : Fin N → ℝ) (ρ : TieRule N) (lam : ℝ) :
    Mechanism (procEnv N) :=
  firstScoreMechanism ρ {x : ℝ // 0 < x} (ratioScore q lam)
    (fun i => by
      unfold ratioScore
      refine Measurable.add ?_ measurable_const
      refine (measurable_const.mul (Measurable.iInf fun j => ?_)).div ?_
      · exact measurable_subtype_coe.comp (measurable_pi_apply j)
      · exact measurable_subtype_coe.comp (measurable_pi_apply i))
    (fun x => (x : ℝ)) measurable_subtype_coe

end StratAnalogMech


