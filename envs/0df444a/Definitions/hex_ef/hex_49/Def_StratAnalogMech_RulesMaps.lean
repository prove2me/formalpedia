-- Prove2me | Definitions.hex_ef.hex_49.Def_StratAnalogMech_RulesMaps
-- name    : StratAnalogMech_RulesMaps
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:24:21.679718+00:00
-- url     : https://prove2.me/theorems/ef49d288-0c83-52d5-b1c4-949394b776c0
-- title:
--   The explicit rules analogies of Example 5 and the proof of Proposition 8
-- statement:
--   **Reserves** $r\to r'$: $\alpha^r_i(\emptyset)=\emptyset$, $\alpha^r_i(a_i)=a_i+(r'-r)$; $\gamma^r(w,p)=(w,(p_i+(r'-r)\mathbf 1\{w=i\})_i)$; $\tau^r_i(t_i)=t_i-(r'-r)$.
--
--   **Entry costs** $c\to c'$: $\alpha^r_i=\mathrm{id}$; $\gamma^r(w,p)=(w,(p_i+(c'-c)\mathbf 1\{p_i>0\})_i)$.
--
--   **Linear scores** $\lambda\to\lambda'$: $d_i=(1/\lambda'-1/\lambda)q_i$; $\alpha^r_i(b_i)=b_i+d_i$; $\gamma^r(w,p)=(w,p+d_w)$; $\tau^r_i(c_i)=c_i-d_i$.
--
--   **Formalization Note** In the auction environment payments are in $\mathbb R_{\ge0}$; shifted payments are truncated at $0$, which never acts on attainable outcomes (there the shifted payment is nonnegative).
-- source:
--   Feffer and Tokarski, Strategically Analogous Mechanisms, arXiv:2605.12802v2, Example 5 and proof of Proposition 8, pp. 32–34

import Mathlib
import Definitions.hex_38.hex_b9.Def_StratAnalogMech_Auctions
import Definitions.hex_44.hex_13.Def_StratAnalogMech_Procurement

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace StratAnalogMech

/-!
# The explicit rules analogies of Proposition 8

Feffer and Tokarski, *Strategically Analogous Mechanisms*, arXiv:2605.12802v2, Example 5 (p. 32)
and the proof of Proposition 8 (pp. 33–34).

**Formalization Note.**
* Reserves `r → r'`: `α^r_i(∅) = ∅`, `α^r_i(a_i) = a_i + (r' − r)` (`shiftBid`),
  `γ^r(w, p) = (w, (p_i + (r' − r) 1{w = i})_i)` (`reserveOutcomeMap`),
  `τ^r_i(t_i) = t_i − (r' − r)` (`typeShift`).
* Entry costs `c → c'`: `α^r_i = id`, `γ^r(w, p) = (w, (p_i + (c' − c) 1{p_i > 0})_i)`
  (`entryOutcomeMap`).
* Linear scores `λ → λ'`: `d_i = (1/λ' − 1/λ) q_i` (`linearShift`), `α^r_i(b_i) = b_i + d_i`
  (`typeShift (−d_i)`), `γ^r(w, p) = (w, p + d_w)` (`procOutcomeMap`), `τ^r_i(c_i) = c_i − d_i`.
* Payments in the auction environment are in `ℝ≥0`; the shifted payment is truncated at `0` with
  `Real.toNNReal`. On attainable outcomes the shifted payment is nonnegative, so the truncation
  never acts there (the only outcomes on which `γ^r` matters).
-/

/-- `t ↦ t − d`, a measurable bijection of `ℝ` with measurable inverse `t ↦ t + d`. -/
noncomputable def typeShift (d : ℝ) : ℝ ≃ᵐ ℝ where
  toFun t := t - d
  invFun t := t + d
  left_inv t := by simp
  right_inv t := by simp
  measurable_toFun := measurable_id.sub_const d
  measurable_invFun := measurable_id.add_const d

/-- The bid map `∅ ↦ ∅`, `a ↦ a + (r' − r)` from `{∅} ∪ [r, ∞)` to `{∅} ∪ [r', ∞)`. -/
def shiftBidFun (r r' : ℝ) : Bid r → Bid r' :=
  Sum.map id (fun x => ⟨x.1 + (r' - r), by
    have hx : r ≤ x.1 := x.2
    show r' ≤ x.1 + (r' - r)
    linarith⟩)

lemma measurable_shiftBidFun (r r' : ℝ) : Measurable (shiftBidFun r r') :=
  measurable_fun_sum (measurable_inl.comp measurable_id)
    (measurable_inr.comp ((measurable_subtype_coe.add_const _).subtype_mk))

/-- `α^r_i` (Example 5, p. 32), as a measurable bijection. -/
def shiftBid (r r' : ℝ) : Bid r ≃ᵐ Bid r' where
  toFun := shiftBidFun r r'
  invFun := shiftBidFun r' r
  left_inv b := by
    rcases b with u | x
    · rfl
    · simp only [shiftBidFun, Sum.map_inr]; congr 1; ext; simp only; ring
  right_inv b := by
    rcases b with u | x
    · rfl
    · simp only [shiftBidFun, Sum.map_inr]; congr 1; ext; simp only; ring
  measurable_toFun := measurable_shiftBidFun r r'
  measurable_invFun := measurable_shiftBidFun r' r

variable {N : ℕ}

/-- `γ^r(w, p) = (w, (p_i + d 1{w = i})_i)` with `d = r' − r` (equation (3), p. 32). -/
noncomputable def reserveOutcomeMap (d : ℝ) (y : AuctionOutcome N) : AuctionOutcome N :=
  (y.1, fun i => if y.1 = Sum.inr i then ((y.2 i : ℝ) + d).toNNReal else y.2 i)

/-- `γ^r(w, p) = (w, (p_i + d 1{p_i > 0})_i)` with `d = c' − c` (p. 33). -/
noncomputable def entryOutcomeMap (d : ℝ) (y : AuctionOutcome N) : AuctionOutcome N :=
  (y.1, fun i => if 0 < y.2 i then ((y.2 i : ℝ) + d).toNNReal else y.2 i)

/-- `d_i = (1/λ' − 1/λ) q_i` (p. 34). -/
noncomputable def linearShift (q : Fin N → ℝ) (lam lam' : ℝ) (i : Fin N) : ℝ :=
  (1 / lam' - 1 / lam) * q i

/-- `γ^r(w, p) = (w, p + d_w)` (p. 34). -/
def procOutcomeMap (d : Fin N → ℝ) (y : ProcOutcome N) : ProcOutcome N :=
  (y.1, y.2 + d y.1)

end StratAnalogMech


