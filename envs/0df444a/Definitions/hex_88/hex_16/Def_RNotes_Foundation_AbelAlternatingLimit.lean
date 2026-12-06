-- Prove2me | Definitions.hex_88.hex_16.Def_RNotes_Foundation_AbelAlternatingLimit
-- name    : RNotes_Foundation_AbelAlternatingLimit
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:13:12.099906+00:00
-- url     : https://prove2.me/theorems/8816e129-e181-5963-881f-e8ff3fa20cfc
-- title:
--   Lost Notebook formalization support module Foundation.AbelAlternatingLimit
-- statement:
--   Support module `RNotes.Foundation.AbelAlternatingLimit` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 8 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.Foundation.AbelAlternatingLimit of the rnote repository at 10f18208.

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# An alternating Abel limit with a summable coefficient error

Suppose `b n = L + e n` and the complex error sequence `e` is summable.
For `0 ≤ t < 1`, the constant part of `∑ (-t)^n b n` is geometric, while
the error part is dominated by `‖e n‖` on the entire closed interval
`0 ≤ t ≤ 1`. Dominated convergence therefore gives the left endpoint limit
`L/2 + ∑ (-1)^n e n` as `t` tends to `1` from below.

This is a generic analytic lemma: there is no q-product, parameter-pole
condition, or proposed evaluation of the endpoint series in its statement.
-/

namespace RNotes

open Filter
open scoped Topology

/-- On the closed unit interval, an alternating real power cannot enlarge
a complex coefficient. This single bound controls the whole error family,
including its endpoint at `t=1`. -/
theorem norm_alternating_real_power_mul_le (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (c : ℂ) (n : ℕ) : ‖(-(t : ℂ))^n*c‖ ≤ ‖c‖ := by
  have ht : ‖(-(t : ℂ))‖ ≤ 1 := by
    simpa [Complex.norm_real, abs_of_nonneg ht0] using ht1
  rw [norm_mul, norm_pow]
  calc
    ‖(-(t : ℂ))‖^n*‖c‖ ≤ 1*‖c‖ :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) ht) (norm_nonneg c)
    _ = _ := one_mul _

/-- Multiplying a summable coefficient error by `(-t)^n` preserves absolute
summability throughout `0 ≤ t ≤ 1`. The majorant is the original norm series. -/
theorem summable_alternating_abel_error (b : ℕ → ℂ) (L : ℂ)
    (he : Summable (fun n => b n-L)) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Summable (fun n => (-(t : ℂ))^n*(b n-L)) := by
  apply he.norm.of_norm_bounded
  intro n
  exact norm_alternating_real_power_mul_le t ht0 ht1 (b n-L) n

/-- The Abel sum is the sum of an ordinary geometric series and an absolutely
convergent error series. The `HasSum` conclusion certifies both convergence
and the value, without relying on totalized infinite sums. -/
theorem hasSum_alternating_abel (b : ℕ → ℂ) (L : ℂ)
    (he : Summable (fun n => b n-L)) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasSum (fun n => (-(t : ℂ))^n*b n)
      (L/(1+(t : ℂ)) + ∑' n, (-(t : ℂ))^n*(b n-L)) := by
  have hnorm : ‖(-(t : ℂ))‖ < 1 := by
    simpa [Complex.norm_real, abs_of_nonneg ht0] using ht1
  have hconstant : HasSum (fun n : ℕ => (-(t : ℂ))^n*L) (L/(1+(t : ℂ))) := by
    convert (hasSum_geometric_of_norm_lt_one hnorm).mul_right L using 1 <;> (try rfl)
    simp [div_eq_mul_inv, mul_comm]
  have herror := (summable_alternating_abel_error b L he t ht0 ht1.le).hasSum
  apply (hconstant.add herror).congr_fun
  intro n
  ring

/-- The Abel-regularized original series is summable at every real parameter
`0 ≤ t < 1`, even when the unregularized alternating series is divergent. -/
theorem summable_alternating_abel (b : ℕ → ℂ) (L : ℂ)
    (he : Summable (fun n => b n-L)) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Summable (fun n => (-(t : ℂ))^n*b n) :=
  (hasSum_alternating_abel b L he t ht0 ht1).summable

/-- The exact decomposition separates the geometric constant tail from the
summable deviation. It is valid before taking any boundary limit. -/
theorem alternating_abel_decomposition (b : ℕ → ℂ) (L : ℂ)
    (he : Summable (fun n => b n-L)) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (∑' n, (-(t : ℂ))^n*b n) =
      L/(1+(t : ℂ)) + ∑' n, (-(t : ℂ))^n*(b n-L) :=
  (hasSum_alternating_abel b L he t ht0 ht1).tsum_eq

/-! ## Dominated convergence at the endpoint

The left-neighborhood filter is eventually inside `[0,1)`. Pointwise
continuity of each power and the fixed summable norm bound allow the limit
to pass through the error sum; the constant part tends separately to `L/2`.
-/

private theorem eventually_unitInterval_left_one :
    ∀ᶠ t : ℝ in 𝓝[Set.Iio 1] 1, 0 ≤ t ∧ t < 1 := by
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
      nhdsWithin_le_nhds] with t ht hpos
  exact ⟨hpos.le, ht⟩

/-- The error part has its ordinary absolutely convergent alternating value
at the endpoint. Dominated convergence uses `‖b n-L‖`, uniformly in the
parameter near `1` from the left. -/
theorem tendsto_alternating_abel_error (b : ℕ → ℂ) (L : ℂ)
    (he : Summable (fun n => b n-L)) :
    Tendsto (fun t : ℝ => ∑' n, (-(t : ℂ))^n*(b n-L))
      (𝓝[Set.Iio 1] 1) (𝓝 (∑' n, (-1 : ℂ)^n*(b n-L))) := by
  have hcast : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[Set.Iio 1] 1) (𝓝 (1 : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply tendsto_tsum_of_dominated_convergence he.norm
  · intro n
    exact (hcast.neg.pow n).mul_const (b n-L)
  · filter_upwards [eventually_unitInterval_left_one] with t ht
    intro n
    exact norm_alternating_real_power_mul_le t ht.1 ht.2.le (b n-L) n

/-- The alternating Abel limit for a sequence with summable deviation from
`L`. The constant geometric tail contributes `L/2`; the residual sum is
absolutely convergent. No ordinary convergence of `∑ (-1)^n*b n` is assumed. -/
theorem tendsto_alternating_abel (b : ℕ → ℂ) (L : ℂ)
    (he : Summable (fun n => b n-L)) :
    Tendsto (fun t : ℝ => ∑' n, (-(t : ℂ))^n*b n)
      (𝓝[Set.Iio 1] 1) (𝓝 (L/2 + ∑' n, (-1 : ℂ)^n*(b n-L))) := by
  have hcast : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[Set.Iio 1] 1) (𝓝 (1 : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hconstant : Tendsto (fun t : ℝ => L/(1+(t : ℂ)))
      (𝓝[Set.Iio 1] 1) (𝓝 (L/2)) := by
    first | exact (tendsto_const_nhds (x := L)).div (tendsto_const_nhds.add hcast) (by norm_num : (1 : ℂ)+1 ≠ 0)
          | (have hsimpa_aux := (tendsto_const_nhds (x := L)).div (tendsto_const_nhds.add hcast) (by norm_num : (1 : ℂ)+1 ≠ 0); simp only [one_add_one_eq_two] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := (tendsto_const_nhds (x := L)).div (tendsto_const_nhds.add hcast) (by norm_num : (1 : ℂ)+1 ≠ 0); simp only [one_add_one_eq_two] at hsimpa_aux ⊢; exact hsimpa_aux)
          | simpa only [one_add_one_eq_two] using (tendsto_const_nhds (x := L)).div (tendsto_const_nhds.add hcast) (by norm_num : (1 : ℂ)+1 ≠ 0)
  apply (hconstant.add (tendsto_alternating_abel_error b L he)).congr'
  filter_upwards [eventually_unitInterval_left_one] with t ht
  exact (alternating_abel_decomposition b L he t ht.1 ht.2).symm

end RNotes


