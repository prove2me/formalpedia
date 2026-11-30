-- Prove2me | solution 1 for NullConeGravity.ads_finite_energy_band_from_joint_cut
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T04:14:55.062046+00:00
-- url     : https://prove2.me/submissions/04b3586c-08ff-42f4-9975-9cdb677739f0

import Theorems.hex_33.hex_ee.Thm_XerothNullConeChecks_thermal_band_dimension_bound
import Theorems.hex_43.hex_26.Thm_NullConeGravity_ads_trace_from_centered_joint_cut
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Algebra.InfiniteSum.Real

open Filter
open scoped BigOperators Topology InnerProductSpace

theorem solution {ι Area J H : Type*} [Fintype Area] [DecidableEq Area]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (w : ι → ℝ) (v : Area → ℝ) (band : Finset Area)
    (nonnegative : ∀ i, 0 ≤ w i) (vNonnegative : ∀ a, 0 ≤ v a)
    (normalization : ∑ a, v a = 1)
    (nontrivial : 0 < (∑ a ∈ band, v a) ∧ (∑ a ∈ band, v a) < 1)
    (jointLimit : Tendsto (fun S : Finset (ι × Area) =>
      ∑ z ∈ S, w z.1 * v z.2 * ((if z.2 ∈ band then 1 else 0) - ∑ a ∈ band, v a))
      atTop (𝓝 (0 : ℝ)))
    (index : J → ι) (indexInj : Function.Injective index) (e : HilbertBasis J ℂ H)
    (β Λ : ℝ) (βpos : 0 < β) (Λnonnegative : 0 ≤ Λ) (T : H →L[ℂ] H)
    (thermalDiagonal : ∀ j, (⟪e j, T (e j)⟫_ℂ).re = w (index j))
    (floor : ∀ j, Real.exp (-(β * Λ)) ≤ w (index j)) :
    Summable w ∧ FiniteDimensional ℂ H ∧
      (Module.finrank ℂ H : ℝ) ≤ Real.exp (β * Λ) * ∑' i, w i := by
  classical
  have total := NullConeGravity.ads_trace_from_centered_joint_cut w v band nonnegative
    vNonnegative normalization nontrivial jointLimit
  refine ⟨total, XerothNullConeChecks.thermal_band_dimension_bound e β Λ (∑' i, w i)
     βpos Λnonnegative T (fun j => (thermalDiagonal j).symm ▸ floor j) ?_⟩
  intro P
  calc
    _ = ∑ j ∈ P, w (index j) := Finset.sum_congr rfl (fun j _ => thermalDiagonal j)
    _ = ∑ i ∈ P.image index, w i := (Finset.sum_image indexInj.injOn).symm
    _ ≤ ∑' i, w i := total.sum_le_tsum _ (fun i _ => nonnegative i)
