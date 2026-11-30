-- Prove2me | solution 1 for ExoticMean.HahnBanach.Averager.cesaro_difference_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:15:09.73197+00:00
-- url     : https://prove2.me/submissions/7012a8f1-c8d3-4ac4-a70c-510051740e4c

module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Definitions.hex_ee.hex_f1.Def_ALCS_Background_InvariantHahnBanach
public import Theorems.hex_41.hex_84.Thm_ExoticMean_HahnBanach_Averager_cesaro_difference

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped BigOperators
open ExoticMean ExoticMean.HahnBanach
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
open ExoticMean.HahnBanach.Averager
variable {R : Action E} {e : E} {V : Submodule ℝ E}
namespace ExoticMean.HahnBanach.Averager
theorem _root_.solution (R : Action E) (e : E) (V : Submodule ℝ E)
    (he : ∀ a, R.T a e = e)
    (hV : ∀ a x, x ∈ V → R.T a x ∈ V)
    (a : ℝ) (N : ℕ) (hN : 0 < N) (x : E) :
    ‖(cesaro R e V he hV a N hN).op (R.T a x - x)‖ ≤ 2 * ‖x‖ / (N : ℝ) := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [cesaro_difference, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hNr.le)]
  calc
    (N : ℝ)⁻¹ * ‖R.T ((N : ℝ) * a) x - x‖
        ≤ (N : ℝ)⁻¹ * (‖R.T ((N : ℝ) * a) x‖ + ‖x‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr hNr.le)
    _ ≤ (N : ℝ)⁻¹ * (‖x‖ + ‖x‖) :=
      mul_le_mul_of_nonneg_left (add_le_add (R.bound _ x) le_rfl)
        (inv_nonneg.mpr hNr.le)
    _ = 2 * ‖x‖ / (N : ℝ) := by ring
end ExoticMean.HahnBanach.Averager
