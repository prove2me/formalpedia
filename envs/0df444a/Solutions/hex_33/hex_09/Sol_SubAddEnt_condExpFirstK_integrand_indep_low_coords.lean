-- Prove2me | solution 1 for SubAddEnt.condExpFirstK_integrand_indep_low_coords
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:17:42.633364+00:00
-- url     : https://prove2.me/submissions/ee455645-f13c-41fd-8337-88359afb62c2

import Definitions.hex_11.hex_4c.Def_SLT_GaussianLSI_SubAddEnt_Decomposition
import Definitions.hex_45.hex_51.Def_SLT_GaussianLSI_DualEntApp
import Definitions.hex_39.hex_f3.Def_SLT_GaussianLSI_SubAddEnt_Subadditivity
import Theorems.hex_a7.hex_bd.Thm_LogSobolev_logExtendedReal_zero
attribute [local simp] LogSobolev.logExtendedReal_zero



set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators EReal
noncomputable section
open SubAddEnt
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs
omit [MeasurableSpace Ω]
namespace SubAddEnt
theorem _root_.solution (k : Fin (n + 1)) (f : (Fin n → Ω) → ℝ)
    (x : Fin n → Ω) (y w : Fin n → Ω)
    (hw : ∀ j : Fin n, k.val ≤ j.val → w j = y j) :
    f (fun j => if j.val < k.val then x j else y j) =
    f (fun j => if j.val < k.val then x j else w j) := by
  congr 1 with j
  by_cases h : j.val < k.val
  · simp [h]
  · simp [h, hw j (Nat.le_of_not_lt h)]
end SubAddEnt
