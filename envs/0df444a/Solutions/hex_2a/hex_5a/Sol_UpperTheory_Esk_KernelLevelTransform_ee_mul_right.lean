-- Prove2me | solution 1 for UpperTheory.Esk.KernelLevelTransform.ee_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:18:28.705859+00:00
-- url     : https://prove2.me/submissions/e87808bd-7eec-43e9-9556-f1c06e6809a5

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_26.hex_4e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_AutomorphyFactorScalarMatrix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.KernelLevelTransform
open UpperTheory.Esk Classical
set_option linter.unusedSectionVars false
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.KernelLevelTransform
theorem _root_.solution (x : Gf) (h : D.H) : D.ee (x * h) = D.ee x * D.χ h := by
  unfold Dat.ee
  by_cases hx : x ∈ D.H
  · have hxh : x * (h : Gf) ∈ D.H := D.H.mul_mem hx h.2
    rw [dif_pos hxh, dif_pos hx, ← Units.val_mul, ← map_mul]
    rfl
  · have hxh : x * (h : Gf) ∉ D.H := fun hh => hx (by simpa using D.H.mul_mem hh (D.H.inv_mem h.2))
    rw [dif_neg hxh, dif_neg hx, zero_mul]
end UpperTheory.Esk.KernelLevelTransform
