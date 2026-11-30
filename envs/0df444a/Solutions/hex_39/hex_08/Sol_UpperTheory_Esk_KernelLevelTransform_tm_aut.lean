-- Prove2me | solution 1 for UpperTheory.Esk.KernelLevelTransform.tm_aut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:26:53.810935+00:00
-- url     : https://prove2.me/submissions/b9191cf2-26f7-4d50-891c-88df4888e4b6

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_26.hex_4e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_AutomorphyFactorScalarMatrix
import Theorems.hex_30.hex_61.Thm_UpperTheory_Esk_KernelLevelTransform_qJ_aut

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
theorem _root_.solution (hB : B1b) (k : I → ℕ) (ω : D.Om) (w : X I) (γ g : GL (Fin 2) F) (z : X I) (x : Gf) :
    tm D k ω w (D.act γ z, D.j γ * x) (γ * g) = D.J k γ z * tm D k ω w (z, x) g := by
  unfold tm
  rw [show (D.rep ω)⁻¹ * (D.j (γ * g))⁻¹ * (D.j γ * x) = (D.rep ω)⁻¹ * (D.j g)⁻¹ * x by rw [map_mul]; group]
  rw [qJ_aut D hB]
  ring
end UpperTheory.Esk.KernelLevelTransform
