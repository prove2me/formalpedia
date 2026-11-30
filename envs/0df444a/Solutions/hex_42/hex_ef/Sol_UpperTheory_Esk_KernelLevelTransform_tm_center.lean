-- Prove2me | solution 1 for UpperTheory.Esk.KernelLevelTransform.tm_center
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:44:35.547014+00:00
-- url     : https://prove2.me/submissions/882c7ecd-1d9d-49f6-acd5-06cb287fc121

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_26.hex_4e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_AutomorphyFactorScalarMatrix
import Theorems.hex_5e.hex_cf.Thm_UpperTheory_Esk_KernelLevelTransform_ee_mul_left
import Theorems.hex_c1.hex_7e.Thm_UpperTheory_Esk_KernelLevelTransform_J_center
import Theorems.hex_81.hex_bb.Thm_UpperTheory_Esk_KernelLevelTransform_act_center
import Theorems.hex_17.hex_64.Thm_UpperTheory_Esk_KernelLevelTransform_act_mul
import Theorems.hex_6b.hex_3a.Thm_UpperTheory_Esk_KernelLevelTransform_J_mul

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
theorem _root_.solution (hB : B1b) (k : I → ℕ) (hc : D.Compat k) (ω : D.Om) (w : X I) (p : X I × Gf) (g c : GL (Fin 2) F)
    (hcc : c ∈ Subgroup.center (GL (Fin 2) F)) : tm D k ω w p (g * c) = tm D k ω w p g := by
  unfold tm
  set h : D.H := ⟨D.j c, D.cenH c hcc⟩
  have hz : ∀ a : Gf, a * (D.j c)⁻¹ = (D.j c)⁻¹ * a := fun a => Subgroup.mem_center_iff.1 (Subgroup.inv_mem _ (D.cenC c hcc)) a
  have e : (D.rep ω)⁻¹ * (D.j (g * c))⁻¹ * p.2 = ((h⁻¹ : D.H) : Gf) * ((D.rep ω)⁻¹ * (D.j g)⁻¹ * p.2) := by
    rw [map_mul, _root_.mul_inv_rev, ← mul_assoc, hz]
    simp [h, mul_assoc]
  rw [e, ee_mul_left, J_mul D hB, act_center D c hcc, act_mul, act_center D c hcc, J_center D k hc c hcc, map_inv]
  have hu : (((D.χ h)⁻¹ : ℂˣ) : ℂ) * (D.χ h : ℂ) = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  linear_combination (D.ee ((D.rep ω)⁻¹ * (D.j g)⁻¹ * p.2) * (qq k p.1 (D.act g w) * D.J k g w)) * hu
end UpperTheory.Esk.KernelLevelTransform
