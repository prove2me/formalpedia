-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_SwmCone_addEquivAddHaarChar_congrPair_4c70f98f0c37
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:30:17.236871+00:00
-- url     : https://prove2.me/submissions/920f6949-c9c7-4e59-9b36-bc1f1991d6df

import Mathlib
import Definitions.hex_39.hex_39.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_SwmConeStatements
import Definitions.hex_2e.hex_0f.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_InstSecondCountableTopologyFrameSp
import Definitions.hex_66.hex_f3.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_FramePairAddRight
import Definitions.hex_b4.hex_e1.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_ContinuousFramePairLeft
import Definitions.hex_b2.hex_c4.Def_GroundTheory_HeightsAndTheta_Theta_SchroedingerTranslates_WmSysEquivDet
import Definitions.hex_9b.hex_6c.Def_GroundTheory_HeightsAndTheta_Theta_LocallyCompactField_Countability
import Definitions.hex_15.hex_60.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_SwmConeHaar
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_7c.hex_f0.Thm_P2M_GroundTheory_Heights__Theta_WmSysEquiv_addEquivAddHaarChar_eq_of_preimage_bb1b029ed37f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Heights₂.Theta.SwmCone
open MeasureTheory Topology Filter Matrix TensorProduct GroundTheory.Automorphic IsoFrames
open scoped ENNReal NNReal
attribute [local instance] IsoFrames.scTop finite_of_isQuadraticExtension isModuleTopology_tensor
  isTopologicalRing_tensor
variable {K E : Type*} [Field K] [CharZero K] [Field E] [Algebra K E]
  [Algebra.IsQuadraticExtension K E]
variable {R : Type*} [Field R] [Algebra K R] [TopologicalSpace R] [IsTopologicalRing R]
variable {n : ℕ}
variable [LocallyCompactSpace R] [T2Space R] [SecondCountableTopology R]
open Measure
namespace GroundTheory.Heights₂.Theta.SwmCone
theorem _root_.solution (g : GL (Fin n) (R ⊗[K] E)) :
    addEquivAddHaarChar (congrPair K E R n g) = addEquivAddHaarChar (congrHom K E R n g) ^ 2 := by
  set φ := congrHom K E R n g
  let μ : Measure (HermSp K E R n) := addHaar
  let P : Measure (HermSp K E R n × HermSp K E R n) := μ.prod μ
  obtain ⟨U, hUc, hU0⟩ : ∃ U : Set (HermSp K E R n), IsCompact U ∧ U ∈ 𝓝 (0 : HermSp K E R n) :=
    exists_compact_mem_nhds 0
  have hφU0 : φ ⁻¹' U ∈ 𝓝 (0 : HermSp K E R n) := by
    have hc : Tendsto (fun x ↦ φ x) (𝓝 0) (𝓝 (φ 0)) := φ.continuous.tendsto 0
    rw [map_zero] at hc
    exact hc hU0
  have hφUc : IsCompact (φ ⁻¹' U) := φ.toHomeomorph.isCompact_preimage.2 hUc
  have hpre : ⇑(congrPair K E R n g) ⁻¹' (U ×ˢ U) = (φ ⁻¹' U) ×ˢ (φ ⁻¹' U) := by
    ext p; rfl
  have hpos : μ (φ ⁻¹' U) ≠ 0 := (measure_pos_of_mem_nhds μ hφU0).ne'
  have hfin : μ (φ ⁻¹' U) ≠ ∞ := hφUc.measure_lt_top.ne
  have hs := addEquivAddHaarChar_smul_preimage μ (X := U) φ
  rw [ENNReal.smul_def, smul_eq_mul] at hs
  refine WmSysEquiv.addEquivAddHaarChar_eq_of_preimage P _ (S := U ×ˢ U) ?_ ?_ ?_
  · rw [hpre, Measure.prod_prod]
    exact mul_ne_zero hpos hpos
  · rw [hpre, Measure.prod_prod]
    exact ENNReal.mul_ne_top hfin hfin
  · rw [hpre, Measure.prod_prod, Measure.prod_prod, ← hs, ENNReal.coe_pow]
    ring
end GroundTheory.Heights₂.Theta.SwmCone
