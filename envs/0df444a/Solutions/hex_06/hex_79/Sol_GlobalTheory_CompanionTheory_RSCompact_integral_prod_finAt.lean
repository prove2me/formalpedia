-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSCompact.integral_prod_finAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:18:02.441454+00:00
-- url     : https://prove2.me/submissions/476aa007-cb4c-463a-b9ee-cecce605d4eb

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_09.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBasicThird
import Theorems.hex_52.hex_1a.Thm_GlobalTheory_CompanionTheory_RSCompact_continuous_proj
import Theorems.hex_e2.hex_18.Thm_GlobalTheory_CompanionTheory_RSCompact_proj_surjective
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_ab.hex_2f.Thm_GroundTheory_Automorphic_FourierWhittaker_IsUSmooth_continuous
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_35.hex_8f.Thm_GroundTheory_Automorphic_Reduction_finAt_mul
import Theorems.hex_53.hex_e7.Thm_GroundTheory_Automorphic_Reduction_infAt_mul
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_a7.hex_20.Thm_GroundTheory_LocalField_Abstract_ProfiniteInteger_continuous_proj
import Theorems.hex_9a.hex_22.Thm_GroundTheory_LocalField_Abstract_ProfiniteInteger_proj_surjective
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open Ad3 Ad3.R
open GroundTheory.Automorphic
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact finAt_mul infAt_mul finAt_one infAt_one)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSCompact
namespace GlobalTheory.CompanionTheory.RSCompact
theorem _root_.solution : Ad3.R.B0 → Ad3.R.E3 := by
  intro hB mK _ _ m hm S A hA
  have hL : ∀ (v : Pl) (x : GL (Fin 2) (Qv v)), ∃ h, IsLoc2 v x h :=
    fun v => (hB.1 v).2.2.2.2.2.1
  haveI : ∀ v : S, (m v.1).IsHaarMeasure := fun v => (hm v.1).1
  haveI : ∀ v : S, IsProbabilityMeasure (m v.1) := fun v => (hm v.1).2
  have hc := continuous_proj S
  haveI : (Measure.map (proj S) mK).IsHaarMeasure :=
    Measure.isHaarMeasure_map mK (proj S) hc (proj_surjective hL S) (by
      rw [Filter.cocompact_eq_bot]
      exact Filter.tendsto_bot)
  haveI : IsProbabilityMeasure (Measure.map (proj S) mK) :=
    Measure.isProbabilityMeasure_map hc.aemeasurable
  have hmap : Measure.map (proj S) mK = Measure.pi fun v : S => m v.1 :=
    Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _
  have hF : Continuous fun y : (∀ v : S, KV v.1) => ∏ v : S, A v (y v).1 :=
    continuous_finset_prod _ fun v _ =>
      (hA v).continuous.comp (continuous_subtype_val.comp (continuous_apply v))
  calc ∫ κ : KA, ∏ v : S, A v (finAt v.1 κ.1) ∂mK
      = ∫ y, ∏ v : S, A v (y v).1 ∂(Measure.map (proj S) mK) :=
        (integral_map hc.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ y, ∏ v : S, A v (y v).1 ∂(Measure.pi fun v : S => m v.1) := by rw [hmap]
    _ = ∏ v : S, ∫ κ, A v κ.1 ∂m v.1 :=
        integral_fintype_prod_eq_prod (fun (v : S) (κ : KV v.1) => A v κ.1)
end GlobalTheory.CompanionTheory.RSCompact
