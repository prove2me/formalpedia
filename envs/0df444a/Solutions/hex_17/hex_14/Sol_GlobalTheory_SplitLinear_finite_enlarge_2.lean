-- Prove2me | solution 2 for GlobalTheory.SplitLinear.finite_enlarge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:32:56.217775+00:00
-- url     : https://prove2.me/submissions/3e36fa7c-6441-462a-95ec-e157fff4fc1c

import Mathlib
import Definitions.hex_70.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitLinearModelNorm
import Definitions.hex_48.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulCutSubOneEntry
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepThetaDatumHalfEqSmul
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlaceChartOfSplitIdempotent
import Definitions.hex_62.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitSupportedUnitaryComponent
import Definitions.hex_5d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNsmulActO
import Definitions.hex_02.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitChartUniformiserAndResidueCard
import Definitions.hex_19.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelativeLatticeVolumeOfDetValuation
import Definitions.hex_fb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryGroupCharacterOfHeckeChar
import Definitions.hex_fb.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmEqSumLattice
import Theorems.hex_8d.hex_bb.Thm_GlobalTheory_SplitLinear_finite_quot
import Theorems.hex_ee.hex_61.Thm_P2M_GlobalTheory_SplitLinear_isHalf_smul__c829f634f915
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_69.hex_ea.Thm_GlobalTheory_LatFinMod_latO_finite_mod
import Theorems.hex_6e.hex_2c.Thm_GlobalTheory_PlaceModel_idem_smul_mem
import Theorems.hex_21.hex_c3.Thm_GlobalTheory_PlaceModel_inv_smul_nsmul
import Theorems.hex_89.hex_9e.Thm_GlobalTheory_PlaceModel_isHalf_iff
import Theorems.hex_ef.hex_f5.Thm_GlobalTheory_PlaceModel_mem_half
import Theorems.hex_d2.hex_56.Thm_GlobalTheory_SplitLinear_exists_nsmul_actO
import Theorems.hex_d1.hex_32.Thm_GlobalTheory_SplitScalar_idem_smul_mem
import Theorems.hex_a6.hex_d2.Thm_GlobalTheory_SplitScalar_isHalf_iff
import Theorems.hex_cc.hex_a9.Thm_GlobalTheory_ThetaMove_act_act_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitLinear
open GlobalTheory.PlaceModel GlobalTheory.PlaceDatum GlobalTheory.SplitHecke GlobalTheory.ThetaMove MeasureTheory
variable {D : D7} {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ}
variable {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
namespace GlobalTheory.SplitLinear
theorem _root_.solution (hS : Submodule.IsLattice D.host.E ΛS) (hT : Submodule.IsLattice D.host.E ΛT) {e : AE D}
    (he : e * e = e) {g : GA D S} {h : GA D T}
    (hle : ∀ w ∈ latO S T ΛS ΛT (fun _ => True), IsHalf e w → actO S T g⁻¹ h⁻¹ w ∈ latO S T ΛS ΛT (fun _ => True)) :
    Finite (↥((latO S T ΛS ΛT fun _ => True).comap (actAdd S T g⁻¹ h⁻¹) ⊓ half S T e) ⧸
      ((latO S T ΛS ΛT fun _ => True) ⊓ half S T e).addSubgroupOf
        ((latO S T ΛS ΛT fun _ => True).comap (actAdd S T g⁻¹ h⁻¹) ⊓ half S T e)) := by
  obtain ⟨N, hN, h1⟩ := exists_nsmul_actO hS hT g h
  obtain ⟨R₀, hR₀, h2⟩ := GlobalTheory.LatFinMod.latO_finite_mod D S T _ _ hS.fg hT.fg (fun _ => True) N hN
  have hst := @GlobalTheory.SplitScalar.idem_smul_mem D S T (ΛS : Set _) (ΛT : Set _) _ he
  refine finite_quot _ _ (fun w hw => ⟨hle w hw.1 ((isHalf_iff S T).2 hw.2), hw.2⟩) (N := N) (fun a b hab => ?_)
    (hR₀.image fun r => e • r) fun w hw => ?_
  · rw [← inv_smul_nsmul S T hN a, ← inv_smul_nsmul S T hN b]
    exact congrArg _ hab
  · have h3 := h1 _ hw.1
    change N • actO S T g h (actO S T g⁻¹ h⁻¹ w) ∈ _ at h3
    rw [act_act_inv] at h3
    obtain ⟨r, hr, u, hu, e1⟩ := h2 _ h3
    refine ⟨_, ⟨r, hr, rfl⟩, e • u, ⟨hst u hu, (isHalf_iff S T).1 (isHalf_smul' he u)⟩, ?_⟩
    rw [← (mem_half S T).1 hw.2, smul_comm N e, e1, smul_add, smul_comm e N u]
end GlobalTheory.SplitLinear
