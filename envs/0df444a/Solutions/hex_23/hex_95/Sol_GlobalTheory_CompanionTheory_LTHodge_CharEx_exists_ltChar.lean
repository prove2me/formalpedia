-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LTHodge.CharEx.exists_ltChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T16:05:53.451901+00:00
-- url     : https://prove2.me/submissions/9437020d-491e-4bda-9817-edae56debd56

import Mathlib
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_20.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DeRhamJacobian_IsdRJ
import Definitions.hex_2a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasPeriods
import Definitions.hex_33.hex_82.Def_GroundTheory_PAdicHodge_LocalBridge
import Definitions.hex_72.hex_f2.Def_GroundTheory_PAdicHodge_FieldOfNormsCyclBase
import Definitions.hex_77.hex_08.Def_GroundTheory_LocalFields_LubinTateLimitGalois
import Definitions.hex_c1.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemFiniteExtPadicRingOfIntegersIffNormLeOne
import Definitions.hex_cd.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationLtOneOfEq
import Theorems.hex_4e.hex_e1.Thm_GlobalTheory_CompanionTheory_LTHodge_CharEx_exists_compatible
import Theorems.hex_49.hex_4f.Thm_GlobalTheory_CompanionTheory_LTHodge_CharEx_continuous_unitChar
import Theorems.hex_25.hex_63.Thm_GlobalTheory_CompanionTheory_LTHodge_CharEx_continuous_gal
import Theorems.hex_72.hex_05.Thm_GlobalTheory_CompanionTheory_LTHodge_CharEx_card_quot
import Theorems.hex_1f.hex_31.Thm_GlobalTheory_CompanionTheory_LTHodge_CharEx_norm_unit
import Theorems.hex_c9.hex_6b.Thm_GlobalTheory_CompanionTheory_LTHodge_CharEx_continuous_coe_unit
import Theorems.hex_1d.hex_32.Thm_GlobalTheory_CompanionTheory_LTHodge_CharEx_hasSum_of_series
import Theorems.hex_87.hex_24.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_card_quot
import Theorems.hex_d8.hex_90.Thm_GlobalTheory_CoefEmbed_norm_unit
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
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GroundTheory.LocalField.FormalGroup GroundTheory.PAdicHodge
open scoped GroundTheory.PAdicHodge.CyclNorms
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTHodge.CharEx
namespace GlobalTheory.CompanionTheory.LTHodge.CharEx
theorem _root_.solution {l : ℕ} [Fact l.Prime] (K : FinExt l) :
    ∃ χ : ↥(GK K) →* (↥K.1)ˣ, GlobalTheory.CompanionTheory.LTHodge.IsLTChar K χ ∧
      Continuous (fun g => (((χ g : (↥K.1)ˣ) : ↥K.1) : Om l)) ∧
      ∀ g, ‖(((χ g : (↥K.1)ˣ) : ↥K.1) : Om l)‖ = 1 := by
  have : FiniteDimensional ℚ_[l] ↥K.1 := K.2
  have : ValuativeExtension ↥K.1 (Om l) := valExt K
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[↥K.1]
  let C : ↥(GK K) →* 𝒪[↥K.1]ˣ :=
    (unitChar (Ω := Om l) hπ (isLubinTateSeries_ltPoly π)).comp (gal K)
  have hC : Continuous C := (continuous_unitChar hπ _).comp (continuous_gal K)
  let χ : ↥(GK K) →* (↥K.1)ˣ := (Units.map (𝒪[↥K.1].subtype : 𝒪[↥K.1] →+* ↥K.1).toMonoidHom).comp C
  obtain ⟨z, h0, h1, hv, hs⟩ := exists_compatible (K := ↥K.1) (Ω := Om l) hπ
  refine ⟨χ, ⟨(intEquiv K).symm π, z, ?_, h0, h1, ?_, ?_⟩, ?_, fun g => norm_unit K (C g)⟩
  · exact (MulEquiv.irreducible_iff (intEquiv K).symm).mpr hπ
  · intro n
    rw [card_quot K hπ, add_comm]
    exact hs n
  · intro g φ hφ0 hφ1 hsub n
    refine hasSum_of_series K hπ h0 hv hs g φ hφ0 ?_ hsub n
    apply Subtype.ext
    rw [PowerSeries.coeff_map]
    exact hφ1
  · exact (continuous_coe_unit K).comp hC
end GlobalTheory.CompanionTheory.LTHodge.CharEx
