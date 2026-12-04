-- Prove2me | solution 1 for GlobalTheory.RealInd.isIrrTempered_top_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:47:34.892845+00:00
-- url     : https://prove2.me/submissions/7770831d-8a95-48ca-ba8a-08411461a23a

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_27.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsIsotropicFlagUnitaryOneOne
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
import Definitions.hex_ae.hex_58.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsAdmissibleSubOfFiniteDimensional
import Definitions.hex_56.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompositionUnitaryIsotropicFlag
import Definitions.hex_e2.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMapMulRightEqSmul
import Definitions.hex_52.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicSplitTorusIwasawaUnitaryGroup
import Definitions.hex_e5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagUnipotentRadicalClosedSubgroupKeeps
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
import Definitions.hex_99.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocSizeBlocks
import Definitions.hex_2e.hex_f4.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsStandardIndModule
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagLeviGroup GlobalTheory.GKModule
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.RealInd
variable {n a : ℕ}
variable (ε : Fin n → Bool)
variable {ε}
variable {V H H' : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] {S C : Subgroup (UJ ε)} {μ : Measure C}
  {F : Submodule ℂ (UJ ε → V)} {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {ι : F →ₗ[ℂ] H}
  {ρ' : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')} {ι' : F →ₗ[ℂ] H'}
namespace GlobalTheory.RealInd
theorem _root_.solution {σ : Matrix (Fin n) (Fin n) ℂ → (V →L[ℂ] V)} (μ : Measure (UJ ε)) [μ.IsHaarMeasure] :
    IsIrrTempered (⊤ : Subgroup (UJ ε)) σ ↔ Nontrivial V ∧ IsIrredOn (UJset ε) σ ∧
      ∃ h : IsURepOn (UJset ε) σ, GlobalTheory.Orb.IsTempered μ (GlobalTheory.Orb.ujRep h) := by
  let e : (⊤ : Subgroup (UJ ε)) ≃ₜ* UJ ε :=
    { Subgroup.topEquiv with continuous_toFun := continuous_subtype_val
                             continuous_invFun := continuous_id.subtype_mk _ }
  have he : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have he' : MeasurableEmbedding e.symm := e.symm.toHomeomorph.measurableEmbedding
  refine and_congr_right fun _ => and_congr (by rw [mats_top]) ⟨fun ⟨h, ν, _, v, hv, hi⟩ => ⟨mats_top ▸ h, v, hv,
    fun r hr => ?_⟩, fun ⟨h, v, hv, hi⟩ => ⟨mats_top.symm ▸ h, μ.map e.symm, inferInstance, v, hv, fun r hr => ?_⟩⟩
  · rw [Measure.isMulLeftInvariant_eq_smul μ (ν.map e)]
    refine Integrable.smul_measure_nnreal (he.integrable_map_iff.2 ?_)
    exact hi r hr
  · exact he'.integrable_map_iff.2 (hi r hr)
end GlobalTheory.RealInd
