-- Prove2me | solution 1 for PositivityTheory.Xgn.ModelPushforward.rank_subring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:50:46.87116+00:00
-- url     : https://prove2.me/submissions/b3bf7a04-d31e-4955-952c-972ba2db69ae

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_64.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PluckerCoord
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_4e.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpVerticalFibre
import Definitions.hex_85.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDim
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_5a.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericDimGe
import Definitions.hex_35.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFiniteBirationalLength
import Definitions.hex_f0.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleFiniteSupport
import Definitions.hex_df.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_ContractRelevant
import Definitions.hex_de.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PSemilocalFiniteRank
import Definitions.hex_14.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjectionFormulaDegree
import Definitions.hex_0d.hex_25.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSDivcyclehomloc
import Definitions.hex_7e.hex_1d.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ModelPushforwardFibreDegree
import Theorems.hex_9f.hex_5d.Thm_PositivityTheory_Xgn_ModelPushforward_finrank_eq_relfinrank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.ModelPushforward
noncomputable section
variable {L : Type} [Field L]
namespace PositivityTheory.Xgn.ModelPushforward
theorem _root_.solution {A B : Subring L} (h : A ≤ B) {K₀ E : Subfield L} (hKE : K₀ ≤ E)
    (hA : ∀ a ∈ A, a ∈ K₀) (hB : ∀ b ∈ B, b ∈ E)
    (fracA : ∀ x ∈ K₀, ∃ a ∈ A, ∃ a' ∈ A, x = a / a')
    (fracB : ∀ x ∈ E, ∃ b ∈ B, ∃ b' ∈ B, x = b / b') :
    letI := inclAlg h
    Module.finrank A B = K₀.relfinrank E := by
  let _ := inclAlg h
  refine finrank_eq_relfinrank B.subtype Subtype.val_injective (Subring.inclusion_injective h) hKE
    (fun a => hA a a.2) (fun b => hB b b.2) (fun x hx => ?_) (fun x hx => ?_)
  · obtain ⟨a, ha, a', ha', e⟩ := fracA x hx
    exact ⟨⟨a, ha⟩, ⟨a', ha'⟩, e⟩
  · obtain ⟨a, ha, a', ha', e⟩ := fracB x hx
    exact ⟨⟨a, ha⟩, ⟨a', ha'⟩, e⟩
end PositivityTheory.Xgn.ModelPushforward
