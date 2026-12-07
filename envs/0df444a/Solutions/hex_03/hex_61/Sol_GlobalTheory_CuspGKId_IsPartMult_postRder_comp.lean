-- Prove2me | solution 1 for GlobalTheory.CuspGKId.IsPartMult.postRder_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:37:51.811592+00:00
-- url     : https://prove2.me/submissions/ad36e64b-713e-41d7-8584-1275b2c300e2

import Mathlib
import Definitions.hex_c3.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RangeSndRel
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_bf.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsAllTiedNotStable
import Definitions.hex_46.hex_53.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesHermitianUniqueOfClassification
import Definitions.hex_1e.hex_b7.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FinitePartTypes
import Definitions.hex_3f.hex_26.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AutomorphicFormUniformLimitDiscreteSeriesSeriesStatement
import Definitions.hex_7a.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_MultLemmas
import Definitions.hex_06.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSumOfMemMultSpan
import Definitions.hex_81.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocSubLocGen
import Definitions.hex_2a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DifferentiableOneP
import Definitions.hex_6f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AutomorphicTypeFiniteDimStableStatement
import Definitions.hex_59.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubmodulePowSimpleEqSumEquivValuesStatement
import Definitions.hex_59.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesModelKFiniteStatement
import Definitions.hex_fc.hex_10.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealPlacesDistinctTranslationsDerivativesCommuteStatement
import Definitions.hex_c3.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IrreducibleGkLeMultiplicitySpan
import Theorems.hex_49.hex_c6.Thm_GlobalTheory_CuspGKId_place_comm
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_4c.hex_5a.Thm_GlobalTheory_Eis_EisValueAt_rTr
import Theorems.hex_8a.hex_8d.Thm_GlobalTheory_IdemModTwo_SplitAt_mem
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_8d.hex_82.Thm_GlobalTheory_Mem_AutSpace_Rder_smul
import Theorems.hex_15.hex_76.Thm_GlobalTheory_Orb_IsTestArchG_mem
import Theorems.hex_6f.hex_26.Thm_GlobalTheory_PlaceComm_place_comm
import Theorems.hex_1e.hex_9c.Thm_GlobalTheory_Size_RapidDecSm_rTr
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim GlobalTheory.FlipRun
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open scoped TensorProduct
open Classical
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CuspGKId
variable {D : D7} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {V : HSp D} {S : D.what₂.Tau → SPar}
  {M : Formalism.IndefR.Mult.DSModel V S}
namespace GlobalTheory.CuspGKId
namespace IsPartMult
theorem _root_.solution (hθ : IsInfFam (D := D) θ) {A : Submodule ℂ (GA D V → ℂ)}
    (hA : GlobalTheory.CuspGK.IsGKSub θ M A) (hsm : ∀ f ∈ A, IsAutFunSm θ V f) {s : Finset D.what₂.Tau} {p0 : Tup M}
    {lam : ∀ τ, GlobalTheory.IndefiniteRowSideFullHecke.FinitePartTypes.kFin (M.ε τ) (M.σ τ) →ₗ[ℂ] ℂ} {F : MMK M} (hF : IsPartMult θ M A s p0 lam F)
    {τ : D.what₂.Tau} (hτ : τ ∉ s) {X : Matrix (Fin V.rank) (Fin V.rank) ℂ} (hX : X ∈ lieAt V τ) :
    IsPartMult θ M A s p0 lam (postRder (θ := θ) τ X hX F fun u => hsm _ (hF.mem u)) := by
  refine ⟨fun u => hA.lie τ X hX _ (hF.mem u), fun τ' hτ' h hh hk u w hw => ?_, fun τ' hτ' Y hY u w hw => ?_,
    fun τ' hτ' u w => ?_⟩
  · have hne : τ' ≠ τ := fun e => hτ (e ▸ hτ')
    show Rder θ V τ X (F _) = rTr V _ (Rder θ V τ X (F u))
    rw [hF.equivK τ' hτ' h hh hk u w hw]
    exact (place_comm θ V hθ τ' τ hne).2.1 h hh X hX _
  · have hne : τ ≠ τ' := fun e => hτ (e ▸ hτ')
    show Rder θ V τ X (F _) = Rder θ V τ' Y (Rder θ V τ X (F u))
    rw [hF.equivLie τ' hτ' Y hY u w hw]
    exact (place_comm θ V hθ τ τ' hne).2.2 X hX Y hY _ (hsm _ (hF.mem u))
  · show Rder θ V τ X (F _) = lam τ' w • Rder θ V τ X (F _)
    rw [hF.other τ' hτ' u w, GlobalTheory.Mem.AutSpace.Rder_smul]
end IsPartMult
end GlobalTheory.CuspGKId
