-- Prove2me | solution 1 for UpperTheory.CBC.SConjSpaceRAux.exists_perm_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T14:42:25.204688+00:00
-- url     : https://prove2.me/submissions/7d779957-405d-48ce-a989-d399ac01c5b1

import Definitions.hex_87.hex_94.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_SConjSpaceC
import Definitions.hex_74.hex_82.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousMapGL
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_38.hex_12.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_PSConjSpaceR
import Theorems.hex_b1.hex_de.Thm_UpperTheory_CBC_SConjSpaceRAux_exists_perm
import Theorems.hex_e7.hex_e9.Thm_UpperTheory_CBC_SConjSpaceRAux_free_etale_sheaf_zmod_exists_hom_sending_generator
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_b6.hex_9f.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_PF_exists_perm
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_23.hex_af.Thm_GlobalTheory_BoxDetUnique_exists_perm
import Theorems.hex_e3.hex_c6.Thm_GlobalTheory_ConjPermutes_exists_perm
import Theorems.hex_79.hex_0c.Thm_GlobalTheory_GLm_ParCoset_exists_perm
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_fc.hex_68.Thm_GlobalTheory_KaUnique_exists_perm
import Theorems.hex_09.hex_17.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_RankOneLeviIdentities_exists_perm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Topology Matrix
open scoped ContDiff RestrictedProduct
open UpperTheory UpperTheory.CBC UpperTheory.CBC.SConjSpaceRAux
open UpperTheory.V.TR
open GlobalTheory.CuspRep (Ad Af GA pFin sFin finGL ratGL cornerGL map_cornerGL_of_zero IsCuspidal ratN unip BlockIx pFin_finGL)
open GlobalTheory.BarPull (map_map_comm continuous_mapGL map_unip)
variable {M : Type} [Field M] [NumberField M] [IsTotallyReal M]
variable {σ : M ≃+* M} {s : Ad M ≃+* Ad M}
namespace UpperTheory.CBC.SConjSpaceRAux
theorem _root_.solution (hs : IsGalAd σ s) :
    ∃ p : InfinitePlace M ≃ InfinitePlace M, ∀ x, pInf M (s x) = permR p (pInf M x) := by
  obtain ⟨t, ht, h⟩ := free_etale_sheaf_zmod_exists_hom_sending_generator hs
  obtain ⟨p, hp⟩ := exists_perm t ht
  exact ⟨p, fun x => by rw [h]; funext w; exact hp _ w⟩
end UpperTheory.CBC.SConjSpaceRAux
