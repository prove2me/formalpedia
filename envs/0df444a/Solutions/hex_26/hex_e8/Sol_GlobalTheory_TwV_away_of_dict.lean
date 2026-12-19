-- Prove2me | solution 1 for GlobalTheory.TwV.away_of_dict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T00:08:32.413165+00:00
-- url     : https://prove2.me/submissions/eda41b9e-ee7a-4ec8-b963-a5483ae6ab39

import Mathlib
import Definitions.hex_3c.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JointCmpEmbeddingY
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ModelsOK
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteLatticeTuplePairsAdmissibleStatement
import Definitions.hex_ee.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SitePlaceInducesPositionEmbeddingsStatement
import Definitions.hex_cf.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteAwayOfPositivePairStatement
import Definitions.hex_c0.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteSeriesIndependentAwayFromPlaceOverP
import Theorems.hex_59.hex_7a.Thm_Formalism_L2_Th1_B_E2_cX
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_54.hex_e7.Thm_GlobalTheory_T_kernelSite_away_of_positive_pair
import Theorems.hex_e1.hex_e1.Thm_GlobalTheory_T_kernelSite_latticeTuplePairs_admissible
import Theorems.hex_d7.hex_3c.Thm_GlobalTheory_T_site_place_induces_position_embeddings
import Theorems.hex_ff.hex_1e.Thm_PI_GoodTwo_IsogenyReduction_alg
import Theorems.hex_b1.hex_21.Thm_PI_WADVR_Sm_alg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.Ker Formalism.L2.G.Pend Formalism.L2.KerInert GlobalTheory.TwV
open GlobalTheory GlobalTheory.TwV
namespace GlobalTheory.TwV
theorem _root_.solution : AllSites (fun {D L hT Gi Gl Kc Dx cX ex u μ w hg Lv I H X} [Fact (D.what₂.places.resChar w).Prime] {std t J} S =>
    J.Dict std → S.Away) := by
  intro D L hT Gi Gl Kc Dx cX ex u μ w hg Lv I H X _ std t J S hD
  exact GlobalTheory.T.kernelSite_away_of_positive_pair S hD ⟨J.alg0, J.alg⟩ J.kin (GlobalTheory.T.site_place_induces_position_embeddings S) (GlobalTheory.T.kernelSite_latticeTuplePairs_admissible S hD)
end GlobalTheory.TwV
