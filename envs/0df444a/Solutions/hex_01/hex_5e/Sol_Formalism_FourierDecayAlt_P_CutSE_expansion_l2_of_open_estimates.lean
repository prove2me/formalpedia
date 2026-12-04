-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.expansion_l2_of_open_estimates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:29:11.367457+00:00
-- url     : https://prove2.me/submissions/3429fccd-dcf7-4fe5-b1a2-bde977dfde96

import Definitions.hex_01.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExpansionSiteZeroInduction
import Definitions.hex_80.hex_63.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEWdExpand
import Definitions.hex_85.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEIbTInv
import Definitions.hex_4b.hex_be.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEBTCls
import Definitions.hex_8d.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DecayPairEstimate
import Definitions.hex_ad.hex_e7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSETop
import Theorems.hex_45.hex_58.Thm_Formalism_FourierDecayAlt_P_CutSE_boundary_torus_closure
import Theorems.hex_21.hex_6b.Thm_Formalism_FourierDecayAlt_P_CutSE_boundary_torus_invariance
import Theorems.hex_be.hex_10.Thm_Formalism_FourierDecayAlt_P_CutSE_decay_pair_estimate
import Theorems.hex_92.hex_41.Thm_Formalism_FourierDecayAlt_P_CutSE_expansion_L2_of_decay_pairs
import Theorems.hex_12.hex_0b.Thm_Formalism_FourierDecayAlt_P_CutSE_expansion_site_zero_induction
import Theorems.hex_8a.hex_b0.Thm_Formalism_FourierDecayAlt_P_CutSE_step_density_expansion_of_mirror
import Theorems.hex_f1.hex_e4.Thm_Formalism_FourierDecayAlt_P_CutSE_word_expansion


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.FourierDecayAlt.P5.HerD
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution (hO : OneLetterDens) (hS : DensSmoothCls) (h2 : DecayPair2) (h3 : DecayPair3)
    (h4 : DecayPair4) : LevelDensitySquareIntegrable :=
  expansion_L2_of_decay_pairs word_expansion (step_density_expansion_of_mirror boundary_torus_invariance (expansion_site_zero_induction hS hO boundary_torus_closure))
    decay_pair_estimate h2 h3 h4
end Formalism.FourierDecayAlt.P.CutSE
