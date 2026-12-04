-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms.normal_form_hat_product_bessel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T16:20:42.311749+00:00
-- url     : https://prove2.me/submissions/e9bdf8a1-bffa-4939-9fb3-370db377d0d3

import Definitions.hex_dd.hex_3b.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_HatCap
import Definitions.hex_2c.hex_c2.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_HatKBSOf
import Definitions.hex_59.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFHatProdKBStmt
import Definitions.hex_10.hex_6b.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_NFHatProdKBS
import Theorems.hex_cd.hex_68.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_hatProdJB
import Theorems.hex_83.hex_45.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_hat_product_bound
import Theorems.hex_f5.hex_f3.Thm_Formalism_FourierDecayAlt_P_CutMP_polynomial_decay_admissible
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms
open Formalism.FourierDecayAlt.P.CutMP
namespace Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms
theorem _root_.solution : NFHatProdKBS := by
  refine ⟨1, 18, ?_⟩
  intro Wp Wq _ _ _ _ _ _ P p e L he hQ hL N u hN hu
  exact hatProdJB hat_product_bound polynomial_decay_admissible P p.T.base p.hP p.hl.2.2 e L he hQ hL N u hN hu
end Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms
