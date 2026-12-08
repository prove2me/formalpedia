-- Prove2me | solution 2 for Formalism.MainNotions.TestSideCounting.restCloudB_of_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T05:41:03.43759+00:00
-- url     : https://prove2.me/submissions/0d3250a0-9530-48b5-9f09-5e5ce2a4b5c2

import Definitions.hex_e8.hex_e4.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RestCloudBOfThree
import Definitions.hex_78.hex_ff.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_Cartan
import Definitions.hex_58.hex_eb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ProductFirstParts
import Definitions.hex_30.hex_a2.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RestCloudBOfTwo
import Theorems.hex_bc.hex_21.Thm_Formalism_MainNotions_TestSideCounting_ontoAll
import Theorems.hex_0f.hex_db.Thm_Formalism_MainNotions_G_LatticeSystems_kp_lamAt_antitone
import Theorems.hex_db.hex_3b.Thm_Formalism_MainNotions_G_LatticeSystems_lb_D_det
import Theorems.hex_7d.hex_27.Thm_Formalism_MainNotions_TestSideCounting_restCloudB_of_three


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 MvPolynomial
open Formalism.MainNotions.G.LatticeSystems (lb_D lb_D_det kp_lamAt_antitone)
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) (hop : RestTSOp D CLa Ck Crk Cdeg) (hsz : RestSize) :
    RestCloudB D CLa Ck Crk Cdeg :=
  restCloudB_of_three D CLa Ck Crk Cdeg hop hsz ontoAll
end Formalism.MainNotions.TestSideCounting
