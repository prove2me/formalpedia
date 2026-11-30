-- Prove2me | solution 1 for GroundTheory.Automorphic.ArchWhittakerC.hGL2C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:58:47.388069+00:00
-- url     : https://prove2.me/submissions/a0192f0c-b415-4671-963d-e083a6c765ef

import Mathlib
import Definitions.hex_a2.hex_9e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker
import Definitions.hex_b5.hex_da.Def_GroundTheory_AutomorphicForms_RealGroupsIwasawa
import Definitions.hex_ec.hex_09.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_ExpEqOfHasDerivAt
import Theorems.hex_0a.hex_af.Thm_GroundTheory_Automorphic_isExpLieAlgebra_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittakerC
open Matrix NormedSpace Complex MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GroundTheory.Automorphic.ArchWhittakerC
theorem _root_.solution : IsExpLieAlgebra GL2C gl2C := isExpLieAlgebra_top
end GroundTheory.Automorphic.ArchWhittakerC
