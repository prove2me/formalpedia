-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.branching_link_of_normalised
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T00:59:59.662463+00:00
-- url     : https://prove2.me/submissions/9369449c-a56b-43ec-ae7b-4f8fe7baed1a

import Definitions.hex_c0.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_Statement
import Definitions.hex_b0.hex_f6.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLinks
import Definitions.hex_14.hex_2a.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Numeric
import Definitions.hex_c1.hex_05.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Interlace
import Definitions.hex_ed.hex_dc.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LFockbLemmas
import Definitions.hex_60.hex_6a.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingLinkFamilyNormalised
import Theorems.hex_10.hex_78.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_branching_link
import Theorems.hex_85.hex_b2.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_branching_integral_of_normalised

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (h : BranchingIntegralNormalised) : Link3 := branching_link (branching_integral_of_normalised h)
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
