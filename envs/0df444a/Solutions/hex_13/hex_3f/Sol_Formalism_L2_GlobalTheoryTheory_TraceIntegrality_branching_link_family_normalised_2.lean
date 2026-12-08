-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.branching_link_family_normalised
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T00:59:54.933184+00:00
-- url     : https://prove2.me/submissions/e72df603-9ae0-4cb9-b246-4f6c2832d2ef

import Definitions.hex_c0.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_Statement
import Definitions.hex_b0.hex_f6.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLinks
import Definitions.hex_14.hex_2a.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Numeric
import Definitions.hex_c1.hex_05.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Interlace
import Definitions.hex_ed.hex_dc.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LFockbLemmas
import Definitions.hex_60.hex_6a.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingLinkFamilyNormalised
import Theorems.hex_18.hex_18.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_branching_link_family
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
theorem _root_.solution (h : BranchingIntegralNormalised) : Link3F := branching_link_family (branching_integral_of_normalised h)
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
