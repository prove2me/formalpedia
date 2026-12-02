-- Prove2me | solution 2 for ReciprocityTheory.PGsh.Up.lengthDegree_of_frobenius
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T09:41:14.681472+00:00
-- url     : https://prove2.me/submissions/19b3e134-05e0-4885-a1ec-dc9b91da3ab3

import Definitions.hex_47.hex_76.Def_ReciprocityTheory_DualLattices_InvolutionPermApplyZero
import Definitions.hex_f1.hex_2b.Def_ReciprocityTheory_DualLattices_WdetDegreeOfSmithRestrict
import Definitions.hex_96.hex_b2.Def_ReciprocityTheory_DualLattices_RestrictHopfOrderLength
import Definitions.hex_62.hex_4f.Def_ReciprocityTheory_DualLattices_BasechangeProjectorIdempotentAction
import Definitions.hex_c3.hex_b4.Def_ReciprocityTheory_DualLattices_SmithNormalFormStatement
import Definitions.hex_bf.hex_91.Def_ReciprocityTheory_DualLattices_LengthDegreeOfWdetFrobenius
import Definitions.hex_25.hex_3b.Def_ReciprocityTheory_DualLattices_LengthDegreeOfFrobenius
import Theorems.hex_40.hex_83.Thm_ReciprocityTheory_PGsh_Up_u6
import Theorems.hex_5e.hex_23.Thm_ReciprocityTheory_PGsh_Up_lengthDegree_of_wdet_frobenius


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up
namespace ReciprocityTheory.PGsh.Up
theorem _root_.solution (hU7 : UnramifiedCokernelLengthStatement) : CokernelLowerBoundStatement := lengthDegree_of_wdet_frobenius u6 hU7
end ReciprocityTheory.PGsh.Up
