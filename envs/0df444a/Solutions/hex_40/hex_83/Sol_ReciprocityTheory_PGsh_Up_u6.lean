-- Prove2me | solution 1 for ReciprocityTheory.PGsh.Up.u6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:38:32.539255+00:00
-- url     : https://prove2.me/submissions/b69a0287-9fdc-4fa0-bbab-9478509b6bf3

import Definitions.hex_47.hex_76.Def_ReciprocityTheory_DualLattices_InvolutionPermApplyZero
import Definitions.hex_f1.hex_2b.Def_ReciprocityTheory_DualLattices_WdetDegreeOfSmithRestrict
import Definitions.hex_96.hex_b2.Def_ReciprocityTheory_DualLattices_RestrictHopfOrderLength
import Definitions.hex_62.hex_4f.Def_ReciprocityTheory_DualLattices_BasechangeProjectorIdempotentAction
import Definitions.hex_c3.hex_b4.Def_ReciprocityTheory_DualLattices_SmithNormalFormStatement
import Definitions.hex_bf.hex_91.Def_ReciprocityTheory_DualLattices_LengthDegreeOfWdetFrobenius
import Definitions.hex_25.hex_3b.Def_ReciprocityTheory_DualLattices_LengthDegreeOfFrobenius
import Theorems.hex_1d.hex_c7.Thm_ReciprocityTheory_PGsh_Up_wdet_of_smith_normal_form
import Theorems.hex_75.hex_df.Thm_ReciprocityTheory_PGsh_Up_smith_normal_form_statement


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
theorem _root_.solution : CokernelLengthComparisonStatement := wdet_of_smith_normal_form smith_normal_form_statement
end ReciprocityTheory.PGsh.Up
