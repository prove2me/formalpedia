-- Prove2me | solution 1 for ReciprocityTheory.PGsh.Up.wdet_of_smith_normal_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:36:41.610149+00:00
-- url     : https://prove2.me/submissions/1a4fc3ed-7ac5-45ec-9dc5-bfe07b4bc4b4

import Definitions.hex_47.hex_76.Def_ReciprocityTheory_DualLattices_InvolutionPermApplyZero
import Definitions.hex_f1.hex_2b.Def_ReciprocityTheory_DualLattices_WdetDegreeOfSmithRestrict
import Definitions.hex_96.hex_b2.Def_ReciprocityTheory_DualLattices_RestrictHopfOrderLength
import Definitions.hex_62.hex_4f.Def_ReciprocityTheory_DualLattices_BasechangeProjectorIdempotentAction
import Definitions.hex_c3.hex_b4.Def_ReciprocityTheory_DualLattices_SmithNormalFormStatement
import Definitions.hex_bf.hex_91.Def_ReciprocityTheory_DualLattices_LengthDegreeOfWdetFrobenius
import Definitions.hex_25.hex_3b.Def_ReciprocityTheory_DualLattices_LengthDegreeOfFrobenius
import Theorems.hex_a0.hex_fc.Thm_ReciprocityTheory_PGsh_Up_cokernelLengthComparison_of
import Theorems.hex_86.hex_9d.Thm_ReciprocityTheory_PGsh_Up_restrict_hopfOrder_length
import Theorems.hex_a0.hex_b2.Thm_ReciprocityTheory_PGsh_Up_restrictedHopfOrderApproximation
import Theorems.hex_9d.hex_92.Thm_ReciprocityTheory_PGsh_Up_wdetDegree_of_smith_restrict
import Theorems.hex_d3.hex_34.Thm_ReciprocityTheory_PGsh_Up_wdetLen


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
theorem _root_.solution (hS : EigenQuotientSmithStatement) : CokernelLengthComparisonStatement :=
  cokernelLengthComparison_of wdetLen (wdetDegree_of_smith_restrict hS restrict_hopfOrder_length restrictedHopfOrderApproximation)
end ReciprocityTheory.PGsh.Up
