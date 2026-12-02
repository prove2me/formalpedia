-- Prove2me | solution 1 for ReciprocityTheory.PGsh.Up.lengthDegree_of_frobenius
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T03:14:57.76595+00:00
-- url     : https://prove2.me/submissions/c2abe4ae-dc50-43ca-9ce8-02a69bf64f0f

import Definitions.hex_47.hex_76.Def_ReciprocityTheory_DualLattices_InvolutionPermApplyZero
import Definitions.hex_f1.hex_2b.Def_ReciprocityTheory_DualLattices_WdetDegreeOfSmithRestrict
import Definitions.hex_96.hex_b2.Def_ReciprocityTheory_DualLattices_RestrictHopfOrderLength
import Definitions.hex_62.hex_4f.Def_ReciprocityTheory_DualLattices_BasechangeProjectorIdempotentAction
import Definitions.hex_c3.hex_b4.Def_ReciprocityTheory_DualLattices_SmithNormalFormStatement
import Definitions.hex_bf.hex_91.Def_ReciprocityTheory_DualLattices_LengthDegreeOfWdetFrobenius
import Definitions.hex_25.hex_3b.Def_ReciprocityTheory_DualLattices_LengthDegreeOfFrobenius
import Theorems.hex_d3.hex_34.Thm_ReciprocityTheory_PGsh_Up_wdetLen
import Theorems.hex_9d.hex_92.Thm_ReciprocityTheory_PGsh_Up_wdetDegree_of_smith_restrict
import Theorems.hex_75.hex_df.Thm_ReciprocityTheory_PGsh_Up_smith_normal_form_statement
import Theorems.hex_a0.hex_b2.Thm_ReciprocityTheory_PGsh_Up_restrictedHopfOrderApproximation
import Theorems.hex_86.hex_9d.Thm_ReciprocityTheory_PGsh_Up_restrict_hopfOrder_length
import Theorems.hex_8c.hex_a2.Thm_ReciprocityTheory_PGsh_Up_lengthDegree_of_wdet_parts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up
theorem solution (hU7 : UnramifiedCokernelLengthStatement) : CokernelLowerBoundStatement := by
  first
  | exact (ReciprocityTheory.PGsh.Up.lengthDegree_of_wdet_parts ReciprocityTheory.PGsh.Up.wdetLen (ReciprocityTheory.PGsh.Up.wdetDegree_of_smith_restrict ReciprocityTheory.PGsh.Up.smith_normal_form_statement ReciprocityTheory.PGsh.Up.restrict_hopfOrder_length ReciprocityTheory.PGsh.Up.restrictedHopfOrderApproximation) hU7)
  | (intros; exact (ReciprocityTheory.PGsh.Up.lengthDegree_of_wdet_parts ReciprocityTheory.PGsh.Up.wdetLen (ReciprocityTheory.PGsh.Up.wdetDegree_of_smith_restrict ReciprocityTheory.PGsh.Up.smith_normal_form_statement ReciprocityTheory.PGsh.Up.restrict_hopfOrder_length ReciprocityTheory.PGsh.Up.restrictedHopfOrderApproximation) hU7))
  | (apply ReciprocityTheory.PGsh.Up.lengthDegree_of_wdet_parts <;> first | assumption | infer_instance)
