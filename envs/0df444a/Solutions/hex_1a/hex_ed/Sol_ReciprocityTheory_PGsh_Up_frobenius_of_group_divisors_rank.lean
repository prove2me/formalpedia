-- Prove2me | solution 1 for ReciprocityTheory.PGsh.Up.frobenius_of_group_divisors_rank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:03:43.705215+00:00
-- url     : https://prove2.me/submissions/d20d2d4b-0b50-491e-9362-fa5450f49ebd

import Definitions.hex_71.hex_d0.Def_ReciprocityTheory_DualLattices_UnramifiedCokernelLengthOfLengthEigenLengthProduct
import Definitions.hex_78.hex_9d.Def_ReciprocityTheory_DualLattices_EqZeroOfIsoZero
import Definitions.hex_eb.hex_4d.Def_ReciprocityTheory_DualLattices_MatEquivApply
import Definitions.hex_8d.hex_a5.Def_ReciprocityTheory_DualLattices_EigenLengthProductStatementHolds
import Definitions.hex_45.hex_14.Def_ReciprocityTheory_DualLattices_LenEx
import Definitions.hex_5f.hex_4e.Def_ReciprocityTheory_DualLattices_MonomialsSpanOfProdEq
import Definitions.hex_c7.hex_43.Def_ReciprocityTheory_DualLattices_EigenLiftsFrobenius
import Definitions.hex_f4.hex_cc.Def_ReciprocityTheory_DualLattices_ElementaryDivisorStatement
import Definitions.hex_57.hex_28.Def_ReciprocityTheory_DualLattices_RankEqRankOfPermAndZero
import Definitions.hex_2e.hex_02.Def_ReciprocityTheory_DualLattices_LiftMonomialDeterminantStatementHolds
import Definitions.hex_e6.hex_ed.Def_ReciprocityTheory_DualLattices_FrobeniusBlock
import Definitions.hex_7b.hex_48.Def_ReciprocityTheory_DualLattices_SumX
import Definitions.hex_21.hex_7f.Def_ReciprocityTheory_DualLattices_EmbeddingSeparatingGroup
import Definitions.hex_81.hex_52.Def_ReciprocityTheory_DualLattices_FrobeniusOfGroupDivisorsRank
import Theorems.hex_cb.hex_91.Thm_ReciprocityTheory_PGsh_Up_unramifiedCokernelLength_of_eigen_elementaryDivisor_rank_lifts
import Theorems.hex_9a.hex_75.Thm_ReciprocityTheory_PGsh_Up_frob_of
import Theorems.hex_b9.hex_63.Thm_ReciprocityTheory_PGsh_Up_monomials_span_of_prod_eq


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
theorem _root_.solution (hG : EmbeddingSeparatingGroupStatement) (hE : EigenElementaryDivisorStatement) (hR : EigenRankStatement)
    (hF1 : LiftMonomialDeterminantStatement) (hF2 : FrobeniusBlockStatement) (hF3 : FrobeniusLengthBoundStatement) : UnramifiedCokernelLengthStatement :=
  unramifiedCokernelLength_of_eigen_elementaryDivisor_rank_lifts hG hE hR monomials_span_of_prod_eq (frob_of hF1 hF2 hF3)
end ReciprocityTheory.PGsh.Up
