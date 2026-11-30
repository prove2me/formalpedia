-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.Nblk_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:41:21.405522+00:00
-- url     : https://prove2.me/submissions/cd8fcb9d-7bce-44d3-bc48-bd1a7934668d

import Definitions.hex_8c.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_BFDefs
import Definitions.hex_59.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FinrankTensor
import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
import Definitions.hex_8e.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_MemIntPolOfCoeff
import Theorems.hex_04.hex_f9.Thm_Formalism_MainNotions_ColumnSystems_Pf_specConst_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (C0 CE1 CE2 : ℝ) (X : Loc) (j : Fin (numSeg X.TT)) (b : SegBlock (segS X.TT j) X.m) :
    Nblk C0 CE1 CE2 X j b ≠ 0 := by
  unfold Nblk
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun x _ => Nat.factorial_ne_zero _) (specConst_ne _ _ _)
end Formalism.MainNotions.ColumnSystems.Pf
