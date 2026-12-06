-- Prove2me | solution 2 for GlobalTheory.ToricDistributionObj.toricSumFormula_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:24:03.974633+00:00
-- url     : https://prove2.me/submissions/64a2d2a6-19e2-4980-8957-16de287567f7

import Mathlib
import Definitions.hex_ea.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsHeckeLOfHasInf
import Definitions.hex_22.hex_db.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_OddWindowBounds
import Definitions.hex_67.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToricSumEqHeckeLValueMulAuxiliaryFactors
import Definitions.hex_14.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DistributionRelationObj
import Theorems.hex_13.hex_c1.Thm_GlobalTheory_ToricDistribution_exists_isHeckeL_of_hasInf
import Theorems.hex_10.hex_62.Thm_GlobalTheory_ToricSumValue_toricSum_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions GlobalTheory.CMVal GlobalTheory.ToricDenom GlobalTheory.ToricDistribution
open GlobalTheory GlobalTheory.ToricDistributionObj
namespace GlobalTheory.ToricDistributionObj
theorem _root_.solution : ToricSumFormula :=
  GlobalTheory.ToricSumValue.toricSum_eq exists_isHeckeL_of_hasInf
end GlobalTheory.ToricDistributionObj
