-- Prove2me | solution 1 for GlobalTheory.SquareZeroLift.isUnit_toAway
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:07:21.031806+00:00
-- url     : https://prove2.me/submissions/7e7fd3e3-5574-4764-96a0-36a65b731adf

import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_4d.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgHomLiftSquareZeroOfFormallyEtaleAwayDepth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.SquareZeroLift
variable {R : Type} [CommRing R] (S : Type) [CommRing S] [Algebra R S]
namespace GlobalTheory.SquareZeroLift
theorem _root_.solution (g : R) : IsUnit (algebraMap R (Localization.Away (algebraMap R S g)) g) := by
  rw [IsScalarTower.algebraMap_apply R S]
  exact IsLocalization.Away.algebraMap_isUnit (algebraMap R S g)
end GlobalTheory.SquareZeroLift
