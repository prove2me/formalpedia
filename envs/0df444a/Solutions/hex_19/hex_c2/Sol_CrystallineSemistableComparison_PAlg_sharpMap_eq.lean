-- Prove2me | solution 1 for CrystallineSemistableComparison.PAlg.sharpMap_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:35:15.742978+00:00
-- url     : https://prove2.me/submissions/c9a2ddd4-74ea-4ca7-b5bf-db2b50c45b7a

import Mathlib
import Definitions.hex_d8.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_MapUgAlgebraMap
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Theorems.hex_13.hex_b2.Thm_CrystallineSemistableComparison_PAlg_sharpMap_coeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
variable {l : ℕ} [Fact l.Prime] (A : PAlg l)
namespace CrystallineSemistableComparison.PAlg
theorem _root_.solution (a : A.A) : A.aToU1 a = Ideal.Quotient.mk _ (A.sharp a) := by
  have := A.sharpMap_coeff (WittVector.teichmuller l a)
  rwa [WittVector.teichmuller_coeff_zero] at this
end CrystallineSemistableComparison.PAlg
