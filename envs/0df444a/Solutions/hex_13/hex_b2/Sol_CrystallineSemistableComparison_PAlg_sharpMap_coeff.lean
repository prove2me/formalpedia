-- Prove2me | solution 1 for CrystallineSemistableComparison.PAlg.sharpMap_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:26:17.049712+00:00
-- url     : https://prove2.me/submissions/3cac473e-8610-458f-aa8b-bbcabc87149a

import Mathlib
import Definitions.hex_d8.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_MapUgAlgebraMap
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective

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
theorem _root_.solution (x : A.W) : A.aToU1 (x.coeff 0) = Ideal.Quotient.mk _ (A.th x) :=
  RingHom.liftOfSurjective_comp_apply _ _ _ x
end CrystallineSemistableComparison.PAlg
