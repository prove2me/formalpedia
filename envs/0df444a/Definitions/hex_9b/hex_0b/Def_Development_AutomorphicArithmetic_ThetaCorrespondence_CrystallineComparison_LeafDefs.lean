-- Prove2me | Definitions.hex_9b.hex_0b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_LeafDefs
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_LeafDefs
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T04:41:47.765944+00:00
-- url     : https://prove2.me/theorems/9b0b4b00-de86-57b8-8f15-f4efff0e6963
-- title:
--   Leaf Defs
-- statement:
--   Definitions and structural lemmas for Leaf Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/LeafDefs.lean

import Definitions.hex_e6.hex_f4.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_Assembly
import Definitions.hex_cb.hex_1a.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_IotaBounded
import Definitions.hex_b7.hex_14.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_EqToBdRPlusOfBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.BasicNotions.CmpTie.Incl
open GroundTheory.PAdicHodge
variable (l : ℕ) [Fact l.Prime]
def iotaP : ACris.ACris ℂ_[l] l →+* Formalism.Per6.BdRp l := ACris.iota ℂ_[l] l
def jOC : Reformulated.AutPerF.Acris l (Cmp6.OC l) →+* Reformulated.AutPerF.BdRPlus l (Cmp6.OC l) :=
  ((Cmp6.cP l).symm.toRingHom.comp (iotaP l)).comp (Cmp6.cA l).toRingHom
end Formalism.BasicNotions.CmpTie.Incl


