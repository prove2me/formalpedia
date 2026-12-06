-- Prove2me | Definitions.hex_85.hex_d8.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_RationalRingEquivalences_IsLogCore
-- name    : Development_WeilBound_CoreStatements_PeriodRingComparison_RationalRingEquivalences_IsLogCore
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T04:02:42.314153+00:00
-- url     : https://prove2.me/theorems/85d8c811-54bb-5c72-93a7-4ae0208d39bf
-- title:
--   Is Log Core
-- statement:
--   Definitions and structural lemmas for Is Log Core, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/RationalRingEquivalences/IsLogCore.lean

import Mathlib
import Definitions.hex_0b.hex_fd.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_AcrisNAlgebraMapAinf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.PAdicHodge
namespace Cmp6
variable (l : ℕ) [Fact l.Prime]
def IsLogA (ε : PreTilt ↥(PadicComplexInt l) l) (y : Reformulated.AutPerF.BdRPlus l (OC l)) : Prop :=
  ∀ n : ℕ, y - ∑ i ∈ Finset.Ico 1 n, algebraMap ℚ (Reformulated.AutPerF.BdRPlus l (OC l)) ((-1) ^ (i + 1) / i) *
    (algebraMap (Reformulated.AutPerF.Ainf l (OC l)) (Reformulated.AutPerF.BdRPlus l (OC l))
      (WittVector.teichmuller l ε) - 1) ^ i ∈ RingHom.ker (Reformulated.AutPerF.BdRPlus.thetaC l (PadicComplexInt l)) ^ n
end Cmp6


