-- Prove2me | Definitions.hex_cb.hex_1a.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_IotaBounded
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_IotaBounded
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T11:35:51.615051+00:00
-- url     : https://prove2.me/theorems/cb1ae8cf-2753-59bb-a0f5-f0ceddc36055
-- title:
--   Iota Bounded
-- statement:
--   Definitions and structural lemmas for Iota Bounded, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/IotaBounded.lean

import Definitions.hex_9c.hex_f5.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Comparison
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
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
abbrev NC : Type := ↥(normInteger ℂ_[l])
def iotaF : ACris.ACris ℂ_[l] l →+* Reformulated.AutPerF.BdRPlus l (NC l) := ACris.iota ℂ_[l] l
end Formalism.BasicNotions.CmpTie.Incl


