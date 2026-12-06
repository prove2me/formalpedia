-- Prove2me | Definitions.hex_fa.hex_e7.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_LogAbsEqLogIdeleNorm
-- name    : Development_DiscreteGroups_PiInvariants_CompactSupportTwists_LogAbsEqLogIdeleNorm
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:13:56.063478+00:00
-- url     : https://prove2.me/theorems/fae7212a-4967-50cd-a114-bac69e5fe5ba
-- title:
--   Log Abs Eq Log Idele Norm
-- statement:
--   Definitions and structural lemmas for Log Abs Eq Log Idele Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/LogAbsEqLogIdeleNorm.lean

import Definitions.hex_cb.hex_3c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_PowerBoundFastDecay
import Definitions.hex_ce.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_AdelicCMFields_UnitaryHeckeCharacterIdele
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.all false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.Desc
namespace DiscreteGroups.T1.G
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
end DiscreteGroups.T1.G


