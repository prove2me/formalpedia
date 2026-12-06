-- Prove2me | Definitions.hex_a9.hex_45.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_TwtrContOfMem
-- name    : Development_DiscreteGroups_PiInvariants_CompactSupportTwists_TwtrContOfMem
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:19:39.991601+00:00
-- url     : https://prove2.me/theorems/a9458db9-bc39-50f4-80de-37ccce575466
-- title:
--   Twtr Cont Of Mem
-- statement:
--   Definitions and structural lemmas for Twtr Cont Of Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/TwtrContOfMem.lean

import Definitions.hex_7d.hex_02.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RSplitCore2
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.Desc
namespace DiscreteGroups.T1.G
attribute [local instance] borelH
section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
end
end DiscreteGroups.T1.G
end


