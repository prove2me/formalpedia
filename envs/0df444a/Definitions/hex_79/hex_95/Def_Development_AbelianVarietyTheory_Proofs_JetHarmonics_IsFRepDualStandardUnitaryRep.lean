-- Prove2me | Definitions.hex_79.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsFRepDualStandardUnitaryRep
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsFRepDualStandardUnitaryRep
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T04:54:00.850359+00:00
-- url     : https://prove2.me/theorems/79955366-bb13-46ec-8b68-ab7ed2081b1f
-- title:
--   Is FRep Dual Standard Unitary Rep
-- statement:
--   Definitions and structural lemmas for Is FRep Dual Standard Unitary Rep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsFRepDualStandardUnitaryRep.lean

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
namespace GlobalTheory
namespace DualFRep
variable {n : ℕ}
end DualFRep
end GlobalTheory


