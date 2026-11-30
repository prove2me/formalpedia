-- Prove2me | Definitions.hex_28.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCarryCocycleCoboundaryOfNorms
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCarryCocycleCoboundaryOfNorms
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T11:46:40.101939+00:00
-- url     : https://prove2.me/theorems/2875caf6-538a-4fc1-a39c-c9723e142f04
-- title:
--   Kummer Carry Cocycle Coboundary Of Norms
-- statement:
--   Definitions and structural lemmas for Kummer Carry Cocycle Coboundary Of Norms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerCarryCocycleCoboundaryOfNorms.lean

import Mathlib
import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_2e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerExponentOfGaloisElementIsKummerCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NeedB Polynomial
open scoped IntermediateField
namespace GlobalTheory.NeedB.NormCob
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
end GlobalTheory.NeedB.NormCob


