-- Prove2me | Definitions.hex_24.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStrictHenselizationAtMaximal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStrictHenselizationAtMaximal
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T10:37:48.556394+00:00
-- url     : https://prove2.me/theorems/246eb633-6e22-51ed-9713-29f53eb3dc16
-- title:
--   Exists Strict Henselization At Maximal
-- statement:
--   Definitions and structural lemmas for Exists Strict Henselization At Maximal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsStrictHenselizationAtMaximal.lean

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHenselisation
import Definitions.hex_a1.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStrictHenselisationOfDirectedUnion
import Definitions.hex_56.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IndEtaleComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
namespace GlobalTheory.HensMax
open IsLocalRing
end GlobalTheory.HensMax


