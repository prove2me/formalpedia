-- Prove2me | Definitions.hex_26.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VactVmul
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_VactVmul
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T04:00:46.118316+00:00
-- url     : https://prove2.me/theorems/26a202de-2410-41b0-a1d6-4e9ec51c768e
-- title:
--   Vact Vmul
-- statement:
--   Definitions and structural lemmas for Vact Vmul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VactVmul.lean

import Mathlib
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_1a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeierstrassPTorsionIsModularFamilyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Matrix ModularForm ComplexConjugate
open GlobalTheory.QFam GlobalTheory.WpFam
namespace GlobalTheory.WpFamGL
end GlobalTheory.WpFamGL


