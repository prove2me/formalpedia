-- Prove2me | Definitions.hex_72.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupIsogenyHeightEqDualSameDegree
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupIsogenyHeightEqDualSameDegree
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T02:13:42.825355+00:00
-- url     : https://prove2.me/theorems/727d1b5d-766c-53af-b625-51f39090b571
-- title:
--   PDiv Group Isogeny Height Eq Dual Same Degree
-- statement:
--   Definitions and structural lemmas for PDiv Group Isogeny Height Eq Dual Same Degree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivGroupIsogenyHeightEqDualSameDegree.lean

import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_89.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerEqRangeOfRangeEqKer
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu
namespace GlobalTheory.Dieu
section Height
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
end Height
end GlobalTheory.Dieu


