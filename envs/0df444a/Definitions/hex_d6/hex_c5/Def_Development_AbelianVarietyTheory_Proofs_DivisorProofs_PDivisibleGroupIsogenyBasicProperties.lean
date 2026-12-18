-- Prove2me | Definitions.hex_d6.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleGroupIsogenyBasicProperties
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleGroupIsogenyBasicProperties
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T02:48:48.314978+00:00
-- url     : https://prove2.me/theorems/d6c59086-0c13-52d9-aacb-777a8bfd403f
-- title:
--   PDivisible Group Isogeny Basic Properties
-- statement:
--   Definitions and structural lemmas for PDivisible Group Isogeny Basic Properties, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivisibleGroupIsogenyBasicProperties.lean

import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_89.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerEqRangeOfRangeEqKer
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_3a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivHomDivisibleByPowOfKillsPowTorsionStatement
import Definitions.hex_85.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BialgHomSurjectiveIffFinrankKernelQuotientEqOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu
namespace GlobalTheory.Dieu
section
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
variable [CharP k p]
end
end GlobalTheory.Dieu


