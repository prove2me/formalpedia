-- Prove2me | Definitions.hex_48.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowersOfCompOnGenerators
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowersOfCompOnGenerators
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:07:43.212674+00:00
-- url     : https://prove2.me/theorems/48b51e68-7531-5620-adf5-8f935e57302e
-- title:
--   Exists Divided Powers Of Comp On Generators
-- statement:
--   Definitions and structural lemmas for Exists Divided Powers Of Comp On Generators, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDividedPowersOfCompOnGenerators.lean

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_91.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowerEvalTwoVarsRingHomStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.PDA
open MvPolynomial Finset
def dpBas2 (p : ℕ × ℕ) : MvPolynomial (Fin 2) ℚ :=
  ((p.1.factorial : ℚ)⁻¹ • X 0 ^ p.1) * ((p.2.factorial : ℚ)⁻¹ • X 1 ^ p.2)
end GlobalTheory.PDA


