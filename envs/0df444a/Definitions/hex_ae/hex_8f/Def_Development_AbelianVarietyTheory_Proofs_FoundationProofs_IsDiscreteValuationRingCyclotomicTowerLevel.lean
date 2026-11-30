-- Prove2me | Definitions.hex_ae.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingCyclotomicTowerLevel
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingCyclotomicTowerLevel
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T12:32:46.089797+00:00
-- url     : https://prove2.me/theorems/ae8f2c60-5192-4e4b-b52c-dd9055b2422a
-- title:
--   Is Discrete Valuation Ring Cyclotomic Tower Level
-- statement:
--   Definitions and structural lemmas for Is Discrete Valuation Ring Cyclotomic Tower Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsDiscreteValuationRingCyclotomicTowerLevel.lean

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_cd.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompletedLaurentIsDVRStatementStatement
import Definitions.hex_43.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBasisOnZetaPowMulQPowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.K5.OnDVR
open Polynomial GlobalTheory.K5
variable (p : ℕ) [Fact p.Prime]
def redLau : Lau p →+* LaurentSeries (ZMod p) where
  toFun x := x.map (PadicInt.toZMod (p := p))
  map_one' := by
    ext i
    by_cases h : i = 0 <;> simp [h]
  map_mul' x y := HahnSeries.map_mul (PadicInt.toZMod (p := p) : ℤ_[p] →ₙ+* ZMod p)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp
end GlobalTheory.K5.OnDVR


