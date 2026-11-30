-- Prove2me | Definitions.hex_30.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveHahnSeriesInvertibleModPrimePow
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveHahnSeriesInvertibleModPrimePow
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T11:51:09.627188+00:00
-- url     : https://prove2.me/theorems/301394ea-63ee-4560-afab-5835e34566d9
-- title:
--   Primitive Hahn Series Invertible Mod Prime Pow
-- statement:
--   Definitions and structural lemmas for Primitive Hahn Series Invertible Mod Prime Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrimitiveHahnSeriesInvertibleModPrimePow.lean

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_6d.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationSubringNonunitsPowModEqZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
namespace GlobalTheory.PrimInv
variable {Ω : Type} [Field Ω]
def IntS (A : ValuationSubring Ω) (Y : HahnSeries ℚ Ω) : Prop := ∀ r, Y.coeff r ∈ A
def LatS (L : ℕ) (Y : HahnSeries ℚ Ω) : Prop := ∀ r, Y.coeff r ≠ 0 → ∃ k : ℤ, r * L = k
def DivS (A : ValuationSubring Ω) (c : Ω) (Y : HahnSeries ℚ Ω) : Prop := ∀ r, ∃ z ∈ A, Y.coeff r = c * z
section Int
variable {A : ValuationSubring Ω}
end Int
section Lat
variable {L : ℕ}
end Lat
section Div
variable {A : ValuationSubring Ω}
end Div
end GlobalTheory.PrimInv
namespace GlobalTheory.PrimInv
variable {Ω : Type} [Field Ω]
end GlobalTheory.PrimInv
namespace GlobalTheory
end GlobalTheory


