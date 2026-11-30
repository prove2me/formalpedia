-- Prove2me | Definitions.hex_71.hex_59.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExtendByZeroAntitoneOffBreak
-- name    : Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExtendByZeroAntitoneOffBreak
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T16:08:36.558143+00:00
-- url     : https://prove2.me/theorems/71596ee6-91ba-5539-919f-7439dadec86f
-- title:
--   Extend By Zero Antitone Off Break
-- statement:
--   Definitions and structural lemmas for Extend By Zero Antitone Off Break, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExtendByZeroAntitoneOffBreak.lean

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_FreeBallIffOfDimXEqZero
import Definitions.hex_f8.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LowestWeightFunctionMulEq
import Definitions.hex_16.hex_74.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsOrthonormalOfLinearIndependent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
namespace GlobalTheory.LowestBound
noncomputable def rowMix {r : ℕ} (k : ℕ) (Y : Matrix (Fin r) (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun i j => if (i : ℕ) < k then Y i j else (1 : Matrix (Fin r) (Fin r) ℂ) i j
def ext0 {r : ℕ} (la : Fin r → ℤ) (j : ℕ) : ℤ := if h : j < r then la ⟨j, h⟩ else 0
noncomputable def minorProd {r : ℕ} (la : Fin r → ℤ) (Y : Matrix (Fin r) (Fin r) ℂ) : ℂ :=
  ∏ k : Fin r, lminor Y k.succ ^ (ext0 la k - ext0 la (k + 1))
end GlobalTheory.LowestBound


