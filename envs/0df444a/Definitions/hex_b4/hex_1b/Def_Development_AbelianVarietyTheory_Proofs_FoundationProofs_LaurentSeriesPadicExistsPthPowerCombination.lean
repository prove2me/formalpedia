-- Prove2me | Definitions.hex_b4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LaurentSeriesPadicExistsPthPowerCombination
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_LaurentSeriesPadicExistsPthPowerCombination
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T16:04:27.975055+00:00
-- url     : https://prove2.me/theorems/b41b69c5-2247-5a1f-a5ff-52368b7fa311
-- title:
--   Laurent Series Padic Exists Pth Power Combination
-- statement:
--   Definitions and structural lemmas for Laurent Series Padic Exists Pth Power Combination, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LaurentSeriesPadicExistsPthPowerCombination.lean

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_6d.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LaurentSeriesEqSumSingleMulPowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
noncomputable section
namespace GlobalTheory.K5.LauZ
variable (p : ℕ) [hp : Fact p.Prime]
def red : Lau p →+* LaurentSeries (ZMod p) where
  toFun f := f.map (PadicInt.toZMod (p := p)).toNonUnitalRingHom
  map_one' := by
    ext n
    show PadicInt.toZMod ((1 : Lau p).coeff n) = (1 : LaurentSeries (ZMod p)).coeff n
    rw [HahnSeries.coeff_one, HahnSeries.coeff_one]
    split_ifs <;> simp
  map_mul' x y := HahnSeries.map_mul _
  map_zero' := by ext n; simp
  map_add' x y := by ext n; simp
def lift (F : LaurentSeries (ZMod p)) : Lau p :=
  ⟨fun n => ((F.coeff n).val : ℤ_[p]), F.isPWO_support'.mono fun n hn => by
    simp only [Function.mem_support] at hn ⊢
    intro h; apply hn; rw [h]; simp⟩
end GlobalTheory.K5.LauZ
end


