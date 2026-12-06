-- Prove2me | solution 2 for GlobalTheory.WeightPart.dg_mul_dg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:32:45.454015+00:00
-- url     : https://prove2.me/submissions/744103f0-b604-4985-bcf0-f2f53fc5ac2c

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_26.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeightPreservingPartNonLoweringUnit
import Theorems.hex_77.hex_66.Thm_GlobalTheory_WeightPart_ext_sand
import Theorems.hex_0f.hex_a9.Thm_GlobalTheory_WeightPart_sand_mul
import Theorems.hex_45.hex_9f.Thm_GlobalTheory_WeightPart_sand_dg
import Theorems.hex_7d.hex_d6.Thm_Formalism_LFunctionChainParameters_characterSumData_PB_ortho
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut
open scoped TensorProduct
open GlobalTheory.Mem.UnipCocompact
open GlobalTheory GlobalTheory.WeightPart
variable {S ι : Type} [Ring S] [Fintype ι] {ε : ι → S} {w : ι → ℤ}
namespace GlobalTheory.WeightPart
theorem _root_.solution (he : CompleteOrthogonalIdempotents ε) {x y : S} (h : x * y = 1)
    (hx : ∀ a b, w a < w b → ε a * x * ε b = 0) (hy : ∀ a b, w a < w b → ε a * y * ε b = 0) :
    dg ε w x * dg ε w y = 1 := by
  refine ext_sand he fun a b => ?_
  by_cases hab : w a = w b
  · rw [← h, sand_mul he, sand_mul he]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [sand_dg he, sand_dg he]
    rcases lt_trichotomy (w a) (w c) with h1 | h1 | h1
    · rw [if_neg h1.ne, hx a c h1, zero_mul, zero_mul]
    · rw [if_pos h1, if_pos (h1 ▸ hab)]
    · rw [if_neg h1.ne', hy c b (hab ▸ h1), zero_mul, mul_zero]
  · rw [mul_one, he.ortho (fun e => hab (congrArg w e)), sand_mul he]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [sand_dg he, sand_dg he]
    by_cases h1 : w a = w c
    · rw [if_neg (show ¬ w c = w b from h1 ▸ hab), mul_zero]
    · rw [if_neg h1, zero_mul]
end GlobalTheory.WeightPart
