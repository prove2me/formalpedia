-- Prove2me | solution 1 for GlobalTheory.Diag.PG.DatumModel.thresh_of_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T14:40:18.02926+00:00
-- url     : https://prove2.me/submissions/e74cbe65-7daa-45ca-9728-6d1819abb6d6

import Mathlib
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Definitions.hex_23.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SmallHostRootDiscriminantLe
import Definitions.hex_12.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OneScaleDatumRelabelRec
import Definitions.hex_c6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InhabitedAtLargeScale
import Definitions.hex_86.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_CosetExpUnique
import Theorems.hex_bf.hex_1c.Thm_GlobalTheory_Diag_PG_Wit_a_thresholds
import Theorems.hex_7b.hex_a7.Thm_GlobalTheory_Hk_LFamPos_positivity
import Theorems.hex_68.hex_89.Thm_GlobalTheory_Mem_RayNo_Rel_symm
import Theorems.hex_4f.hex_09.Thm_GlobalTheory_Mem_RayNo_Rel_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG GlobalTheory.Diag.PG.DatumModel
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField GlobalTheory.Diag.PG.Inhab
namespace GlobalTheory.Diag.PG.DatumModel
theorem _root_.solution {x eps y f k N S eta v d : ℝ} (hx : 1 < x) (hy : 1000 ≤ y) (X3 : y ^ 3 ≤ x ^ (eps / 3))
    (X4 : x ^ (eps / 3) ≤ y ^ 4) (hL : x ^ eps = y ^ 10) (b1 : x ≤ Real.exp y) (b2 : x ^ ((11 : ℝ) / 2) ≤ Real.exp y)
    (f0 : 0 ≤ f) (k0 : 0 ≤ k) (N0 : 0 ≤ N) (S0 : 0 ≤ S) (e0 : 0 ≤ eta) (bf : f ≤ Real.exp y) (bk : k ≤ Real.exp y)
    (bN : N ≤ Real.exp y) (bS : S ≤ Real.exp y) (be : eta ≤ Real.exp y) (bv : v ≤ Real.exp (y ^ 5))
    (hd : 2 * x ^ ((11 : ℝ) / 2) < d) : ThreshNums x eps f k N S eta v d := by
  have hY0 : 0 ≤ x ^ ((11 : ℝ) / 2) := by positivity
  have hM : 1001 ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have pw : ∀ n : ℕ, Real.exp y ^ n = Real.exp (n * y) := fun n => (Real.exp_nat_mul y n).symm
  have y1 : 1 ≤ y := by linarith
  have p2 : 1000 * y ≤ y ^ 2 := by nlinarith
  have p3 : y ^ 2 ≤ y ^ 3 := pow_le_pow_right₀ y1 (by norm_num)
  have p4 : y ^ 3 ≤ y ^ 4 := pow_le_pow_right₀ y1 (by norm_num)
  have p5 : y ^ 4 ≤ y ^ 5 := pow_le_pow_right₀ y1 (by norm_num)
  have p10 : 2 * y ^ 5 ≤ y ^ 10 := by
    have : y ^ 10 = y ^ 5 * y ^ 5 := by ring
    nlinarith
  obtain ⟨a1, a2⟩ := Wit.a_thresholds (x := x) (eps := eps) (v := v)
    (by rw [bx, hL]; exact b2.trans (Real.exp_le_exp.2 (by linarith)))
    (by
      rw [bx, hL]
      calc _ ≤ x ^ ((11 : ℝ) / 2) * Real.exp (y ^ 5) := by gcongr
        _ ≤ Real.exp y * Real.exp (y ^ 5) := by gcongr
        _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith))
  refine ⟨hx, a1, a2, ?_, ?_, hd, ?_⟩
  · calc _ ≤ Real.exp y * Real.exp y * Real.exp y := by gcongr
      _ ≤ _ := by rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  · have h1 : f * N ^ 2 ≤ Real.exp y ^ 3 := by
      calc _ ≤ Real.exp y * Real.exp y ^ 2 := by gcongr
        _ = _ := by ring
    have h2 : Real.exp y ≤ Real.exp y ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have h3 : S + eta + f * N ^ 2 ≤ Real.exp y ^ 4 := by
      have : Real.exp y ^ 4 = Real.exp y ^ 3 * Real.exp y := by ring
      have : 0 < Real.exp y ^ 3 := by positivity
      nlinarith
    calc _ ≤ (Real.exp y ^ 4) ^ 2 * Real.exp y ^ 3 := by gcongr
      _ = Real.exp y ^ 11 := by ring
      _ ≤ _ := by rw [pw, bx, hL]; exact Real.exp_le_exp.2 (by push_cast; linarith)
  · have h3 : N + 4 * S + 1 ≤ Real.exp y ^ 2 := by nlinarith
    calc _ ≤ Real.exp y ^ 2 * Real.exp y * Real.exp (y ^ 4) := by gcongr
      _ ≤ _ := by
        rw [pw, bx, hL, ← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by push_cast; linarith)
end GlobalTheory.Diag.PG.DatumModel
