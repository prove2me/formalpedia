-- Prove2me | solution 1 for AutobidInapprox.seq_ros_cumulative
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:27:16.972826+00:00
-- url     : https://prove2.me/submissions/dd7601a1-2df9-4dff-91af-9249e7581258

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (T : ℕ)
    (hT : 1 ≤ T) (β : ℝ) (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (i : N) :
    ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j ≥
      (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.highestOther (m t) i j - β) ↔
      I.cumPayment m x i T - β * T ≤ I.cumValue x i T := by
  unfold Instance.cumPayment Instance.cumValue
  set V := ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j
  set P := ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.highestOther (m t) i j
  have hTp : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have e1 : (1 / (T : ℝ)) * V = V / T := by ring
  have e2 : (1 / (T : ℝ)) * P = P / T := by ring
  rw [ge_iff_le, e1, e2, sub_le_iff_le_add, div_le_iff₀ hTp, add_mul, div_mul_cancel₀ _ hTp.ne']
  constructor <;> intro h <;> linarith
