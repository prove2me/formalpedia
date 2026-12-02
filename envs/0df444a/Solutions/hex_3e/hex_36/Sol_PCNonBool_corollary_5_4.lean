-- Prove2me | solution 1 for PCNonBool.corollary_5_4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:04:57.396099+00:00
-- url     : https://prove2.me/submissions/5852bb42-b087-4e6e-a8e2-1856bc345c37
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_f3.hex_f1.Def_PCNonBool_BipGraph
import Definitions.hex_40.hex_a0.Def_PCNonBool_Var
import Definitions.hex_45.hex_cd.Def_PCNonBool_IsBoundaryExpander
import Definitions.hex_39.hex_3a.Def_PCNonBool_redPM
import Definitions.hex_e2.hex_f4.Def_PCNonBool_IsRefutation
import Definitions.hex_cc.hex_01.Def_PCNonBool_fphp
import Definitions.hex_b9.hex_25.Def_PCNonBool_pdegSeq
import Theorems.hex_c1.hex_d2.Thm_PCNonBool_theorem_5_2
import Theorems.hex_4d.hex_4f.Thm_PCNonBool_fact_5_3

section
namespace PCNonBool

theorem chk_corollary_5_4 {F : Type*} [Field F] {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] (hF : ringChar F ≠ 2)
    (G : BipGraph U V) (s Δ : ℕ) (c : ℝ) (hs : s ≠ 0) (hc : c ≠ 0) (hΔ : 0 < Δ)
    (hG : IsBoundaryExpander G s Δ c) (π : List (MvPolynomial (Var G) F))
    (hπ : IsRefutation redPM (fphp G) π) :
    c * s / (2 * Δ) < (pdegSeq G π : ℝ) := by
  set x : ℝ := c * s / (2 * Δ) with hx
  by_cases hx0 : x < 0
  · exact lt_of_lt_of_le hx0 (Nat.cast_nonneg _)
  push_neg at hx0
  have key := fact_5_3 hF G ((⌊x⌋₊ + 1 : ℕ) : ℝ) (by
    intro π' hπ'
    have h52 := theorem_5_2 G s Δ c hs hc hΔ hG π' hπ'
    rw [← hx] at h52
    have : ⌊x⌋₊ < pdegSeq G π' := by
      rw [Nat.floor_lt hx0]; exact h52
    exact_mod_cast this) π hπ
  calc x < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one x
    _ ≤ _ := key

end PCNonBool
end

theorem solution : type_of% @PCNonBool.chk_corollary_5_4 := @PCNonBool.chk_corollary_5_4
