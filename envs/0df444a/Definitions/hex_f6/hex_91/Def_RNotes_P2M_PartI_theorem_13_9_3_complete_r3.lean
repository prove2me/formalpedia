-- Prove2me | Definitions.hex_f6.hex_91.Def_RNotes_P2M_PartI_theorem_13_9_3_complete_r3
-- name    : RNotes_P2M_PartI_theorem_13_9_3_complete_r3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T03:01:26.380363+00:00
-- url     : https://prove2.me/theorems/f691ffbc-754c-52a9-8ca9-426361870f68
-- title:
--   Lost Notebook formalization support module P2M.PartI.theorem_13_9_3_complete
-- statement:
--   Support module `RNotes.P2M.PartI.theorem_13_9_3_complete` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 10 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.theorem_13_9_3_complete of the rnote repository at 4d5ddaa8.

import Definitions.hex_cf.hex_9d.Def_RamanujanLostNotebook_PartI_ch13_ch13PHi
import Definitions.hex_bb.hex_c9.Def_RamanujanLostNotebook_PartI_ch13_ch13PLo
import Definitions.hex_65.hex_dc.Def_RamanujanLostNotebook_PartI_ch13_ch13Partial
import Definitions.hex_9a.hex_54.Def_RamanujanLostNotebook_PartI_ch13_ch13PartialRoot
import Definitions.hex_b8.hex_db.Def_RamanujanLostNotebook_PartI_ch13_ch13RootIn
import Definitions.hex_06.hex_cc.Def_RNotes_P2M_PartI_entry_13_11_1_product_r3
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_13_9_3_complete`

Title: All partial-theta zeros are real and indexed.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Theorem 13.9.3, p. 304.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

noncomputable def c1393Cut (q : ℝ) (e : ℕ) : ℝ :=
  -(q ^ e)⁻¹

theorem c1393Cut_neg (q : ℝ) (hq : 0 < q) (e : ℕ) :
    c1393Cut q e < 0 := by
  unfold c1393Cut
  exact neg_neg_of_pos (inv_pos.mpr (pow_pos hq e))

theorem c1393Cut_anti (q : ℝ) (hq0 : 0 < q) (hq : q < 1) :
    StrictAnti (c1393Cut q) := by
  intro i j hij
  have h := (pow_right_strictAnti₀ hq0 hq) hij
  exact neg_lt_neg ((inv_lt_inv₀ (pow_pos hq0 i) (pow_pos hq0 j)).2 h)

theorem c1393Root_spec (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4)
    (i : ℕ) (hi : 0 < i) :
    ch13PLo q i < ch13PartialRoot q i ∧
      ch13PartialRoot q i < ch13PHi q i ∧
      ch13Partial (q : ℂ) (ch13PartialRoot q i : ℂ) = 0 := by
  have hn : ch13PartialRoot q i ≠ 0 :=
    ((entry_13_11_1_product q hq0 hq1 0).1 i hi).1
  let H : Prop := ∃ x : ℝ, ch13PLo q i < x ∧ x < ch13PHi q i ∧
    ch13Partial (q : ℂ) (x : ℂ) = 0
  have hH : H := by
    by_contra hh
    have hz : ch13PartialRoot q i = 0 := by
      unfold ch13PartialRoot ch13RootIn
      rw [dif_neg hh]
    exact hn hz
  unfold ch13PartialRoot ch13RootIn
  rw [dif_pos hH]
  exact Classical.choose_spec hH

theorem c1393Root_broad (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4)
    (j : ℕ) :
    ch13PartialRoot q (j + 1) ∈
      Set.Icc (c1393Cut q (2 * (j + 1))) (c1393Cut q (2 * j)) := by
  have hq : q < 1 := by linarith
  have hs := c1393Root_spec q hq0 hq1 (j + 1) (by omega)
  have h1 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
  have h2 : 2 * (j + 1) - 2 = 2 * j := by omega
  by_cases hp : (j + 1) % 2 = 1
  · have hL : c1393Cut q (2 * (j + 1)) < ch13PartialRoot q (j + 1) := by
      simpa only [ch13PLo, if_pos hp, c1393Cut] using hs.1
    have hU : ch13PartialRoot q (j + 1) < c1393Cut q (2 * j + 1) := by
      simpa only [ch13PHi, if_pos hp, h1, c1393Cut] using hs.2.1
    exact ⟨hL.le, (hU.trans (c1393Cut_anti q hq0 hq (by omega))).le⟩
  · have hL : c1393Cut q (2 * j + 1) < ch13PartialRoot q (j + 1) := by
      simpa only [ch13PLo, if_neg hp, h1, c1393Cut] using hs.1
    have hU : ch13PartialRoot q (j + 1) < c1393Cut q (2 * j) := by
      simpa only [ch13PHi, if_neg hp, h2, c1393Cut] using hs.2.1
    exact ⟨((c1393Cut_anti q hq0 hq (by omega)).trans hL).le, hU.le⟩

theorem c1393Factor_bound (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4)
    (a : ℂ) (j : ℕ) :
    ‖-(a / (ch13PartialRoot q (j + 1) : ℂ))‖ ≤ ‖a‖ * q ^ j := by
  have hq : q < 1 := by linarith
  let x := ch13PartialRoot q (j + 1)
  have hx := c1393Root_broad q hq0 hq1 j
  have hn : x < 0 :=
    hx.2.trans_lt (c1393Cut_neg q hq0 (2 * j))
  have hle : (q ^ (2 * j))⁻¹ ≤ -x := by
    have hh := hx.2
    unfold c1393Cut at hh
    dsimp only [x] at hn ⊢
    linarith
  have hi : (-x)⁻¹ ≤ q ^ (2 * j) := by
    simpa only [inv_inv] using
      inv_anti₀ (inv_pos.mpr (pow_pos hq0 (2 * j))) hle
  change ‖-(a / (x : ℂ))‖ ≤ ‖a‖ * q ^ j
  rw [norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_neg hn, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left
    (hi.trans (pow_le_pow_of_le_one hq0.le hq.le (by omega))) (norm_nonneg a)

theorem c1393Factor_summable (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4)
    (a : ℂ) :
    Summable (fun j : ℕ => ‖-(a / (ch13PartialRoot q (j + 1) : ℂ))‖) := by
  have hq : q < 1 := by linarith
  apply ((summable_geometric_of_lt_one hq0.le hq).mul_left ‖a‖).of_norm_bounded
  intro j
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact c1393Factor_bound q hq0 hq1 a j

private theorem c1393Factor_eq (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4)
    (a : ℂ) (j : ℕ) :
    1 + a * (q : ℂ) ^ (2 * j + 1) * (1 + ch13Correction q (j + 1)) =
      1 - a / (ch13PartialRoot q (j + 1) : ℂ) := by
  have hn : ch13PartialRoot q (j + 1) ≠ 0 :=
    ((entry_13_11_1_product q hq0 hq1 0).1 (j + 1) (by omega)).1
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  unfold ch13Correction
  rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
  push_cast
  have hnC : (ch13PartialRoot q (j + 1) : ℂ) ≠ 0 := by
    exact_mod_cast hn
  field_simp [pow_ne_zero (2 * j + 1) hqC, hnC]
  ring

theorem c1393Product (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4)
    (a : ℂ) :
    ch13Partial (q : ℂ) a =
      ∏' j : ℕ, (1 - a / (ch13PartialRoot q (j + 1) : ℂ)) := by
  have hs := (entry_13_11_1_product q hq0 hq1 a).2.2
  have he :
      ch13Partial (q : ℂ) a =
        ∏' j : ℕ,
          (1 + a * (q : ℂ) ^ (2 * j + 1) *
            (1 + ch13Correction q (j + 1))) := by
    unfold ch13Partial
    exact hs.tsum_eq
  rw [he]
  apply tprod_congr
  intro j
  exact c1393Factor_eq q hq0 hq1 a j

theorem theorem_13_9_3_complete (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) (z : ℂ) :
    ch13Partial (q : ℂ) z = 0 ↔ ∃ i : ℕ, 0 < i ∧ z = (ch13PartialRoot q i : ℂ) := by
  constructor
  · intro hz
    have hp := c1393Product q hq0 hq1 z
    have htp :
        (∏' j : ℕ, (1 - z / (ch13PartialRoot q (j + 1) : ℂ))) = 0 := by
      rw [← hp, hz]
    by_contra hno
    push Not at hno
    have hf (j : ℕ) :
        1 - z / (ch13PartialRoot q (j + 1) : ℂ) ≠ 0 := by
      intro hh
      have hn : ch13PartialRoot q (j + 1) ≠ 0 :=
        ((entry_13_11_1_product q hq0 hq1 0).1 (j + 1) (by omega)).1
      have hnC : (ch13PartialRoot q (j + 1) : ℂ) ≠ 0 := by
        exact_mod_cast hn
      have hd : z / (ch13PartialRoot q (j + 1) : ℂ) = 1 :=
        (sub_eq_zero.mp hh).symm
      have he : z = (ch13PartialRoot q (j + 1) : ℂ) := by
        have hd' := (div_eq_iff hnC).mp hd
        simpa using hd'
      exact hno (j + 1) (by omega) he
    have hne :
        (∏' j : ℕ, (1 - z / (ch13PartialRoot q (j + 1) : ℂ))) ≠ 0 := by
      simpa only [sub_eq_add_neg] using
        (tprod_one_add_ne_zero_of_summable
          (f := fun j : ℕ => -(z / (ch13PartialRoot q (j + 1) : ℂ)))
          (fun j => by simpa only [sub_eq_add_neg] using hf j)
          (c1393Factor_summable q hq0 hq1 z))
    exact hne htp
  · rintro ⟨i, hi, rfl⟩
    exact (c1393Root_spec q hq0 hq1 i hi).2.2

end RamanujanLostNotebook.PartI


