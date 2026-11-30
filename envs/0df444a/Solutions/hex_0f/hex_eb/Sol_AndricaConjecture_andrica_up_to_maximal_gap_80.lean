-- Prove2me | solution 1 for AndricaConjecture.andrica_up_to_maximal_gap_80
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-11-28T14:35:42.163676+00:00
-- url     : https://prove2.me/submissions/71206064-3917-4555-8ca5-6553b0da65b7
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_c7.hex_4d.Thm_LefebvreVariations_andrica_maximal_gap_table
import Theorems.hex_da.hex_aa.Thm_AndricaConjecture_andrica_iff_gap_form

set_option autoImplicit false

namespace AndricaFiniteGap

/-- The 80 first-occurrence maximal prime gaps up to the start of the 80th gap,
as `(start, maximal gap)` pairs, followed by a sentinel `(B + 1, 1551)` so that
every prime `p ≤ B` lies strictly below the start of some table entry. -/
def gapTable : List (ℕ × ℕ) :=
  [
    (2, 1),
    (3, 2),
    (7, 4),
    (23, 6),
    (89, 8),
    (113, 14),
    (523, 18),
    (887, 20),
    (1129, 22),
    (1327, 34),
    (9551, 36),
    (15683, 44),
    (19609, 52),
    (31397, 72),
    (155921, 86),
    (360653, 96),
    (370261, 112),
    (492113, 114),
    (1349533, 118),
    (1357201, 132),
    (2010733, 148),
    (4652353, 154),
    (17051707, 180),
    (20831323, 210),
    (47326693, 220),
    (122164747, 222),
    (189695659, 234),
    (191912783, 248),
    (387096133, 250),
    (436273009, 282),
    (1294268491, 288),
    (1453168141, 292),
    (2300942549, 320),
    (3842610773, 336),
    (4302407359, 354),
    (10726904659, 382),
    (20678048297, 384),
    (22367084959, 394),
    (25056082087, 456),
    (42652618343, 464),
    (127976334671, 468),
    (182226896239, 474),
    (241160624143, 486),
    (297501075799, 490),
    (303371455241, 500),
    (304599508537, 514),
    (416608695821, 516),
    (461690510011, 532),
    (614487453523, 534),
    (738832927927, 540),
    (1346294310749, 582),
    (1408695493609, 588),
    (1968188556461, 602),
    (2614941710599, 652),
    (7177162611713, 674),
    (13829048559701, 716),
    (19581334192423, 766),
    (42842283925351, 778),
    (90874329411493, 804),
    (171231342420521, 806),
    (218209405436543, 906),
    (1189459969825483, 916),
    (1686994940955803, 924),
    (1693182318746371, 1132),
    (43841547845541059, 1184),
    (55350776431903243, 1198),
    (80873624627234849, 1220),
    (203986478517455989, 1224),
    (218034721194214273, 1248),
    (305405826521087869, 1272),
    (352521223451364323, 1328),
    (401429925999153707, 1356),
    (418032645936712127, 1370),
    (804212830686677669, 1442),
    (1425172824437699411, 1476),
    (5733241593241196731, 1488),
    (6787988999657777797, 1510),
    (15570628755536096243, 1526),
    (17678654157568189057, 1530),
    (18361375334787046697, 1550),
    (18361375334787046698, 1551)]

/-- `tableOK B l` checks that every consecutive pair `(a, g)`, `(a', g')` of
`l` satisfies `(g' - 1) ^ 2 < 4 * a`, and that the last start exceeds `B`.
The first condition is the integer form of `g' < 2 √a + 1`. -/
def tableOK (B : ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | [(a, _)] => decide (B < a)
  | (a, _) :: (a', g') :: rest =>
      decide ((g' - 1) ^ 2 < 4 * a) && tableOK B ((a', g') :: rest)

/-- If `tableOK B l` holds, then every `p` in `[a, B]` lies in some interval
`[x, y)` determined by a table entry `(y, gy)` in the tail of `l`, with
`x ≤ p`, `p < y`, and `(gy - 1) ^ 2 < 4 * x`. -/
theorem tableOK_cover (B : ℕ) :
    ∀ (l : List (ℕ × ℕ)) (a g : ℕ),
      tableOK B ((a, g) :: l) = true →
      ∀ p : ℕ, a ≤ p → p ≤ B →
        ∃ x y gy : ℕ, x ≤ p ∧ p < y ∧ (y, gy) ∈ l ∧ (gy - 1) ^ 2 < 4 * x := by
  intro l
  induction l with
  | nil =>
      intro a g h p hap hpB
      simp only [tableOK, decide_eq_true_eq] at h
      omega
  | cons hd rest ih =>
      obtain ⟨a', g'⟩ := hd
      intro a g h p hap hpB
      simp only [tableOK, Bool.and_eq_true, decide_eq_true_eq] at h
      by_cases hpa' : p < a'
      · exact ⟨a, a', g', hap, hpa', List.mem_cons_self, h.1⟩
      · obtain ⟨x, y, gy, h1, h2, h3, h4⟩ := ih a' g' h.2 p (by omega) hpB
        exact ⟨x, y, gy, h1, h2, List.mem_cons_of_mem (a', g') h3, h4⟩

/-- Integer-to-real form of the Andrica gap bound: if `(g - 1) ^ 2 < 4 * p`,
then `g < 2 √p + 1`. -/
theorem nat_lt_two_sqrt_add_one {g p : ℕ} (hp : 0 < p)
    (h : (g - 1) ^ 2 < 4 * p) :
    (g : ℝ) < 2 * Real.sqrt (p : ℝ) + 1 := by
  rcases g with _ | g
  · have hpos : (0 : ℝ) < 2 * Real.sqrt (p : ℝ) + 1 := by positivity
    simpa using hpos
  · have h' : (g : ℝ) ^ 2 < 4 * (p : ℝ) := by
      have hnat : g ^ 2 < 4 * p := by simpa using h
      exact_mod_cast hnat
    have hpR : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    have hs := Real.sq_sqrt hpR
    have hs0 := Real.sqrt_nonneg (p : ℝ)
    have hg : (g : ℝ) < 2 * Real.sqrt (p : ℝ) := by nlinarith
    push_cast
    linarith

end AndricaFiniteGap

theorem solution (n : Nat)
    (hn : Nat.nth Nat.Prime n ≤ 18361375334787046697) :
    Real.sqrt (Nat.nth Nat.Prime (n + 1) : Real) -
      Real.sqrt (Nat.nth Nat.Prime n : Real) < 1 := by
  have hOK : AndricaFiniteGap.tableOK 18361375334787046697
      AndricaFiniteGap.gapTable = true := by
    decide
  have h2 : 2 ≤ Nat.nth Nat.Prime n := (Nat.prime_nth_prime n).two_le
  obtain ⟨x, y, gy, hx, hy, hmem, hxy⟩ :=
    AndricaFiniteGap.tableOK_cover 18361375334787046697
      AndricaFiniteGap.gapTable.tail 2 1
      (by simpa [AndricaFiniteGap.gapTable] using hOK)
      (Nat.nth Nat.Prime n) h2 hn
  have hmem' : (y, gy) ∈ AndricaFiniteGap.gapTable :=
    List.mem_cons_of_mem (2, 1) hmem
  have hgap : Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n < gy :=
    LefebvreVariations.andrica_maximal_gap_table (y, gy)
      (by simpa [AndricaFiniteGap.gapTable] using hmem') n hy
  have hp_pos : 0 < Nat.nth Nat.Prime n := (Nat.prime_nth_prime n).pos
  have hxy' : (gy - 1) ^ 2 < 4 * Nat.nth Nat.Prime n :=
    lt_of_lt_of_le hxy (Nat.mul_le_mul_left 4 hx)
  have hgy : (gy : ℝ) < 2 * Real.sqrt (Nat.nth Nat.Prime n : ℝ) + 1 :=
    AndricaFiniteGap.nat_lt_two_sqrt_add_one hp_pos hxy'
  have hgapR : (Nat.nth Nat.Prime (n + 1) : ℝ) -
      (Nat.nth Nat.Prime n : ℝ) <
      2 * Real.sqrt (Nat.nth Nat.Prime n : ℝ) + 1 := by
    have hle : Nat.nth Nat.Prime n ≤ Nat.nth Nat.Prime (n + 1) :=
      le_of_lt (Nat.nth_strictMono Nat.infinite_setOfPred_prime
        (Nat.lt_succ_self n))
    have hcast : ((Nat.nth Nat.Prime (n + 1) -
        Nat.nth Nat.Prime n : ℕ) : ℝ) < (gy : ℝ) := by
      exact_mod_cast hgap
    have hcast_sub : ((Nat.nth Nat.Prime (n + 1) -
        Nat.nth Nat.Prime n : ℕ) : ℝ) =
        (Nat.nth Nat.Prime (n + 1) : ℝ) - (Nat.nth Nat.Prime n : ℝ) :=
      Nat.cast_sub hle
    rw [← hcast_sub]
    exact lt_trans hcast hgy
  exact (AndricaConjecture.andrica_iff_gap_form n).mpr hgapR
