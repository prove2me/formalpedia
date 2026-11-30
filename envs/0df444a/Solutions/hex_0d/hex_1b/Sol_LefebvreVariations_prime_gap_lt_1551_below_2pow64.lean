-- Prove2me | solution 1 for LefebvreVariations.prime_gap_lt_1551_below_2pow64
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-11-28T19:22:54.76917+00:00
-- url     : https://prove2.me/submissions/349a33de-69ba-4560-86f3-f65b2f8738d7
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_c7.hex_4d.Thm_LefebvreVariations_andrica_maximal_gap_table
import Theorems.hex_36.hex_b6.Thm_LefebvreVariations_prime_gap_lt_1551_between_B_and_2pow64

set_option autoImplicit false

/-- Every prime gap below `2^64` is smaller than `1551`. Below `B + 1` this is
the sentinel row `(B + 1, 1551)` of the maximal-gap table; between `B` and
`2^64` it is the range child supplied by the extension of the exhaustive
maximal-gap computation beyond the table. -/
theorem solution (n : Nat)
    (hn : Nat.nth Nat.Prime n < 2 ^ 64) :
    Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n < 1551 := by
  by_cases hB : Nat.nth Nat.Prime n ≤ 18361375334787046697
  · have hmem :
        (18361375334787046698, 1551) ∈
          ([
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
            (18361375334787046698, 1551)] : List (ℕ × ℕ)) := by
      simp
    have h :=
      LefebvreVariations.andrica_maximal_gap_table
        (18361375334787046698, 1551) hmem n (by omega)
    exact h
  · have hBlt : 18361375334787046697 < Nat.nth Nat.Prime n := by omega
    exact LefebvreVariations.prime_gap_lt_1551_between_B_and_2pow64 n hBlt hn
