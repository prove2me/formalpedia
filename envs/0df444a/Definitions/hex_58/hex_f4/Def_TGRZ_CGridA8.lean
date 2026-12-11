-- Prove2me | Definitions.hex_58.hex_f4.Def_TGRZ_CGridA8
-- name    : TGRZ_CGridA8
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T10:56:52.71837+00:00
-- url     : https://prove2.me/theorems/58f4aa94-f91f-59b7-9815-c50cbaed9960
-- title:
--   SmallCGrid part 6: invariant chain, grid table and coverage
-- statement:
--   The invariant holds along the walk up to u = 3000, the grid table GT satisfies b G(a) <= 2.8 at each of the 17 intervals, and the intervals cover [2.8, 80).

import Mathlib
import Definitions.hex_12.hex_44.Def_TGRZ_CGridA0
import Definitions.hex_33.hex_d6.Def_TGRZ_CGridA2
import Definitions.hex_dc.hex_85.Def_TGRZ_CGridA5
import Definitions.hex_92.hex_e2.Def_TGRZ_CGridA6
import Definitions.hex_69.hex_c0.Def_TGRZ_CGridA7
open scoped BigOperators
open Finset Real
open scoped ArithmeticFunction.Moebius

namespace TernaryGoldbach.Prelim
namespace CGrid
open TernaryGoldbach.Prelim.LogWalk
theorem inv_1 : Inv 1 ⟨0, [353571428571429, 345188284518829, 332996972754794, 316901408450705, 298192771084338, 279187817258884, 261904761904762, 247561890472619, 230769230769231, 211042421658495, 185810810810811, 158349328214972, 126533742331289, 91956158276055, 58974206231013, 34366646995522, 19408339704758]⟩ := Inv_one _ (by decide +kernel)

theorem inv_500 : Inv 500 ⟨6214608098422228116792615491426, [973622971677253, 938705367020778, 893264693702695, 840512245106538, 786647415914275, 737832772298544, 697289651212628, 649927197276612, 593990325585903, 522571483178692, 444886933101853, 354867167204647, 257116272781197, 163950898539572, 95853027995732, 54028200291055, 30020180664762]⟩ := walkC_spec 499 1 _ _ (by norm_num) (by norm_num) inv_1 wk_1

theorem inv_1000 : Inv 1000 ⟨6907755278982173426209847618105, [974628859967481, 939711255311006, 894270581992923, 841518133396766, 787653304204503, 738838660588772, 698295539502856, 650933085566840, 594996213876131, 523577371468920, 445892821392081, 355873055494875, 258122161071425, 164956786829800, 96014519953281, 54066129414733, 30035920510146]⟩ := walkC_spec 500 500 _ _ (by norm_num) (by norm_num) inv_500 wk_2

theorem inv_1500 : Inv 1500 ⟨7313220387090337808187860739024, [974969487004004, 940051882347529, 894611209029446, 841858760433289, 787993931241026, 739179287625295, 698636166539379, 651273712603363, 595336840912654, 523917998505443, 446233448428604, 356213682531398, 258462788107948, 165297413866323, 96093232712739, 54079980155250, 30041416837750]⟩ := walkC_spec 500 1000 _ _ (by norm_num) (by norm_num) inv_1000 wk_3

theorem inv_2000 : Inv 2000 ⟨7600902459542118735627079750529, [975136232720576, 940218628064101, 894777954746018, 842025506149861, 788160676957598, 739346033341867, 698802912255951, 651440458319935, 595503586629226, 524084744222015, 446400194145176, 356380428247970, 258629533824520, 165464159582895, 96146133399760, 54087103064813, 30044159863605]⟩ := walkC_spec 500 1500 _ _ (by norm_num) (by norm_num) inv_1500 wk_4

theorem inv_2500 : Inv 2500 ⟨7824046010856328491393374846315, [975238743824682, 940321139168207, 894880465850124, 842128017253967, 788263188061704, 739448544445973, 698905423360057, 651542969424041, 595606097733332, 524187255326121, 446502705249282, 356482939352076, 258732044928626, 165566670687001, 96191021015240, 54091651410008, 30045870762462]⟩ := walkC_spec 500 2000 _ _ (by norm_num) (by norm_num) inv_2000 wk_5

theorem inv_3000 : Inv 3000 ⟨8006367567650283117605092876962, [975305543789721, 940387939133246, 894947265815163, 842194817219006, 788329988026743, 739515344411012, 698972223325096, 651609769389080, 595672897698371, 524254055291160, 446569505214321, 356549739317115, 258798844893665, 165633470652040, 96232828213588, 54094708374189, 30046998573778]⟩ := walkC_spec 500 2500 _ _ (by norm_num) (by norm_num) inv_2500 wk_6

/-! ### The grid -/

/-- `(A, B, acc)`: the interval `[A/1000, B/1000]` and the accumulated bound at `A`. -/

def GT : List (ℕ × ℕ × ℕ) := [(2800, 2868, 975305543789721), (2868, 2973, 940387939133246), (2973, 3124, 894947265815163), (3124, 3320, 842194817219006), (3320, 3546, 788329988026743), (3546, 3780, 739515344411012), (3780, 3999, 698972223325096), (3999, 4290, 651609769389080), (4290, 4691, 595672897698371), (4691, 5328, 524254055291160), (5328, 6252, 446569505214321), (6252, 7824, 356549739317115), (7824, 10766, 258798844893665), (10766, 16787, 165633470652040), (16787, 28807, 96232828213588), (28807, 51009, 54094708374189), (51009, 80000, 30046998573778)]

theorem GT_ok : GT.all (fun t => t.2.1 * (18003 * t.2.2 + 10 * 10 ^ 15) ≤ 2800 * 18003 * 10 ^ 15) =
    true := by decide +kernel

theorem forall₂_map_map {R : ℕ → ℕ → Prop} {f g : ℕ × ℕ × ℕ → ℕ} :
    ∀ {l : List (ℕ × ℕ × ℕ)}, List.Forall₂ R (l.map f) (l.map g) → ∀ t ∈ l, R (f t) (g t)
  | [], _, t, ht => by simp at ht
  | a :: l, h, t, ht => by
    simp only [List.map_cons] at h
    obtain ⟨h1, h2⟩ := List.forall₂_cons.1 h
    rcases List.mem_cons.1 ht with rfl | ht'
    · exact h1
    · exact forall₂_map_map h2 t ht'

theorem acc_bound {t : ℕ × ℕ × ℕ} (ht : t ∈ GT) :
    10 ^ 15 * Gsum ((t.1 : ℝ) / 1000) 3000 ≤ (t.2.2 : ℝ) := by
  have h : List.Forall₂ (fun (A x : ℕ) => 10 ^ 15 * Gsum ((A : ℝ) / 1000) 3000 ≤ (x : ℝ)) GA
      [975305543789721, 940387939133246, 894947265815163, 842194817219006, 788329988026743, 739515344411012, 698972223325096, 651609769389080, 595672897698371, 524254055291160, 446569505214321, 356549739317115, 258798844893665, 165633470652040, 96232828213588, 54094708374189, 30046998573778] := inv_3000.2
  have e1 : GA = GT.map (fun t => t.1) := by decide +kernel
  have e2 : ([975305543789721, 940387939133246, 894947265815163, 842194817219006, 788329988026743, 739515344411012, 698972223325096, 651609769389080, 595672897698371, 524254055291160, 446569505214321, 356549739317115, 258798844893665, 165633470652040, 96232828213588, 54094708374189, 30046998573778] : List ℕ) = GT.map (fun t => t.2.2) := by decide +kernel
  rw [e1, e2] at h
  exact forall₂_map_map h t ht

/-- **`b G(a) ≤ 2.8`** on every grid interval. -/

theorem grid_ok {t : ℕ × ℕ × ℕ} (ht : t ∈ GT) :
    ((t.2.1 : ℝ) / 1000) * Gs ((t.1 : ℝ) / 1000) ≤ 2.8 := by
  have h1 := acc_bound ht
  have h2 : t.2.1 * (18003 * t.2.2 + 10 * 10 ^ 15) ≤ 2800 * 18003 * 10 ^ 15 := by
    have := List.all_eq_true.1 GT_ok t ht
    simpa using this
  have h2' : (t.2.1 : ℝ) * (18003 * t.2.2 + 10 * 10 ^ 15) ≤ 2800 * 18003 * 10 ^ 15 := by
    exact_mod_cast h2
  have hb : (0 : ℝ) ≤ t.2.1 := Nat.cast_nonneg _
  have hG : Gs ((t.1 : ℝ) / 1000) = Gsum ((t.1 : ℝ) / 1000) 3000 + 5 / 3 / (3000 + 1 / 2) := rfl
  rw [hG]
  have : Gsum ((t.1 : ℝ) / 1000) 3000 ≤ (t.2.2 : ℝ) / 10 ^ 15 := by
    rw [le_div_iff₀ (by norm_num)]; linarith
  calc (t.2.1 : ℝ) / 1000 * (Gsum ((t.1 : ℝ) / 1000) 3000 + 5 / 3 / (3000 + 1 / 2))
      ≤ (t.2.1 : ℝ) / 1000 * ((t.2.2 : ℝ) / 10 ^ 15 + 5 / 3 / (3000 + 1 / 2)) := by gcongr
    _ = (t.2.1 : ℝ) * (18003 * t.2.2 + 10 * 10 ^ 15) / (1000 * 18003 * 10 ^ 15) := by
        field_simp; ring
    _ ≤ 2800 * 18003 * 10 ^ 15 / (1000 * 18003 * 10 ^ 15) := by gcongr
    _ = 2.8 := by norm_num

/-- The grid intervals cover `[2.8, 80)`. -/

theorem C_cover {y : ℝ} (h1 : 2.8 ≤ y) (h2 : y < 80) :
    ∃ t ∈ GT, (t.1 : ℝ) / 1000 ≤ y ∧ y ≤ (t.2.1 : ℝ) / 1000 := by
  rcases lt_or_ge y (2868 / 1000) with h0 | h0
  · exact ⟨(2800, 2868, 975305543789721), by simp [GT], by norm_num at *; linarith, by norm_num at *; linarith⟩
  ·
    rcases lt_or_ge y (2973 / 1000) with h1 | h1
    · exact ⟨(2868, 2973, 940387939133246), by simp [GT], by norm_num at *; linarith, by norm_num at *; linarith⟩
    ·
      rcases lt_or_ge y (3124 / 1000) with h2 | h2
      · exact ⟨(2973, 3124, 894947265815163), by simp [GT], by norm_num at *; linarith, by norm_num at *; linarith⟩
      ·
        rcases lt_or_ge y (3320 / 1000) with h3 | h3
        · exact ⟨(3124, 3320, 842194817219006), by simp [GT], by norm_num at *; linarith, by norm_num at *; linarith⟩
        ·
          rcases lt_or_ge y (3546 / 1000) with h4 | h4
          · exact ⟨(3320, 3546, 788329988026743), by simp [GT], by norm_num at *; linarith, by norm_num at *; linarith⟩
          ·
            rcases lt_or_ge y (3780 / 1000) with h5 | h5
            · exact ⟨(3546, 3780, 739515344411012), by simp [GT], by norm_num at *; linarith, by norm_num at *; linarith⟩
            ·
              rcases lt_or_ge y (3999 / 1000) with h6 | h6
              · exact ⟨(3780, 3999, 698972223325096), by simp [GT], by norm_num at *; linarith, by norm_num at *; linarith⟩
              ·
                rcases lt_or_ge y (4290 / 1000) with h7 | h7
                · exact ⟨(3999, 4290, 651609769389080), by simp [GT], by norm_num at *; linarith, by norm_num at *; linarith⟩
                ·
                  rcases lt_or_ge y (4691 / 1000) with h8 | h8
                  · exact ⟨(4290, 4691, 595672897698371), by simp [GT], by norm_num at *; linarith, by norm_num at *; linarith⟩
                  ·
                    rcases lt_or_ge y (5328 / 1000) with h9 | h9
                    · exact ⟨(4691, 5328, 524254055291160), by simp [GT], by norm_num at *; linarith, by norm_num at *; linarith⟩
                    ·
                      rcases lt_or_ge y (6252 / 1000) with h10 | h10
                      · exact ⟨(5328, 6252, 446569505214321), by simp [GT], by norm_num at *; linarith, by norm_num at *; linarith⟩
                      ·
                        rcases lt_or_ge y (7824 / 1000) with h11 | h11
                        · exact ⟨(6252, 7824, 356549739317115), by simp [GT], by norm_num at *; linarith, by norm_num at *; linarith⟩
                        ·
                          rcases lt_or_ge y (10766 / 1000) with h12 | h12
                          · exact ⟨(7824, 10766, 258798844893665), by simp [GT], by norm_num at *; linarith, by norm_num at *; linarith⟩
                          ·
                            rcases lt_or_ge y (16787 / 1000) with h13 | h13
                            · exact ⟨(10766, 16787, 165633470652040), by simp [GT], by norm_num at *; linarith, by norm_num at *; linarith⟩
                            ·
                              rcases lt_or_ge y (28807 / 1000) with h14 | h14
                              · exact ⟨(16787, 28807, 96232828213588), by simp [GT], by norm_num at *; linarith, by norm_num at *; linarith⟩
                              ·
                                rcases lt_or_ge y (51009 / 1000) with h15 | h15
                                · exact ⟨(28807, 51009, 54094708374189), by simp [GT], by norm_num at *; linarith, by norm_num at *; linarith⟩
                                ·
                                  exact ⟨(51009, 80000, 30046998573778), by simp [GT], by norm_num at *; linarith, by norm_num at *; linarith⟩



end CGrid
end TernaryGoldbach.Prelim


