-- Prove2me | solution 1 for IsingPottsLadderV4.ladder_rung_symmetry_and_strict_monotonicity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:48:42.372154+00:00
-- url     : https://prove2.me/submissions/3a72eae8-a02c-4464-a1de-ba8f69531fd4

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem solution
    (xn xd yn1 yd1 yn2 yd2 un ud : Int)
    (hxd : 0 < xd) (hx : xd < xn)
    (hyd1 : 0 < yd1) (hy1 : yd1 ≤ yn1)
    (hyd2 : 0 < yd2) (hy2 : yd2 ≤ yn2)
    (hy_inc : yn1 * yd2 < yn2 * yd1)
    (hud : 0 < ud)
    (hu_gt : ud * (xn * xn + xd * xd) < un * (xn * xn - xd * xd)) :
    (∀ lam, pEvenHom xn xd yd1 yn1 lam = pEvenHom xn xd yn1 yd1 lam) ∧
    0 < yd1 * yd2 ∧
    (yn2 + yd2) * (xn * xn + xd * xd) ≤ 2 * yn2 * (xn * xn + xd * xd) ∧
    0 < yd1 * qRatioHom xn xd yn2 yd2 un ud - yd2 * qRatioHom xn xd yn1 yd1 un ud := by
  have hxn2 : 0 < xn * xn := Int.mul_pos (by omega) (by omega)
  have hxd2 : 0 < xd * xd := Int.mul_pos hxd hxd
  have hdiff_x : 0 < xn * xn - xd * xd := by
    have hm := Int.mul_pos (by omega : 0 < xn - xd) (by omega : 0 < xn + xd)
    have hid : xn * xn - xd * xd = (xn - xd) * (xn + xd) := by grind
    omega
  have _ := hy1 -- explicitly retained for physical `y1 >= 1` domain
  refine ⟨fun lam => by dsimp only [pEvenHom]; grind, Int.mul_pos hyd1 hyd2, ?_, ?_⟩
  · exact Int.mul_le_mul_of_nonneg_right (by omega : yn2 + yd2 ≤ 2 * yn2) (by omega)
  · have hun_pos : 0 < un := by
      have hpos_rhs : 0 < ud * (xn * xn + xd * xd) := Int.mul_pos hud (by omega)
      have hprod_pos : 0 < un * (xn * xn - xd * xd) := by omega
      by_cases h : 0 < un
      · exact h
      · have hle : un * (xn * xn - xd * xd) ≤ 0 := by
          have hnn : 0 ≤ (-un) * (xn * xn - xd * xd) := Int.mul_nonneg (by omega) (by omega)
          have heq : (-un) * (xn * xn - xd * xd) = -(un * (xn * xn - xd * xd)) := by grind
          omega
        omega
    have hfac1 : 0 < un * (xn * xn - xd * xd) - ud * (xn * xn + xd * xd) := by omega
    have hfac2 : 0 < un * (xn * xn - xd * xd) := Int.mul_pos hun_pos hdiff_x
    have hfac3 : 0 < yn2 * yd1 - yn1 * yd2 := by omega
    have hprod : 0 < (yn2 * yd1 - yn1 * yd2) * (un * (xn * xn - xd * xd)) *
        (un * (xn * xn - xd * xd) - ud * (xn * xn + xd * xd)) :=
      Int.mul_pos (Int.mul_pos hfac3 hfac2) hfac1
    have hid : yd1 * qRatioHom xn xd yn2 yd2 un ud - yd2 * qRatioHom xn xd yn1 yd1 un ud =
        (yn2 * yd1 - yn1 * yd2) * (un * (xn * xn - xd * xd)) *
        (un * (xn * xn - xd * xd) - ud * (xn * xn + xd * xd)) := by
      dsimp only [qRatioHom]; grind
    omega
