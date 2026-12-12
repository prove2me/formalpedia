-- Prove2me | solution 1 for C89cBilinearRefinement.thm_C4_universal_red_blue_separation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:29:36.591077+00:00
-- url     : https://prove2.me/submissions/3786d7e3-8a7c-47e9-8680-461a93f536b3

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG
import Theorems.hex_77.hex_4f.Thm_C89cBilinearRefinement_ell2p_eq_of_inU
import Theorems.hex_46.hex_ca.Thm_C89cBilinearRefinement_thm_F_diff_in_U
import Theorems.hex_ce.hex_d7.Thm_C89cBilinearRefinement_thm_U_rank2_OR_degeneration
import Theorems.hex_e6.hex_25.Thm_C89cBilinearRefinement_xorFirsts_eq_false_of_F1
import Theorems.hex_a1.hex_f8.Thm_C89cBilinearRefinement_xorFirsts_xorPairs
import Theorems.hex_d2.hex_9e.Thm_C89cBilinearRefinement_zm1_eq_true_of_F2

open C89cBilinearRefinement

theorem solution
    (py1 py3 pz1 pz3 : List (Bool × Bool))
    (y1_2 y1_1 y3_2 y3_1 z1_2 z1_1 z3_2 z3_1 : Bool)
    (hne : py1 ≠ [])
    (hl13 : py1.length = py3.length)
    (hl1z1 : py1.length = pz1.length)
    (hl1z3 : py1.length = pz3.length)
    (hy1 : inF py1 y1_2 y1_1 = true)
    (hy3 : inF py3 y3_2 y3_1 = true)
    (hz1 : inF pz1 z1_2 z1_1 = true)
    (hz3 : inF pz3 z3_2 z3_1 = true)
    (hcyc_p : xorPairs py1 pz1 = xorPairs py3 pz3)
    (hcyc_2 : xor y1_2 z1_2 = xor y3_2 z3_2)
    (hcyc_1 : xor y1_1 z1_1 = xor y3_1 z3_1) :
    let dx_p := xorPairs py1 pz1
    let dx_2 := xor y1_2 z1_2
    let dx_1 := xor y1_1 z1_1
    let dy_p := xorPairs py1 py3
    let dy_2 := xor y1_2 y3_2
    let dy_1 := xor y1_1 y3_1
    (Q_ell dx_p dx_2 dx_1 = true → Q_ell dy_p dy_2 dy_1 = true →
      B_rank2 dx_p dx_2 dx_1 dy_p dy_2 dy_1 = true) ∧
    (Q_ell dx_p dx_2 dx_1 = false → Q_ell dy_p dy_2 dy_1 = false →
      B_rank2 dx_p dx_2 dx_1 dy_p dy_2 dy_1 = false) := by
  intro dx_p dx_2 dx_1 dy_p dy_2 dy_1
  have hU_dx : inU dx_p dx_2 = true := thm_F_diff_in_U py1 pz1 y1_2 y1_1 z1_2 z1_1 hl1z1 hy1 hz1
  have hU_dy : inU dy_p dy_2 = true := thm_F_diff_in_U py1 py3 y1_2 y1_1 y3_2 y3_1 hl13 hy1 hy3
  have hQ_dx := thm_U_rank2_OR_degeneration dx_p dx_2 dx_1 hU_dx
  have hQ_dy := thm_U_rank2_OR_degeneration dy_p dy_2 dy_1 hU_dy
  -- Extract head pair of dy_p from py1 != [] and py1.length = py3.length
  cases py1 with
  | nil => exact absurd rfl hne
  | cons p1 r1 =>
    cases py3 with
    | nil => simp at hl13
    | cons p3 r3 =>
      have hell2p : ell2p dy_p dy_2 dy_1 = xor dy_2 (ell2 dy_p dy_2 dy_1) :=
        ell2p_eq_of_inU (xor p1.1 p3.1) (xor p1.2 p3.2) (xorPairs r1 r3) dy_2 dy_1 hU_dy
      -- Linear xorFirsts cycle relation:
      have hxf_cyc : xor (xorFirsts (p1 :: r1)) (xorFirsts pz1) =
                     xor (xorFirsts (p3 :: r3)) (xorFirsts pz3) := by
        have := congrArg xorFirsts hcyc_p
        rw [xorFirsts_xorPairs (p1 :: r1) pz1 hl1z1,
            xorFirsts_xorPairs (p3 :: r3) pz3 (hl13.symm.trans hl1z3)] at this
        exact this
      have hxf_dx : xorFirsts dx_p = xor (xorFirsts (p1 :: r1)) (xorFirsts pz1) :=
        xorFirsts_xorPairs (p1 :: r1) pz1 hl1z1
      have hxf_dy : xorFirsts dy_p = xor (xorFirsts (p1 :: r1)) (xorFirsts (p3 :: r3)) :=
        xorFirsts_xorPairs (p1 :: r1) (p3 :: r3) hl13
      constructor
      · -- PART 1: RED C_4 (Q(dx) = true, Q(dy) = true) => B_rank2(dx, dy) = true (sign -1)!
        intro hqdx hqdy
        rw [hQ_dx] at hqdx
        rw [hQ_dy] at hqdy
        unfold B_rank2
        rw [hell2p]
        simp only [ell1, ell2, hxf_dx, hxf_dy] at hqdx hqdy ⊢
        -- Case split on the 4 membership bits y1_2, y3_2, z1_2, z3_2!
        cases hy1_2 : y1_2 <;> cases hy3_2 : y3_2 <;> cases hz1_2 : z1_2 <;> cases hz3_2 : z3_2
        all_goals subst hy1_2 hy3_2 hz1_2 hz3_2
        all_goals try (simp at hcyc_2; done)
        -- Remaining 8 valid bit combinations of (y1_2, y3_2, z1_2, z3_2):
        · -- (false, false, false, false): dx_2 = false, dy_2 = false
          cases h1 : xor (xor y1_1 z1_1) (xor (xorFirsts (p1 :: r1)) (xorFirsts pz1)) <;>
          cases h2 : xor (xor y1_1 y3_1) (xor (xorFirsts (p1 :: r1)) (xorFirsts (p3 :: r3))) <;>
          simp_all [dx_2, dy_2, dx_1, dy_1]
        · -- (false, false, true, true): dy_2 = false, dx_2 = true -> Q(dy) = false contradiction!
          have ha := zm1_eq_true_of_F2 _ _ hy1
          have hb := zm1_eq_true_of_F2 _ _ hy3
          have hc := xorFirsts_eq_false_of_F1 _ _ hz1
          have hd := xorFirsts_eq_false_of_F1 _ _ hz3
          simp_all [dy_2, dy_1]
        · -- (false, true, false, true): dx_2 = false, dy_2 = true -> Q(dx) = false contradiction!
          have ha := zm1_eq_true_of_F2 _ _ hy1
          have hb := zm1_eq_true_of_F2 _ _ hz1
          have hc := xorFirsts_eq_false_of_F1 _ _ hy3
          have hd := xorFirsts_eq_false_of_F1 _ _ hz3
          simp_all [dx_2, dx_1]
        · -- (false, true, true, false): dx_2 = true, dy_2 = true -> ell2(dx) = ell2(dy)!
          have ha := zm1_eq_true_of_F2 _ _ hy1
          have hb := zm1_eq_true_of_F2 _ _ hz3
          have hc := xorFirsts_eq_false_of_F1 _ _ hy3
          have hd := xorFirsts_eq_false_of_F1 _ _ hz1
          simp_all [dx_2, dy_2, dx_1, dy_1]
        · -- (true, false, false, true): dx_2 = true, dy_2 = true -> ell2(dx) = ell2(dy)!
          have ha := xorFirsts_eq_false_of_F1 _ _ hy1
          have hb := xorFirsts_eq_false_of_F1 _ _ hz3
          have hc := zm1_eq_true_of_F2 _ _ hy3
          have hd := zm1_eq_true_of_F2 _ _ hz1
          simp_all [dx_2, dy_2, dx_1, dy_1]
        · -- (true, false, true, false): dx_2 = false, dy_2 = true -> Q(dx) = false contradiction!
          have ha := xorFirsts_eq_false_of_F1 _ _ hy1
          have hb := xorFirsts_eq_false_of_F1 _ _ hz1
          have hc := zm1_eq_true_of_F2 _ _ hy3
          have hd := zm1_eq_true_of_F2 _ _ hz3
          simp_all [dx_2, dx_1]
        · -- (true, true, false, false): dy_2 = false, dx_2 = true -> Q(dy) = false contradiction!
          have ha := xorFirsts_eq_false_of_F1 _ _ hy1
          have hb := xorFirsts_eq_false_of_F1 _ _ hy3
          have hc := zm1_eq_true_of_F2 _ _ hz1
          have hd := zm1_eq_true_of_F2 _ _ hz3
          simp_all [dy_2, dy_1]
        · -- (true, true, true, true): dx_2 = false, dy_2 = false
          cases h1 : xor (xor y1_1 z1_1) (xor (xorFirsts (p1 :: r1)) (xorFirsts pz1)) <;>
          cases h2 : xor (xor y1_1 y3_1) (xor (xorFirsts (p1 :: r1)) (xorFirsts (p3 :: r3))) <;>
          simp_all [dx_2, dy_2, dx_1, dy_1]
      · -- PART 2: BLUE C_4 (Q(dx) = false, Q(dy) = false) => B_rank2(dx, dy) = false (sign +1)!
        intro hqdx hqdy
        rw [hQ_dx] at hqdx
        rw [hQ_dy] at hqdy
        simp only [Bool.or_eq_false_iff, ell1] at hqdx hqdy
        unfold B_rank2
        rw [hell2p]
        have h1 : ell1 dx_p dx_2 dx_1 = false := hqdx.1
        have h2 : ell1 dy_p dy_2 dy_1 = false := hqdy.1
        have h3 : ell2 dx_p dx_2 dx_1 = false := hqdx.2
        have h4 : ell2 dy_p dy_2 dy_1 = false := hqdy.2
        rw [h1, h2, h3, h4]
        rfl
