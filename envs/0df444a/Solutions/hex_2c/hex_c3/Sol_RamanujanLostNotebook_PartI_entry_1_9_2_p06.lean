-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_1_9_2_p06
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-11T15:42:07.79157+00:00
-- url     : https://prove2.me/submissions/6f1d23b2-a8ef-473e-bbcd-6e67a5d6fa77

import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_e0.hex_07.Def_RamanujanLostNotebook_PartI_ch01_ch1SquareRoot
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi
import Theorems.hex_61.hex_0e.Thm_RamanujanLostNotebook_PartI_entry_1_8_2_p01
import Definitions.hex_f9.hex_9d.Def_RNotes_PartI_Chapter02_Entry_2_5_1
import Definitions.hex_a0.hex_91.Def_RNotes_PartI_Chapter02_T1RRAlgebra
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge
import Definitions.hex_64.hex_42.Def_RNotes_PartII_Chapter01_Entry_1_4_9
import Definitions.hex_3f.hex_5a.Def_RNotes_PartI_Chapter11_Entry_11_3_2_Proof
import Definitions.hex_55.hex_92.Def_RNotes_PartII_Chapter01_Entry_1_6_6
import Definitions.hex_b3.hex_c2.Def_RNotes_P2M_PartI_entry_1_8_1_p02_aux
import Definitions.hex_ee.hex_df.Def_RNotes_Foundation_RamanujanTheta
import Definitions.hex_2d.hex_55.Def_RNotes_PartI_Chapter01_Probe_class_sum
import Definitions.hex_4b.hex_42.Def_RNotes_PartII_Chapter04_Entry_4_2_6
import Definitions.hex_7b.hex_c6.Def_RNotes_PartI_Chapter02_RRClassInvariantCore
import Definitions.hex_4b.hex_d0.Def_RNotes_P2M_PartI_entry_1_7_1_aux
import Theorems.hex_f1.hex_c0.Thm_RamanujanLostNotebook_PartI_entry_1_8_2_p02
import Definitions.hex_f9.hex_9d.Def_RNotes_PartI_Chapter02_Entry_2_5_1
import Definitions.hex_a0.hex_91.Def_RNotes_PartI_Chapter02_T1RRAlgebra
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge
import Definitions.hex_64.hex_42.Def_RNotes_PartII_Chapter01_Entry_1_4_9
import Definitions.hex_3f.hex_5a.Def_RNotes_PartI_Chapter11_Entry_11_3_2_Proof
import Definitions.hex_55.hex_92.Def_RNotes_PartII_Chapter01_Entry_1_6_6
import Definitions.hex_b3.hex_c2.Def_RNotes_P2M_PartI_entry_1_8_1_p02_aux
import Definitions.hex_ee.hex_df.Def_RNotes_Foundation_RamanujanTheta
import Definitions.hex_2d.hex_55.Def_RNotes_PartI_Chapter01_Probe_class_sum
import Definitions.hex_4b.hex_42.Def_RNotes_PartII_Chapter04_Entry_4_2_6
import Definitions.hex_7b.hex_c6.Def_RNotes_PartI_Chapter02_RRClassInvariantCore
import Definitions.hex_4b.hex_d0.Def_RNotes_P2M_PartI_entry_1_7_1_aux
import Theorems.hex_cb.hex_10.Thm_RamanujanLostNotebook_PartI_entry_1_8_1_p02
import Definitions.hex_f9.hex_9d.Def_RNotes_PartI_Chapter02_Entry_2_5_1
import Definitions.hex_a0.hex_91.Def_RNotes_PartI_Chapter02_T1RRAlgebra
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge
import Definitions.hex_64.hex_42.Def_RNotes_PartII_Chapter01_Entry_1_4_9
import Definitions.hex_3f.hex_5a.Def_RNotes_PartI_Chapter11_Entry_11_3_2_Proof
import Definitions.hex_55.hex_92.Def_RNotes_PartII_Chapter01_Entry_1_6_6
import Definitions.hex_b3.hex_c2.Def_RNotes_P2M_PartI_entry_1_8_1_p02_aux
import Definitions.hex_ee.hex_df.Def_RNotes_Foundation_RamanujanTheta
import Definitions.hex_2d.hex_55.Def_RNotes_PartI_Chapter01_Probe_class_sum
import Definitions.hex_4b.hex_42.Def_RNotes_PartII_Chapter04_Entry_4_2_6
import Definitions.hex_7b.hex_c6.Def_RNotes_PartI_Chapter02_RRClassInvariantCore
import Definitions.hex_4b.hex_d0.Def_RNotes_P2M_PartI_entry_1_7_1_aux
import Theorems.hex_32.hex_3b.Thm_RamanujanLostNotebook_PartI_entry_1_9_2_p01
import Definitions.hex_f9.hex_9d.Def_RNotes_PartI_Chapter02_Entry_2_5_1
import Definitions.hex_a0.hex_91.Def_RNotes_PartI_Chapter02_T1RRAlgebra
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge
import Definitions.hex_64.hex_42.Def_RNotes_PartII_Chapter01_Entry_1_4_9
import Definitions.hex_3f.hex_5a.Def_RNotes_PartI_Chapter11_Entry_11_3_2_Proof
import Definitions.hex_55.hex_92.Def_RNotes_PartII_Chapter01_Entry_1_6_6
import Definitions.hex_b3.hex_c2.Def_RNotes_P2M_PartI_entry_1_8_1_p02_aux
import Definitions.hex_ee.hex_df.Def_RNotes_Foundation_RamanujanTheta
import Definitions.hex_2d.hex_55.Def_RNotes_PartI_Chapter01_Probe_class_sum
import Definitions.hex_4b.hex_42.Def_RNotes_PartII_Chapter04_Entry_4_2_6
import Definitions.hex_7b.hex_c6.Def_RNotes_PartI_Chapter02_RRClassInvariantCore
import Definitions.hex_4b.hex_d0.Def_RNotes_P2M_PartI_entry_1_7_1_aux
import Theorems.hex_e8.hex_12.Thm_RamanujanLostNotebook_PartI_entry_1_9_2_p02
import Definitions.hex_f9.hex_9d.Def_RNotes_PartI_Chapter02_Entry_2_5_1
import Definitions.hex_a0.hex_91.Def_RNotes_PartI_Chapter02_T1RRAlgebra
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge
import Definitions.hex_64.hex_42.Def_RNotes_PartII_Chapter01_Entry_1_4_9
import Definitions.hex_3f.hex_5a.Def_RNotes_PartI_Chapter11_Entry_11_3_2_Proof
import Definitions.hex_55.hex_92.Def_RNotes_PartII_Chapter01_Entry_1_6_6
import Definitions.hex_b3.hex_c2.Def_RNotes_P2M_PartI_entry_1_8_1_p02_aux
import Definitions.hex_ee.hex_df.Def_RNotes_Foundation_RamanujanTheta
import Definitions.hex_2d.hex_55.Def_RNotes_PartI_Chapter01_Probe_class_sum
import Definitions.hex_4b.hex_42.Def_RNotes_PartII_Chapter04_Entry_4_2_6
import Definitions.hex_7b.hex_c6.Def_RNotes_PartI_Chapter02_RRClassInvariantCore
import Definitions.hex_4b.hex_d0.Def_RNotes_P2M_PartI_entry_1_7_1_aux
import Definitions.hex_69.hex_93.Def_RNotes_P2M_PartI_entry_1_9_2_p03_aux
import Theorems.hex_8a.hex_35.Thm_RamanujanLostNotebook_PartI_entry_1_9_2_p05
import Definitions.hex_f9.hex_9d.Def_RNotes_PartI_Chapter02_Entry_2_5_1
import Definitions.hex_a0.hex_91.Def_RNotes_PartI_Chapter02_T1RRAlgebra
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge
import Definitions.hex_64.hex_42.Def_RNotes_PartII_Chapter01_Entry_1_4_9
import Definitions.hex_3f.hex_5a.Def_RNotes_PartI_Chapter11_Entry_11_3_2_Proof
import Definitions.hex_55.hex_92.Def_RNotes_PartII_Chapter01_Entry_1_6_6
import Definitions.hex_b3.hex_c2.Def_RNotes_P2M_PartI_entry_1_8_1_p02_aux
import Definitions.hex_ee.hex_df.Def_RNotes_Foundation_RamanujanTheta
import Definitions.hex_2d.hex_55.Def_RNotes_PartI_Chapter01_Probe_class_sum
import Definitions.hex_4b.hex_42.Def_RNotes_PartII_Chapter04_Entry_4_2_6
import Definitions.hex_7b.hex_c6.Def_RNotes_PartI_Chapter02_RRClassInvariantCore
import Definitions.hex_4b.hex_d0.Def_RNotes_P2M_PartI_entry_1_7_1_aux
import Theorems.hex_4e.hex_2b.Thm_RamanujanLostNotebook_PartI_entry_1_9_2_p08
import Definitions.hex_f9.hex_9d.Def_RNotes_PartI_Chapter02_Entry_2_5_1
import Definitions.hex_a0.hex_91.Def_RNotes_PartI_Chapter02_T1RRAlgebra
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge
import Definitions.hex_64.hex_42.Def_RNotes_PartII_Chapter01_Entry_1_4_9
import Definitions.hex_3f.hex_5a.Def_RNotes_PartI_Chapter11_Entry_11_3_2_Proof
import Definitions.hex_55.hex_92.Def_RNotes_PartII_Chapter01_Entry_1_6_6
import Definitions.hex_b3.hex_c2.Def_RNotes_P2M_PartI_entry_1_8_1_p02_aux
import Definitions.hex_ee.hex_df.Def_RNotes_Foundation_RamanujanTheta
import Definitions.hex_2d.hex_55.Def_RNotes_PartI_Chapter01_Probe_class_sum
import Definitions.hex_4b.hex_42.Def_RNotes_PartII_Chapter04_Entry_4_2_6
import Definitions.hex_7b.hex_c6.Def_RNotes_PartI_Chapter02_RRClassInvariantCore
import Definitions.hex_4b.hex_d0.Def_RNotes_P2M_PartI_entry_1_7_1_aux
import Theorems.hex_03.hex_ca.Thm_RamanujanLostNotebook_PartI_entry_1_9_3_p01
import Definitions.hex_f9.hex_9d.Def_RNotes_PartI_Chapter02_Entry_2_5_1
import Definitions.hex_a0.hex_91.Def_RNotes_PartI_Chapter02_T1RRAlgebra
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge
import Definitions.hex_64.hex_42.Def_RNotes_PartII_Chapter01_Entry_1_4_9
import Definitions.hex_3f.hex_5a.Def_RNotes_PartI_Chapter11_Entry_11_3_2_Proof
import Definitions.hex_55.hex_92.Def_RNotes_PartII_Chapter01_Entry_1_6_6
import Definitions.hex_b3.hex_c2.Def_RNotes_P2M_PartI_entry_1_8_1_p02_aux
import Definitions.hex_ee.hex_df.Def_RNotes_Foundation_RamanujanTheta
import Definitions.hex_2d.hex_55.Def_RNotes_PartI_Chapter01_Probe_class_sum
import Definitions.hex_4b.hex_42.Def_RNotes_PartII_Chapter04_Entry_4_2_6
import Definitions.hex_7b.hex_c6.Def_RNotes_PartI_Chapter02_RRClassInvariantCore
import Definitions.hex_4b.hex_d0.Def_RNotes_P2M_PartI_entry_1_7_1_aux
import Definitions.hex_c8.hex_1f.Def_RNotes_P2M_PartI_entry_1_9_3_p01_aux
import Definitions.hex_f6.hex_25.Def_RNotes_P2M_PartI_entry_1_9_1_p07_aux
import Definitions.hex_9d.hex_08.Def_RNotes_PartI_Chapter02_T1RRAnalytic
import Definitions.hex_4c.hex_df.Def_RNotes_PartI_Chapter03_Entry_3_2_10
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_1_9_2_p06`

Title: U2, V2 dissection component 6.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.9.2, p. 42, eq. (1.9.22).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    ((ramanujanTheta ((q : ℂ)) (((q : ℂ) ^ 4))) / (((Complex.exp (((Real.log q : ℂ) / 5))) ^ 2) * (thetaPsi (((q : ℂ) ^ 5))))) = (((((((thetaPsi ((q : ℂ))) / ((Complex.exp (((Real.log q : ℂ) / 2))) * (thetaPsi (((q : ℂ) ^ 5))))) ^ 2) + 1) - (ch1SquareRoot ((((((thetaPsi ((q : ℂ))) / ((Complex.exp (((Real.log q : ℂ) / 2))) * (thetaPsi (((q : ℂ) ^ 5))))) ^ 4) - (2 * (((thetaPsi ((q : ℂ))) / ((Complex.exp (((Real.log q : ℂ) / 2))) * (thetaPsi (((q
        : ℂ) ^ 5))))) ^ 2))) + 5)))) / 2) / ((ch1R ((Real.log q : ℂ))) ^ 2)) := by
  let t : ℂ := (Real.log q : ℂ)
  let z : ℂ := (q : ℂ)
  let r : ℂ := Complex.exp (t / 5)
  let T : ℂ := ch1R t
  let T4 : ℂ := ch1R (2 * t)
  let A : ℂ := ramanujanTheta (z ^ 2) (z ^ 3) / (r ^ 3 * thetaPsi (z ^ 5))
  let B : ℂ := ramanujanTheta z (z ^ 4) / (r ^ 2 * thetaPsi (z ^ 5))
  let L : ℂ := thetaPsi z / (Complex.exp (t / 2) * thetaPsi (z ^ 5))
  let K : ℝ := RNotes.PartI.Chapter02.T1RRAnalytic.k q
  let S : ℝ := (1 + K - K ^ 2) / K
  have ht : t.re < 0 := by
    dsimp [t]
    exact Real.log_neg h0 h1
  have hKpos : 0 < K := by
    dsimp [K]
    exact RNotes.PartI.Chapter02.T1RRAnalytic.k_pos q h0 h1
  have hKlt : K < 1 := by
    dsimp [K]
    exact RNotes.PartI.Chapter02.T1RRAnalytic.k_lt_one q h0 h1
  have hT : T = (RNotes.PartI.Chapter02.R q : ℂ) := by
    dsimp [T, t]
    exact e182_R_bridge q h0 h1
  have hT4 : T4 = (RNotes.PartI.Chapter02.R (q ^ 2) : ℂ) := by
    dsimp [T4, t]
    have hq20 : 0 < q ^ 2 := pow_pos h0 _
    have hq21 : q ^ 2 < 1 := pow_lt_one₀ h0.le h1 (by norm_num)
    have hlog : (Real.log (q ^ 2) : ℂ) = 2 * (Real.log q : ℂ) := by
      rw [Real.log_pow]
      push_cast
      ring
    have hR2 := e182_R_bridge (q ^ 2) hq20 hq21
    rw [hlog] at hR2
    exact hR2
  have hK : T * T4 ^ 2 = (K : ℂ) := by
    dsimp [T, T4, t, K]
    exact e182_k_bridge q h0 h1
  have hTne : T ≠ 0 := by
    rw [hT]
    exact_mod_cast (ne_of_gt (RNotes.PartI.Chapter02.T1RRAnalytic.R_pos q h0 h1))
  have hT4ne : T4 ≠ 0 := by
    rw [hT4]
    exact_mod_cast (ne_of_gt (RNotes.PartI.Chapter02.T1RRAnalytic.R_pos (q ^ 2) (pow_pos h0 _) (pow_lt_one₀ h0.le h1 (by norm_num))))
  have hKne : (K : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hKpos)
  have hKneR : K ≠ 0 := hKpos.ne'
  -- The two product-form components of Entry 1.9.3, in terms of `u = T`, `v = T4`.
  have hqexp : Complex.exp t = (q : ℂ) := by
    dsimp [t]
    rw [← Complex.ofReal_exp, Real.exp_log h0]
  have hA0 : A = (1 - T * T4 ^ 2) / (T * T4) := by
    have h := e192p03_A t ht
    dsimp only [A, r, z, T, T4]
    rw [← hqexp]
    exact h
  have hB0 : B = (1 + T * T4 ^ 2) / T4 := by
    have h := e192p03_B t ht
    dsimp only [B, r, z, T, T4]
    rw [← hqexp]
    exact h
  have hB : B = (1 + (K : ℂ)) / T4 := by
    rw [hB0, hK]
  -- `A * B = L^2 - 1` is `entry_1_9_2_p08`, which identifies `A`, `B`, `L` verbatim.
  have hprod : A * B = L ^ 2 - 1 := by
    dsimp only [A, B, L, z, r, t]
    exact entry_1_9_2_p08 q h0 h1
  have hS : L ^ 2 = (S : ℂ) := by
    have h1 : (1 - (K : ℂ)) * (1 + (K : ℂ)) / (T * T4 ^ 2) = L ^ 2 - 1 := by
      rw [← hprod, hA0, hB0, ← hK]
      have hT2ne : T * T4 ^ 2 ≠ 0 := mul_ne_zero hTne (pow_ne_zero 2 hT4ne)
      have hTTne : T * T4 ≠ 0 := mul_ne_zero hTne hT4ne
      field_simp [hTne, hT4ne, hT2ne, hTTne]
    rw [hK] at h1
    have hm : (1 - (K : ℂ)) * (1 + (K : ℂ)) = 1 - (K : ℂ) ^ 2 := by ring
    rw [hm] at h1
    have h2 : L ^ 2 = 1 + (1 - (K : ℂ) ^ 2) / (K : ℂ) := by
      rw [h1]
      ring
    rw [h2]
    dsimp only [S]
    push_cast
    field_simp [hKne]
    ring
  have hrel : (1 + (K : ℂ)) * T ^ 2 = (1 - (K : ℂ)) * T4 := by
    have hu : 0 < RNotes.PartI.Chapter02.R q :=
      RNotes.PartI.Chapter02.T1RRAnalytic.R_pos q h0 h1
    have hv : 0 < RNotes.PartI.Chapter02.R (q ^ 2) :=
      RNotes.PartI.Chapter02.T1RRAnalytic.R_pos _ (pow_pos h0 _)
        (pow_lt_one₀ h0.le h1 (by norm_num))
    have hc := RNotes.PartI.Chapter03.Entry_3_2_10.entry_3_2_10_a q h0 h1
    rw [div_eq_iff (add_pos hv (pow_pos hu 2)).ne'] at hc
    have hreal : (1 + K) * RNotes.PartI.Chapter02.R q ^ 2
        = (1 - K) * RNotes.PartI.Chapter02.R (q ^ 2) := by
      have hKdef : K = RNotes.PartI.Chapter02.R q * RNotes.PartI.Chapter02.R (q ^ 2) ^ 2 := rfl
      rw [hKdef]
      linear_combination (-1 : ℝ) * hc
    rw [hT, hT4]
    exact_mod_cast hreal
  have hsqrt : ch1SquareRoot (L ^ 4 - 2 * L ^ 2 + 5) = (((1 + K ^ 2) / K : ℝ) : ℂ) := by
    have hr : 0 ≤ (1 + K ^ 2) / K := div_nonneg (by positivity) hKpos.le
    have hsqR : S ^ 2 - 2 * S + 5 = ((1 + K ^ 2) / K : ℝ) ^ 2 := by
      dsimp only [S]
      field_simp [hKneR]
      ring
    have hsq : L ^ 4 - 2 * L ^ 2 + 5 = (((1 + K ^ 2) / K : ℝ) : ℂ) ^ 2 := by
      rw [show L ^ 4 = (L ^ 2) ^ 2 by ring, hS]
      push_cast
      exact_mod_cast hsqR
    rw [hsq, ← Complex.ofReal_pow,
      e197_sqrt (((1 + K ^ 2) / K : ℝ) ^ 2) (sq_nonneg _), Real.sqrt_sq hr]
  change B = ((L ^ 2 + 1 - ch1SquareRoot (L ^ 4 - 2 * L ^ 2 + 5)) / 2) / T ^ 2
  rw [hB, hsqrt, hS]
  have hnumR : (S + 1 - (1 + K ^ 2) / K) / 2 = 1 - K := by
    show ((1 + K - K ^ 2) / K + 1 - (1 + K ^ 2) / K) / 2 = 1 - K
    rw [div_add_one hKneR, div_sub_div_same, div_div,
      div_eq_iff (mul_ne_zero hKneR two_ne_zero)]
    ring
  have hnum : ((S : ℂ) + 1 - (((1 + K ^ 2) / K : ℝ) : ℂ)) / 2 = 1 - (K : ℂ) := by
    exact_mod_cast hnumR
  rw [hnum, div_eq_div_iff hT4ne (pow_ne_zero 2 hTne)]
  linear_combination hrel

