-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_1_9_2_p09
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-11T16:13:18.063531+00:00
-- url     : https://prove2.me/submissions/90c760c7-ad8d-4f59-8382-6d35cd7ed4ad

import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi
import Theorems.hex_61.hex_0e.Thm_RamanujanLostNotebook_PartI_entry_1_8_2_p01
import Definitions.hex_84.hex_45.Def_RNotes_P2M_PartI_entry_1_8_2_p01
import Definitions.hex_f9.hex_9d.Def_RNotes_PartI_Chapter02_Entry_2_5_1
import Definitions.hex_a0.hex_91.Def_RNotes_PartI_Chapter02_T1RRAlgebra
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge
import Definitions.hex_64.hex_42.Def_RNotes_PartII_Chapter01_Entry_1_4_9
import Definitions.hex_3f.hex_5a.Def_RNotes_PartI_Chapter11_Entry_11_3_2_Proof
import Definitions.hex_7b.hex_c6.Def_RNotes_PartI_Chapter02_RRClassInvariantCore
import Definitions.hex_55.hex_92.Def_RNotes_PartII_Chapter01_Entry_1_6_6
import Definitions.hex_4b.hex_42.Def_RNotes_PartII_Chapter04_Entry_4_2_6
import Definitions.hex_69.hex_93.Def_RNotes_P2M_PartI_entry_1_9_2_p03_aux
import Theorems.hex_4e.hex_2b.Thm_RamanujanLostNotebook_PartI_entry_1_9_2_p08
import Definitions.hex_f9.hex_9d.Def_RNotes_PartI_Chapter02_Entry_2_5_1
import Definitions.hex_a0.hex_91.Def_RNotes_PartI_Chapter02_T1RRAlgebra
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge
import Definitions.hex_64.hex_42.Def_RNotes_PartII_Chapter01_Entry_1_4_9
import Definitions.hex_3f.hex_5a.Def_RNotes_PartI_Chapter11_Entry_11_3_2_Proof
import Definitions.hex_7b.hex_c6.Def_RNotes_PartI_Chapter02_RRClassInvariantCore
import Definitions.hex_55.hex_92.Def_RNotes_PartII_Chapter01_Entry_1_6_6
import Definitions.hex_4b.hex_42.Def_RNotes_PartII_Chapter04_Entry_4_2_6
import Definitions.hex_9d.hex_08.Def_RNotes_PartI_Chapter02_T1RRAnalytic
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_1_9_2_p09`

Title: U2, V2 dissection component 9.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.9.2, p. 42, eq. (1.9.24).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    ((((ramanujanTheta (((q : ℂ) ^ 2)) (((q : ℂ) ^ 3))) / (((Complex.exp (((Real.log q : ℂ) / 5))) ^ 3) * (thetaPsi (((q : ℂ) ^ 5))))) ^ 5) + (((ramanujanTheta ((q : ℂ)) (((q : ℂ) ^ 4))) / (((Complex.exp (((Real.log q : ℂ) / 5))) ^ 2) * (thetaPsi (((q : ℂ) ^ 5))))) ^ 5)) = (((((((thetaPsi ((q : ℂ))) / ((Complex.exp (((Real.log q : ℂ) / 2))) * (thetaPsi (((q : ℂ) ^ 5))))) ^ 2) - 1) ^ 3) - ((2 * (((thetaPsi ((q : ℂ))) / ((Complex.exp (((Real.log
        q : ℂ) / 2))) * (thetaPsi (((q : ℂ) ^ 5))))) ^ 2)) * ((((thetaPsi ((q : ℂ))) / ((Complex.exp (((Real.log q : ℂ) / 2))) * (thetaPsi (((q : ℂ) ^ 5))))) ^ 2) - 1))) + (10 * ((((thetaPsi ((q : ℂ))) / ((Complex.exp (((Real.log q : ℂ) / 2))) * (thetaPsi (((q : ℂ) ^ 5))))) ^ 2) - 1))) := by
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
  have h1K : (1 + (K : ℂ)) ≠ 0 := by
    have : (0 : ℝ) < 1 + K := by linarith
    exact_mod_cast (ne_of_gt this)
  have h1Km : (1 - (K : ℂ)) ≠ 0 := by
    have : (0 : ℝ) < 1 - K := by linarith
    exact_mod_cast (ne_of_gt this)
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
  obtain ⟨_, _, hu, hv⟩ := RNotes.PartI.Chapter02.T1RRAnalytic.k_parameterization q h0 h1
  have hT5 : T ^ 5 = (K : ℂ) * (((1 - K) / (1 + K) : ℝ) : ℂ) ^ 2 := by
    dsimp only [K]
    rw [hT]
    exact_mod_cast hu
  have hT45 : T4 ^ 5 = (K : ℂ) ^ 2 / (((1 - K) / (1 + K) : ℝ) : ℂ) := by
    dsimp only [K]
    rw [hT4]
    exact_mod_cast hv
  have hA5 : A ^ 5 = ((1 - (K : ℂ)) ^ 4 * (1 + (K : ℂ))) / (K : ℂ) ^ 3 := by
    rw [hA0, hK]
    rw [div_pow, mul_pow, hT5, hT45]
    push_cast
    field_simp [hKne, h1K, h1Km] <;> ring
  have hB5 : B ^ 5 = ((1 + (K : ℂ)) ^ 4 * (1 - (K : ℂ))) / (K : ℂ) ^ 2 := by
    rw [hB0, hK]
    rw [div_pow, hT45]
    push_cast
    field_simp [hKne, h1K, h1Km] <;> ring
  change A ^ 5 + B ^ 5 = (L ^ 2 - 1) ^ 3 - 2 * L ^ 2 * (L ^ 2 - 1) + 10 * (L ^ 2 - 1)
  rw [hA5, hB5, hS]
  dsimp only [S]
  push_cast
  field_simp [hKne]
  ring

