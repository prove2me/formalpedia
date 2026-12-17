-- Prove2me | solution 1 for RenyiNonaddAllP.lemma_C_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:29:36.270984+00:00
-- url     : https://prove2.me/submissions/4bd6e694-4c65-4370-9e4a-94ff72b138d1

import Mathlib
import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_3a.hex_64.Def_QFairEx_kronMap
import Definitions.hex_ed.hex_6f.Def_RenyiNonaddAllP_Basic
import Definitions.hex_ab.hex_d4.Def_RenyiNonaddAllP_RandomModel
import Definitions.hex_60.hex_ea.Def_RenyiNonaddAllP_Bodies
import Definitions.hex_60.hex_ff.Def_RenyiNonaddAllP_Antisym
import Definitions.hex_c4.hex_63.Def_RenyiNonaddAllP_FreeProb
import Definitions.hex_a6.hex_73.Def_RenyiNonaddAllP_Certificate

open RenyiNonaddAllP
open Matrix MeasureTheory Filter Topology Asymptotics
open scoped Kronecker ComplexOrder

/-- `c_t(u) = t(1-u) + (1-t)u - 2√(t(1-t))√(u(1-u))` for `t, u ∈ [0,1]`. -/
private lemma ct_eq (t u : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ct t u = t * (1 - u) + (1 - t) * u
      - 2 * (Real.sqrt (t * (1 - t)) * Real.sqrt (u * (1 - u))) := by
  have hp2 : Real.sqrt (t * (1 - u)) ^ 2 = t * (1 - u) := Real.sq_sqrt (by nlinarith)
  have hq2 : Real.sqrt ((1 - t) * u) ^ 2 = (1 - t) * u := Real.sq_sqrt (by nlinarith)
  have hpq : Real.sqrt (t * (1 - u)) * Real.sqrt ((1 - t) * u)
      = Real.sqrt (t * (1 - t)) * Real.sqrt (u * (1 - u)) := by
    rw [← Real.sqrt_mul (by nlinarith), ← Real.sqrt_mul (by nlinarith)]
    congr 1
    ring
  unfold ct
  rw [← hpq]
  linear_combination hp2 + hq2

/-- The pointwise bound behind the certificate: `a u - z c_t(u) ≤ q_t(a, z)` for `u ∈ [0,1]`. -/
private lemma pointwise_le_qt (t u a z : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) : a * u - z * ct t u ≤ qt t a z := by
  rw [ct_eq t u ht0 ht1 hu0 hu1]
  unfold qt
  have hP2 : Real.sqrt (t * (1 - t)) ^ 2 = t * (1 - t) := Real.sq_sqrt (by nlinarith)
  have hY2 : Real.sqrt (u * (1 - u)) ^ 2 = u * (1 - u) := Real.sq_sqrt (by nlinarith)
  set P := Real.sqrt (t * (1 - t)) with hP
  set Y := Real.sqrt (u * (1 - u)) with hY
  have key : (a ^ 2 - 2 * a * z * (1 - 2 * t) + z ^ 2)
      - (2 * a * u - 2 * z * (t * (1 - u) + (1 - t) * u - 2 * (P * Y)) - a + z) ^ 2
      = 4 * ((z * (1 - 2 * t) - a) * Y - (1 - 2 * u) * z * P) ^ 2 := by
    linear_combination (-4 * (z * (1 - 2 * t) - a) ^ 2 - 16 * z ^ 2 * P ^ 2) * hY2
      + (-4 * z ^ 2) * hP2
  have hsq : (2 * a * u - 2 * z * (t * (1 - u) + (1 - t) * u - 2 * (P * Y)) - a + z) ^ 2
      ≤ a ^ 2 - 2 * a * z * (1 - 2 * t) + z ^ 2 := by
    nlinarith [sq_nonneg ((z * (1 - 2 * t) - a) * Y - (1 - 2 * u) * z * P)]
  have h1 := Real.abs_le_sqrt hsq
  have h2 := le_abs_self (2 * a * u - 2 * z * (t * (1 - u) + (1 - t) * u - 2 * (P * Y)) - a + z)
  linarith

theorem solution (k : ℕ) (hk : 2 ≤ k) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (L z : ℝ)
    (hL0 : 0 < L) (hL1 : L < 1) (hz : 0 ≤ z) (hU : Ukt k t L z ≤ 0) :
    Lstar k t ≤ L ∧ ∀ l ∈ Lam k t, ∀ i : Fin k, l i ≤ L := by
  have hmain : ∀ l ∈ Lam k t, ∀ i : Fin k, l i ≤ L := by
    rintro l ⟨u, hu, hpos, rfl⟩ i
    simp only [Dkt, Set.mem_setOf_eq] at hu
    obtain ⟨hu01, hsum⟩ := hu
    dsimp only
    rw [div_le_iff₀ hpos]
    -- the bound at the index `i`
    have h1 := pointwise_le_qt t (u i) (1 - L) z ht0 ht1 (hu01 i).1 (hu01 i).2
    -- the bounds at the other indices
    have h2 : ∑ j ∈ Finset.univ.erase i, (-L * u j - z * ct t (u j))
        ≤ ∑ j ∈ Finset.univ.erase i, qt t (-L) z :=
      Finset.sum_le_sum fun j _ => pointwise_le_qt t (u j) (-L) z ht0 ht1 (hu01 j).1 (hu01 j).2
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum] at h2
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    rw [hcast] at h2
    have hsu := Finset.add_sum_erase Finset.univ u (Finset.mem_univ i)
    have hsc := Finset.add_sum_erase Finset.univ (fun j => ct t (u j)) (Finset.mem_univ i)
    have hLsu : L * u i + L * ∑ j ∈ Finset.univ.erase i, u j = L * ∑ j, u j := by
      rw [← hsu]
      ring
    have hzsc : z * ct t (u i) + z * ∑ j ∈ Finset.univ.erase i, ct t (u j)
        = z * ∑ j, ct t (u j) := by
      rw [← hsc]
      ring
    unfold Ukt at hU
    have hzk : z * (∑ j, ct t (u j)) ≤ z * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_left hsum hz
    have hzk' : z / (k : ℝ) = z * (1 / (k : ℝ)) := by ring
    nlinarith
  refine ⟨?_, hmain⟩
  unfold Lstar
  rw [dif_pos (by omega)]
  apply Real.sSup_le
  · rintro _ ⟨l, hl, rfl⟩
    exact hmain l hl _
  · exact hL0.le
