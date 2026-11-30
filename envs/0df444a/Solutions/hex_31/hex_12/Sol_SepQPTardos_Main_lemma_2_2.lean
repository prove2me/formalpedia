-- Prove2me | solution 1 for SepQPTardos.Main.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @DLamdata
-- created : 2026-11-30T09:32:05.186347+00:00
-- url     : https://prove2.me/submissions/3374e8a5-e220-4982-bf30-c427d29ebb1d

import Definitions.hex_09.hex_dd.Def_SepQPTardos_Main_Circuits
import Mathlib.Analysis.Convex.Function
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open SepQPTardos.Main

theorem solution {m : ℕ} (ψ : Fin m → ℝ → ℝ) (hψ : ∀ e, ConvexOn ℝ Set.univ (ψ e))
    (v w h : Fin m → ℝ) (hconf : Conformal h (w - v)) (hle : ∀ e, |h e| ≤ |w e - v e|) :
    ∑ e, ψ e (v e + h e) + ∑ e, ψ e (w e - h e) ≤ ∑ e, ψ e (v e) + ∑ e, ψ e (w e) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  let δ := w e - v e
  have hsign : 0 ≤ h e * δ := hconf.1 e
  have habs : |h e| ≤ |δ| := hle e
  by_cases hd : δ = 0
  · have hz : h e = 0 := abs_nonpos_iff.mp (by simpa [hd] using habs)
    simp [hz]
  · let t := h e / δ
    have ht : 0 ≤ t := div_nonneg_iff.mpr (mul_nonneg_iff.mp hsign)
    have ht1 : t ≤ 1 := le_trans (le_abs_self t) (by
      dsimp [t]
      rw [abs_div]
      exact (div_le_one (abs_pos.mpr hd)).mpr habs)
    have hmul : t * (w e - v e) = h e := div_mul_cancel₀ (h e) hd
    have ha : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have first := (hψ e).2 (Set.mem_univ (v e)) (Set.mem_univ (w e)) ha ht (by ring : 1-t+t=1)
    have second := (hψ e).2 (Set.mem_univ (v e)) (Set.mem_univ (w e)) ht ha (by ring : t+(1-t)=1)
    simp only [smul_eq_mul] at first second
    rw [show (1-t) * v e + t * w e = v e + h e by linarith only [hmul]] at first
    rw [show t * v e + (1-t) * w e = w e - h e by linarith only [hmul]] at second
    linarith only [first,second]
