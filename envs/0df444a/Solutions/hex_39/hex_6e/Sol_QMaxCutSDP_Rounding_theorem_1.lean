-- Prove2me | solution 1 for QMaxCutSDP.Rounding.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T03:52:36.159776+00:00
-- url     : https://prove2.me/submissions/81863388-7071-4971-8010-5b09c64e8a19

import Mathlib
import Definitions.hex_8c.hex_0f.Def_QMaxCutSDP_Rounding_Model
import Theorems.hex_b7.hex_58.Thm_QMaxCutSDP_Rounding_lemma_1
import Theorems.hex_66.hex_0c.Thm_QMaxCutSDP_Rounding_lemma_2
import Theorems.hex_b0.hex_07.Thm_QMaxCutSDP_Rounding_expected_ge_sdp

open Matrix MeasureTheory

open QMaxCutSDP.Rounding

theorem solution {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Fin n → Fin n → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (v : SDPVec n N) (hv : IsSFeasible v)
    (hopt : ∀ (N' : ℕ) (u : SDPVec n N'),
      IsSFeasible u → sObj G w u ≤ sObj G w v)
    (φ : State n) (hφ : star φ ⬝ᵥ φ = 1) :
    (∀ a : Fin 3, Integrable
      (fun r => energy G w (outState G (bits v a r) (thetaE v))) (stdGaussian N)) ∧
    (0.562 : ℝ) * energy G w φ ≤ expectedEnergy G w v := by
  obtain ⟨hint, hexp⟩ := expected_ge_sdp G w hw v hv
  refine ⟨hint, ?_⟩
  by_cases hn : 2 ≤ n
  · obtain ⟨M, hM_feas, hM_ge⟩ := lemma_1 (k := 2) le_rfl hn G w hw φ hφ
    obtain ⟨N', u, hu_feas, hu_ge⟩ := lemma_2 G w M hM_feas
    have hopt_u : sObj G w u ≤ sObj G w v := hopt N' u hu_feas
    have hle : energy G w φ ≤ sObj G w v := le_trans (le_trans hM_ge hu_ge) hopt_u
    have hmul : (0.562 : ℝ) * energy G w φ ≤ (0.562 : ℝ) * sObj G w v :=
      mul_le_mul_of_nonneg_left hle (by norm_num)
    exact le_trans hmul hexp
  · have hno_lt : ∀ i j : Fin n, ¬ (i < j ∧ G.Adj i j) := by
      intro i j ⟨hij, _⟩
      omega
    have hham : hamiltonian G w = 0 := by
      unfold hamiltonian
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg (hno_lt i j)]
    have henergy : energy G w φ = 0 := by
      unfold energy; rw [hham, Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re]
    have hsobj : sObj G w v = 0 := by
      unfold sObj
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg (hno_lt i j)]
    rw [henergy, mul_zero]
    rw [hsobj, mul_zero] at hexp
    exact hexp
