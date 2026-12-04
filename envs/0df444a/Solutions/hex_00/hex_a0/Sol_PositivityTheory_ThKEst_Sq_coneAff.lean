-- Prove2me | solution 1 for PositivityTheory.ThKEst.Sq.coneAff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T06:07:20.088503+00:00
-- url     : https://prove2.me/submissions/49072d7c-7b22-4b87-8a5a-b85096719b77

import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_d5.hex_f6.Def_ReciprocityTheory_ThetaSummability_TailSumEstimates_ConeExp
import Definitions.hex_8e.hex_dc.Def_Development_WeilBound_ThetaLifts_FrameEstimates_InitialPairs_SquareIntegrableIntegralHolds
import Theorems.hex_93.hex_d1.Thm_ReciprocityTheory_ThetaSummability_Est_integrableOn_exp_logCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst PositivityTheory.ThKEst.Sq
open scoped ENNReal
open MeasureTheory Finset PositivityTheory.ThKEst

theorem cone_exponent_bound_holds : ConeExp := by
  intro r c hc
  have h1 := ReciprocityTheory.ThetaSummability.Est.integrableOn_exp_logCone (0 : ℝ) (s := c) fun k => by
    have := hc (k.val + 1) (by omega) k.isLt
    unfold psum at this
    unfold ReciprocityTheory.ThetaSummability.Est.partialSum
    rw [Finset.sum_filter]
    simpa only [Nat.lt_succ_iff, Fin.le_def] using this
  have h2 : Cone r ⊆ ReciprocityTheory.ThetaSummability.Est.logCone r 0 := fun t ht k => by
    unfold ReciprocityTheory.ThetaSummability.Est.gap
    split_ifs with h
    · exact sub_nonneg.2 (ht.1 (by simp [Fin.le_def]))
    · simpa using ht.2 k
  refine (lintegral_mono_set h2).trans_lt ?_
  have h3 := h1.2
  rwa [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)] at h3


theorem sum_cut {q N : ℕ} (hN : q ≤ N) (g : ℕ → ℝ) :
    ∑ j : Fin q, g j = ∑ j ∈ range N, if j < q then g j else 0 := by
  rw [Fin.sum_univ_eq_sum_range g, ← Finset.sum_filter]
  congr 1
  ext j
  simp only [mem_range, mem_filter]
  omega

theorem solution (r : ℕ) (a b : ℝ) (h : ∀ k : ℕ, 1 ≤ k → k ≤ r → a + b * ((k : ℝ) - 1) / 2 < 0) :
    ∫⁻ t in Cone r, ENNReal.ofReal (Real.exp (∑ i : Fin r, (a + b * (i.val : ℝ)) * t i)) < ⊤  := by
  refine cone_exponent_bound_holds r _ fun k hk hkr => ?_
  have e : psum (fun i : Fin r => a + b * (i.val : ℝ)) k = k * (a + b * ((k : ℝ) - 1) / 2) := by
    unfold psum
    rw [Fin.sum_univ_eq_sum_range (fun j => if j < k then a + b * (j : ℝ) else 0), ← sum_cut hkr (fun j => a + b * (j : ℝ)),
      Fin.sum_univ_eq_sum_range (fun j => a + b * (j : ℝ))]
    clear h hk hkr
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [e]
  exact mul_neg_of_pos_of_neg (by exact_mod_cast hk) (h k hk hkr)
