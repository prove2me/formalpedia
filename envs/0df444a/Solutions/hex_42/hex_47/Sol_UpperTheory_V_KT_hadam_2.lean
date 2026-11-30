-- Prove2me | solution 2 for UpperTheory.V.KT.hadam
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:25:54.98653+00:00
-- url     : https://prove2.me/submissions/74dc87f7-a6c9-4fc2-97f7-07cbdcbf7c56

import Definitions.hex_cd.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Hadam
import Mathlib
import Mathlib.Tactic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder
theorem _root_.solution :
    ∀ (N : ℕ) (G : Matrix (Fin N) (Fin N) ℂ), G.PosSemidef → (∀ a, (G a a).re ≤ 1) →
    0 ≤ G.det.re ∧ G.det.re ≤ 1 ∧ ‖G.det‖ = G.det.re  := by
  intro N G hG hd
  have hH := hG.isHermitian
  have hev := hG.eigenvalues_nonneg
  have hdet : G.det = ((∏ i, hH.eigenvalues i : ℝ) : ℂ) := by
    rw [hH.det_eq_prod_eigenvalues]; push_cast; rfl
  have htr : ∑ i, hH.eigenvalues i ≤ N := by
    have h1 := hH.trace_eq_sum_eigenvalues
    have h2 : (G.trace).re = ∑ i, hH.eigenvalues i := by
      rw [h1]; simp
    rw [← h2, Matrix.trace, Complex.re_sum]
    refine (Finset.sum_le_sum fun i _ => hd i).trans ?_
    simp
  have h0 : 0 ≤ ∏ i, hH.eigenvalues i := Finset.prod_nonneg fun i _ => hev i
  have h1 : ∏ i, hH.eigenvalues i ≤ 1 := by
    have : ∏ i, hH.eigenvalues i ≤ ∏ i : Fin N, Real.exp (hH.eigenvalues i - 1) :=
      Finset.prod_le_prod (fun i _ => hev i) fun i _ => by
        have := Real.add_one_le_exp (hH.eigenvalues i - 1)
        linarith
    refine this.trans ?_
    rw [← Real.exp_sum]
    refine Real.exp_le_one_iff.mpr ?_
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ∏ i, hH.eigenvalues i := ⟨_, rfl⟩
  rw [← hQ] at h0 h1
  have hd2 : G.det = (Q : ℂ) := by
    rw [hdet, hQ, Complex.ofReal_prod]
  rw [hd2]
  refine ⟨by simpa using h0, by simpa using h1, ?_⟩
  rw [Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg h0]
