-- Prove2me | solution 1 for SSLWithoutPairs.negative_definite_decay
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:01:39.975473+00:00
-- url     : https://prove2.me/submissions/fefa83ae-4b03-4419-a61d-93f843faa68c

import Mathlib
import Definitions.hex_35.hex_94.Def_SSLWithoutPairs_Basic

open MeasureTheory ProbabilityTheory Filter Topology Matrix

namespace SSLWithoutPairs

theorem _root_.solution {d : ℕ} (H : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hH : ∀ t : ℝ, 0 ≤ t → (H t).PosDef) (lam0 : ℝ) (hlam0 : 0 < lam0)
    (hmin : ∀ t : ℝ, 0 ≤ t → lam0 ≤ minEig (H t)) (w : ℝ → Fin d → ℝ)
    (hw : ∀ t : ℝ, 0 ≤ t → ∀ i,
      HasDerivWithinAt (fun s => w s i) (-(H t *ᵥ w t) i) (Set.Ici 0) t) :
    (∀ t : ℝ, 0 ≤ t → l2Norm (w t) ≤ Real.exp (-lam0 * t) * l2Norm (w 0)) ∧
      Tendsto w atTop (𝓝 0) := by
  classical
  have ray (t : ℝ) (ht : 0 ≤ t) :
      lam0 * sqNorm (w t) ≤ w t ⬝ᵥ (H t *ᵥ w t) := by
    let B := H t - Matrix.scalar (Fin d) lam0
    have hb : B.IsHermitian := (hH t ht).isHermitian.sub (Matrix.isHermitian_diagonal _)
    have hp : B.PosSemidef := hb.posSemidef_iff_eigenvalues_nonneg.mpr (by
      intro i
      have hr : B.charpoly.IsRoot (hb.eigenvalues i) := by
        rw [← Polynomial.mem_roots B.charpoly_monic.ne_zero, hb.roots_charpoly_eq_eigenvalues]
        exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ_val _, rfl⟩
      have hr' : (H t).charpoly.IsRoot (hb.eigenvalues i + lam0) := by
        have eqB : B.charpoly = _ := Matrix.charpoly_sub_scalar (H t) lam0
        rw [Polynomial.IsRoot, eqB, Polynomial.eval_comp] at hr
        simpa [Polynomial.IsRoot] using hr
      have h := (hmin t ht).trans (csInf_le (Polynomial.finite_setOfPred_isRoot
        (H t).charpoly_monic.ne_zero).bddBelow hr')
      change 0 ≤ hb.eigenvalues i
      linarith)
    have hh := hp.dotProduct_mulVec_nonneg (w t)
    simpa [B, Matrix.sub_mulVec, Matrix.scalar, Matrix.mulVec_diagonal, dotProduct,
      Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, sqNorm, Finset.mul_sum,
      pow_two, mul_left_comm, sub_nonneg] using hh
  let E := fun t => Real.exp (2 * lam0 * t) * sqNorm (w t)
  let D := fun t => Real.exp (2 * lam0 * t) *
    (2 * lam0 * sqNorm (w t) - 2 * (w t ⬝ᵥ (H t *ᵥ w t)))
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt E (D t) (Set.Ici 0) t := by
    have h := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ => (hw t ht i).pow 2)
    have he := (((hasDerivAt_id t).const_mul (2 * lam0)).exp.hasDerivWithinAt).mul h
    apply he.congr_deriv
    simp only [D, sqNorm, dotProduct, id_eq, mul_one, Pi.pow_apply, Nat.cast_ofNat,
      Nat.reduceSub, pow_one]
    have hsum : (∑ i, 2 * w t i * -(H t *ᵥ w t) i) = -2 * ∑ i, w t i * (H t *ᵥ w t) i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hsum]
    ring
  have ha : AntitoneOn E (Set.Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _) (fun t ht => (hd t ht).continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).mono interior_subset) (fun t ht =>
        mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [ray t (interior_subset ht)]))
  have bound (t : ℝ) (ht : 0 ≤ t) : l2Norm (w t) ≤ Real.exp (-lam0 * t) * l2Norm (w 0) := by
    have h := ha (show (0:ℝ) ∈ Set.Ici 0 from by simp) ht ht
    simp [E] at h
    have hm := mul_le_mul_of_nonneg_left h (Real.exp_pos (-(2*lam0*t))).le
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hm
    have hs (s : ℝ) : 0 ≤ sqNorm (w s) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have he : Real.exp (-(2*lam0*t)) = Real.exp (-lam0*t)^2 := by
      rw [pow_two, ← Real.exp_add]; congr 1; ring
    rw [he] at hm
    simpa [l2Norm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le] using Real.sqrt_le_sqrt hm
  refine ⟨bound, tendsto_pi_nhds.mpr fun i => ?_⟩
  have he := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop hlam0)).mul_const (l2Norm (w 0))
  change Tendsto (fun t => w t i) atTop (𝓝 0)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    apply le_trans _ (bound t ht)
    rw [l2Norm, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (w t j)) (Finset.mem_univ i))
  · simpa [Function.comp_def, neg_mul] using he

end SSLWithoutPairs
