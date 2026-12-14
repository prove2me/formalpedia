-- Prove2me | solution 1 for StochGradTrack.Const.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:31:52.615608+00:00
-- url     : https://prove2.me/submissions/cb221530-d63b-458e-85e6-3fb3e5112aae

import Mathlib
import Definitions.hex_5a.hex_76.Def_StochGradTrack_Const_Matrix

open StochGradTrack.Const

open MeasureTheory ProbabilityTheory Matrix

namespace P2M_2f262096

lemma adj_nonneg (M : Matrix (Fin 3) (Fin 3) ℝ) (hoff : ∀ i j, i ≠ j → M i j ≤ 0)
    (hdiag : ∀ i, 0 < M i i) (hdet : 0 < M.det) : ∀ k i, 0 ≤ M.adjugate k i := by
  rw [Matrix.det_fin_three] at hdet
  have h01 := hoff 0 1 (by decide)
  have h02 := hoff 0 2 (by decide)
  have h10 := hoff 1 0 (by decide)
  have h12 := hoff 1 2 (by decide)
  have h20 := hoff 2 0 (by decide)
  have h21 := hoff 2 1 (by decide)
  have d0 := hdiag 0
  have d1 := hdiag 1
  have d2 := hdiag 2
  have c00 : 0 < M 1 1 * M 2 2 - M 1 2 * M 2 1 := by
    have e1 : 0 ≤ M 1 2 * M 2 0 - M 1 0 * M 2 2 := by
      nlinarith [mul_nonneg_of_nonpos_of_nonpos h12 h20, mul_nonpos_of_nonpos_of_nonneg h10 d2.le]
    have e2 : 0 ≤ M 1 0 * M 2 1 - M 1 1 * M 2 0 := by
      nlinarith [mul_nonneg_of_nonpos_of_nonpos h10 h21, mul_nonpos_of_nonneg_of_nonpos d1.le h20]
    by_contra hc
    push Not at hc
    have := mul_nonpos_of_nonneg_of_nonpos d0.le hc
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h01 e1, mul_nonpos_of_nonpos_of_nonneg h02 e2]
  have c11 : 0 < M 0 0 * M 2 2 - M 0 2 * M 2 0 := by
    have e1 : 0 ≤ M 0 2 * M 2 1 - M 0 1 * M 2 2 := by
      nlinarith [mul_nonneg_of_nonpos_of_nonpos h02 h21, mul_nonpos_of_nonpos_of_nonneg h01 d2.le]
    have e2 : 0 ≤ M 0 1 * M 2 0 - M 0 0 * M 2 1 := by
      nlinarith [mul_nonneg_of_nonpos_of_nonpos h01 h20, mul_nonpos_of_nonneg_of_nonpos d0.le h21]
    by_contra hc
    push Not at hc
    have := mul_nonpos_of_nonneg_of_nonpos d1.le hc
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h10 e1, mul_nonpos_of_nonpos_of_nonneg h12 e2]
  have c22 : 0 < M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
    have e1 : 0 ≤ M 0 1 * M 1 2 - M 0 2 * M 1 1 := by
      nlinarith [mul_nonneg_of_nonpos_of_nonpos h01 h12, mul_nonpos_of_nonpos_of_nonneg h02 d1.le]
    have e2 : 0 ≤ M 0 2 * M 1 0 - M 0 0 * M 1 2 := by
      nlinarith [mul_nonneg_of_nonpos_of_nonpos h02 h10, mul_nonpos_of_nonneg_of_nonpos d0.le h12]
    by_contra hc
    push Not at hc
    have := mul_nonpos_of_nonneg_of_nonpos d2.le hc
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h20 e1, mul_nonpos_of_nonpos_of_nonneg h21 e2]
  intro k i
  rw [Matrix.adjugate_fin_three]
  fin_cases k <;> fin_cases i <;> simp
  · linarith
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg h01 d2.le) (mul_nonneg_of_nonpos_of_nonpos h02 h21)
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg h02 d1.le) (mul_nonneg_of_nonpos_of_nonpos h01 h12)
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg h10 d2.le) (mul_nonneg_of_nonpos_of_nonpos h12 h20)
  · linarith
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos d0.le h12) (mul_nonneg_of_nonpos_of_nonpos h02 h10)
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos d1.le h20) (mul_nonneg_of_nonpos_of_nonpos h10 h21)
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos d0.le h21) (mul_nonneg_of_nonpos_of_nonpos h01 h20)
  · linarith

lemma adj_argument (M : Matrix (Fin 3) (Fin 3) ℝ) (hoff : ∀ i j, i ≠ j → M i j ≤ 0)
    (hdiag : ∀ i, 0 < M i i) (hdet : 0 < M.det) (a : Fin 3 → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, (M *ᵥ a) i ≤ 0) : ∀ i, a i = 0 := by
  have hadj := adj_nonneg M hoff hdiag hdet
  intro k
  have h1 : M.adjugate *ᵥ (M *ᵥ a) = M.det • a := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have h2 : (M.adjugate *ᵥ (M *ᵥ a)) k ≤ 0 := by
    rw [Matrix.mulVec, dotProduct]
    apply Finset.sum_nonpos
    intro i _
    exact mul_nonpos_of_nonneg_of_nonpos (hadj k i) (hb i)
  rw [h1] at h2
  simp only [Pi.smul_apply, smul_eq_mul] at h2
  have := ha k
  have h3 : a k ≤ 0 := by
    by_contra hc
    push Not at hc
    have := mul_pos hdet hc
    linarith
  linarith

end P2M_2f262096

theorem solution (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : S.IsIrreducible) (lam : ℝ)
    (hlam : 0 < lam) (hdiag : ∀ i, S i i < lam) :
    spectralRadius ℂ (S.map (algebraMap ℝ ℂ)) < ENNReal.ofReal lam ↔
      0 < (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - S).det := by
  have hnn := hS.nonneg
  set Sc := S.map (algebraMap ℝ ℂ) with hSc
  have hchar : ∀ t : ℝ, S.charpoly.eval t = (t • (1 : Matrix (Fin 3) (Fin 3) ℝ) - S).det := by
    intro t
    rw [Matrix.eval_charpoly]
    congr 1
    ext i j
    simp [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  have hmemreal : ∀ t : ℝ, (t • (1 : Matrix (Fin 3) (Fin 3) ℝ) - S).det = 0 →
      (t : ℂ) ∈ spectrum ℂ Sc := by
    intro t ht
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hSc, Matrix.charpoly_map, Polynomial.IsRoot.def]
    rw [Polynomial.eval_map_algebraMap]
    have : (t : ℂ) = algebraMap ℝ ℂ t := rfl
    rw [this, Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval, hchar, ht, map_zero]
  have hle : ∀ k ∈ spectrum ℂ Sc, (‖k‖₊ : ENNReal) ≤ spectralRadius ℂ Sc := by
    intro k hk
    exact le_iSup₂ (f := fun k _ => (‖k‖₊ : ENNReal)) k hk
  constructor
  · intro hrad
    by_contra hdet
    push Not at hdet
    have hp : Filter.Tendsto (fun x => S.charpoly.eval x) Filter.atTop Filter.atTop := by
      apply Polynomial.tendsto_atTop_of_leadingCoeff_nonneg
      · rw [Matrix.charpoly_degree_eq_dim]; simp
      · rw [(Matrix.charpoly_monic S).leadingCoeff]; norm_num
    obtain ⟨T0, hT0⟩ := (hp.eventually (Filter.eventually_gt_atTop 0)).exists_forall_of_atTop
    have hT : 0 < S.charpoly.eval (max T0 lam) := hT0 _ (le_max_left _ _)
    have hcont : ContinuousOn (fun x => S.charpoly.eval x) (Set.Icc lam (max T0 lam)) :=
      (Polynomial.continuous _).continuousOn
    have hivt := intermediate_value_Icc (le_max_right T0 lam) hcont
    have h0 : (0 : ℝ) ∈ Set.Icc (S.charpoly.eval lam) (S.charpoly.eval (max T0 lam)) :=
      ⟨by rw [hchar]; exact hdet, hT.le⟩
    obtain ⟨r, ⟨hr1, hr2⟩, hr⟩ := hivt h0
    have hrmem := hmemreal r (by rw [← hchar]; exact hr)
    have hle' := hle _ hrmem
    have hr0 : 0 ≤ r := hlam.le.trans hr1
    have h2 : ENNReal.ofReal lam ≤ (‖(r : ℂ)‖₊ : ENNReal) := by
      rw [← enorm_eq_nnnorm, ← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1
    exact absurd (lt_of_le_of_lt (h2.trans hle') hrad) (lt_irrefl _)
  · intro hdet
    have key : ∀ μ ∈ spectrum ℂ Sc, ‖μ‖ < lam := by
      intro μ hμ
      by_contra hcon
      push Not at hcon
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
        Matrix.eval_charpoly] at hμ
      obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hμ
      have heig : ∀ i, μ * v i = ∑ j, (S i j : ℂ) * v j := by
        intro i
        have := congrFun hv i
        simp [Matrix.mulVec, dotProduct, Matrix.scalar_apply, hSc] at this
        simp only [sub_mul, Finset.sum_sub_distrib, Matrix.diagonal_apply, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
        linear_combination this
      set a : Fin 3 → ℝ := fun i => ‖v i‖ with ha_def
      have ha : ∀ i, 0 ≤ a i := fun i => norm_nonneg _
      have hineq : ∀ i, ‖μ‖ * a i ≤ ∑ j, S i j * a j := by
        intro i
        calc ‖μ‖ * a i = ‖μ * v i‖ := by rw [norm_mul]
          _ = ‖∑ j, (S i j : ℂ) * v j‖ := by rw [heig]
          _ ≤ ∑ j, ‖(S i j : ℂ) * v j‖ := norm_sum_le _ _
          _ = ∑ j, S i j * a j := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hnn i j)]
      set M := lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - S with hM
      have hMa : ∀ i, (M *ᵥ a) i ≤ 0 := by
        intro i
        have : (M *ᵥ a) i = lam * a i - ∑ j, S i j * a j := by
          simp only [hM, Matrix.sub_mulVec, Pi.sub_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
            Pi.smul_apply, smul_eq_mul]
          rfl
        rw [this]
        have := hineq i
        nlinarith [mul_le_mul_of_nonneg_right hcon (ha i)]
      have hoff : ∀ i j, i ≠ j → M i j ≤ 0 := by
        intro i j hij
        simp [hM, hij, hnn i j]
      have hdg : ∀ i, 0 < M i i := by
        intro i
        simp [hM]
        linarith [hdiag i]
      have hzero := P2M_2f262096.adj_argument M hoff hdg hdet a ha hMa
      apply hv0
      ext i
      have := hzero i
      simpa [ha_def] using this
    have hfin := Matrix.finite_spectrum Sc
    by_cases hne : (spectrum ℂ Sc).Nonempty
    · obtain ⟨k0, hk0, hmax⟩ := Set.exists_max_image _ (fun k : ℂ => ‖k‖) hfin hne
      have hk0lt := key k0 hk0
      calc spectralRadius ℂ Sc ≤ ENNReal.ofReal ‖k0‖ := by
            apply iSup₂_le
            intro k hk
            rw [← enorm_eq_nnnorm, ← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hmax k hk)
        _ < ENNReal.ofReal lam := (ENNReal.ofReal_lt_ofReal_iff hlam).mpr hk0lt
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have : spectralRadius ℂ Sc = 0 := by
        simp [spectralRadius, hne]
      rw [this]
      exact ENNReal.ofReal_pos.mpr hlam
