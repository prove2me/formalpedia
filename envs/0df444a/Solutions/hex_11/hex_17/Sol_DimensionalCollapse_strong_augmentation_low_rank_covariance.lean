-- Prove2me | solution 1 for DimensionalCollapse.strong_augmentation_low_rank_covariance
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:15:11.767134+00:00
-- url     : https://prove2.me/submissions/20e0bf3b-f1ac-49a8-8434-11d6bf7a4530

import Mathlib
import Definitions.hex_a4.hex_83.Def_DimensionalCollapse_Basic

open Matrix Filter Topology

namespace DimensionalCollapse

theorem _root_.solution {N n d : ℕ} (hN : 0 < N) (hnd : n ≤ d)
    (x : Fin N → Fin n → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) (hX : X.IsSymm)
    (hneg : ∃ μ : ℝ, μ < 0 ∧ ∃ v : Fin n → ℝ, v ≠ 0 ∧ X *ᵥ v = μ • v)
    (W : ℝ → Matrix (Fin d) (Fin n) ℝ)
    (hW : ∀ t, 0 ≤ t → ∀ a b,
      HasDerivWithinAt (fun s => W s a b) ((W t * X) a b) (Set.Ici 0) t) :
    Tendsto (fun t => minSingVal (embCov x (W t))) atTop (𝓝 0) := by
  classical
  have singularValues_last_mul_norm_le {E F : Type} [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
      [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (T : E →ₗ[ℝ] F) {n : ℕ}
      (hn : Module.finrank ℝ E = n) (hn0 : 0 < n) (v : E) :
      T.singularValues (n - 1) * ‖v‖ ≤ ‖T v‖ := by
    clear * - hn hn0 v T
    have hA : (LinearMap.adjoint T ∘ₗ T).IsSymmetric := T.isSymmetric_adjoint_comp_self
    set b := hA.eigenvectorBasis hn
    set lam := hA.eigenvalues hn
    have hsq : T.singularValues (n - 1) ^ 2 = lam ⟨n - 1, by omega⟩ :=
      T.sq_singularValues_of_lt hn (by omega)
    have hmin : ∀ i, lam ⟨n - 1, by omega⟩ ≤ lam i := fun i =>
      hA.eigenvalues_antitone hn (show i.val ≤ n - 1 by omega)
    have hAb : ∀ i, (LinearMap.adjoint T ∘ₗ T) (b i) = lam i • b i := by
      intro i
      exact hA.apply_eigenvectorBasis hn i
    have hnorm : ‖T v‖ ^ 2 = inner ℝ ((LinearMap.adjoint T ∘ₗ T) v) v := by
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
    have hexp : inner ℝ ((LinearMap.adjoint T ∘ₗ T) v) v = ∑ i, lam i * inner ℝ (b i) v ^ 2 := by
      rw [← b.sum_inner_mul_inner ((LinearMap.adjoint T ∘ₗ T) v) v]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hA v (b i), hAb i, inner_smul_right, real_inner_comm v (b i)]
      ring
    have hv : ‖v‖ ^ 2 = ∑ i, inner ℝ (b i) v ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner v v]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_comm v (b i)]
      ring
    have hsq_le : (T.singularValues (n - 1) * ‖v‖) ^ 2 ≤ ‖T v‖ ^ 2 := by
      rw [mul_pow, hsq, hv, hnorm, hexp, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (hmin i) (sq_nonneg _)
    exact (pow_le_pow_iff_left₀ (mul_nonneg (T.singularValues_nonneg _) (norm_nonneg _))
      (norm_nonneg _) two_ne_zero).mp hsq_le

  let B : Matrix (Fin n) (Fin N) ℝ := Matrix.of fun a i =>
    x i a - (N:ℝ)⁻¹ * ∑ j, x j a
  have centered (A : Matrix (Fin d) (Fin n) ℝ) (a : Fin d) (i : Fin N) :
      embed A x i a - (N:ℝ)⁻¹ * ∑ j, embed A x j a = (A * B) a i := by
    simp only [B, Matrix.mul_apply, Matrix.of_apply, embed, Matrix.mulVec, dotProduct,
      mul_sub, Finset.sum_sub_distrib, sub_right_inj]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [← Finset.mul_sum]
    ring
  have factor (A : Matrix (Fin d) (Fin n) ℝ) :
      embCov x A = (N:ℝ)⁻¹ • ((A * B) * (A * B)ᵀ) := by
    ext a b
    simp only [embCov, Matrix.of_apply, centered, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply]
  have rectangular (hd : n < d) (A : Matrix (Fin d) (Fin n) ℝ) :
      minSingVal (embCov x A) = 0 := by
    let D := (N:ℝ)⁻¹ • (B * (A * B)ᵀ)
    have fac : embCov x A = A * D := by
      rw [factor]
      simp only [D, Matrix.mul_smul, Matrix.mul_assoc]
    rw [fac, minSingVal, LinearMap.singularValues_eq_zero_iff_le_finrank_range]
    have hr : LinearMap.range (Matrix.toLpLin 2 2 (A * D)) ≤
        LinearMap.range (Matrix.toLpLin 2 2 A) := by
      rintro _ ⟨v,rfl⟩
      exact ⟨Matrix.toLpLin 2 2 D v, by simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]⟩
    have hle := Submodule.finrank_mono hr
    have hb := (Matrix.toLpLin 2 2 A).finrank_range_le
    rw [finrank_euclideanSpace_fin] at hb
    change Module.finrank ℝ (LinearMap.range (Matrix.toLpLin 2 2 (A * D))) ≤ d - 1
    omega
  rcases hnd.lt_or_eq with hd|hd
  · simpa only [rectangular hd] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0:ℝ)) atTop (𝓝 0))
  subst d
  obtain ⟨μ,hμ,v,hv,hXv⟩ := hneg
  have hderiv : ∀ t, 0 ≤ t → ∀ a,
      HasDerivWithinAt (fun s => (W s *ᵥ v) a) (μ * (W t *ᵥ v) a) (Set.Ici 0) t := by
    intro t ht a
    have h := HasDerivWithinAt.sum (u := Finset.univ) fun b _ => (hW t ht a b).mul_const (v b)
    have heq : (∑ b, (W t * X) a b * v b) = μ * (W t *ᵥ v) a := by
      have : ((W t * X) *ᵥ v) a = μ * (W t *ᵥ v) a := by
        rw [← Matrix.mulVec_mulVec, hXv, Matrix.mulVec_smul]; rfl
      rw [← this]; rfl
    rw [← heq]
    have hfun : (fun s => (W s *ᵥ v) a) = ∑ b, fun s => W s a b * v b := by
      funext s; simp [Matrix.mulVec, dotProduct, Finset.sum_apply]
    rw [hfun]; exact h
  have hconst : ∀ t, 0 ≤ t → ∀ a, (W t *ᵥ v) a = Real.exp (μ * t) * (W 0 *ᵥ v) a := by
    intro t ht a
    set g := fun s => Real.exp (-μ * s) * (W s *ᵥ v) a with hg_def
    have hg : ∀ s, 0 ≤ s → HasDerivWithinAt g 0 (Set.Ici 0) s := by
      intro s hs
      have h1 : HasDerivWithinAt (fun s => Real.exp (-μ * s)) (Real.exp (-μ * s) * (-μ))
          (Set.Ici 0) s := by
        have := ((hasDerivAt_id s).const_mul (-μ)).exp
        simp only [id, mul_one] at this
        exact this.hasDerivWithinAt
      have h2 := h1.mul (hderiv s hs a)
      have h0 : Real.exp (-μ * s) * (-μ) * (W s *ᵥ v) a +
          Real.exp (-μ * s) * (μ * (W s *ᵥ v) a) = 0 := by ring
      rw [h0] at h2
      exact h2
    have hc := constant_of_has_deriv_right_zero (a := 0) (b := t) (f := g)
      (fun s hs => (hg s hs.1).continuousWithinAt.mono Set.Icc_subset_Ici_self)
      (fun s hs => (hg s hs.1).mono (Set.Ici_subset_Ici.mpr hs.1)) t ⟨ht, le_rfl⟩
    simp only [hg_def, mul_zero, Real.exp_zero, one_mul] at hc
    have := congrArg (fun x => Real.exp (μ * t) * x) hc
    simp only [← mul_assoc, ← Real.exp_add] at this
    simpa using this
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; exact absurd (funext fun i => i.elim0) hv
    · exact h
  let E (w : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 w
  have lower (A : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) :
      minSingVal A * ‖E w‖ ≤ ‖E (A *ᵥ w)‖ := by
    have hh := singularValues_last_mul_norm_le (E := EuclideanSpace ℝ (Fin n))
      (F := EuclideanSpace ℝ (Fin n)) (n := n) (Matrix.toLpLin 2 2 A)
      finrank_euclideanSpace_fin hn0 (WithLp.toLp 2 w)
    simpa only [minSingVal, E, Matrix.toLpLin_apply, WithLp.ofLp_toLp] using hh
  have singular (A : Matrix (Fin n) (Fin n) ℝ) (h : A.det = 0) : minSingVal A = 0 := by
    obtain ⟨w,hw,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    have hle := lower A w
    rw [he] at hle
    have hp : 0 < ‖E w‖ := norm_pos_iff.mpr (fun e => hw (by simpa [E] using congrArg WithLp.ofLp e))
    have hz : E 0 = 0 := rfl
    rw [hz,norm_zero] at hle
    exact le_antisymm (nonpos_of_mul_nonpos_left hle hp) (LinearMap.singularValues_nonneg _ _)
  let S := (N:ℝ)⁻¹ • (B * Bᵀ)
  have fac (A : Matrix (Fin n) (Fin n) ℝ) : embCov x A = A * S * Aᵀ := by
    rw [factor]
    simp only [S, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.transpose_mul]
  by_cases hs : S.det = 0
  · have zero (t : ℝ) : minSingVal (embCov x (W t)) = 0 := singular _ (by simp [fac, Matrix.det_mul, hs])
    simpa only [zero] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0:ℝ)) atTop (𝓝 0))
  let y := S⁻¹ *ᵥ v
  have hSy : S *ᵥ y = v := by simp [y, Matrix.mulVec_mulVec, S.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hs)]
  have hb : Bᵀ *ᵥ y ≠ 0 := by
    intro h
    apply hv
    rw [← hSy]
    simp [S, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, h]
  have hc : 0 < v ⬝ᵥ y := by
    have he : v ⬝ᵥ y = (N:ℝ)⁻¹ * ((Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y)) := by
      rw [← hSy]
      simp only [S, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, smul_dotProduct, smul_eq_mul]
      congr 1
      rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec]
    rw [he]
    apply mul_pos (by positivity)
    simpa using (dotProduct_star_self_pos_iff.mpr hb)
  have bound (t : ℝ) : minSingVal (embCov x (W t)) ≤ ‖E (W t *ᵥ v)‖ ^ 2 / (v ⬝ᵥ y) := by
    by_cases hw : (W t).det = 0
    · rw [singular _ (by simp [fac, Matrix.det_mul, hw])]
      exact div_nonneg (sq_nonneg _) hc.le
    let u := ((W t)ᵀ)⁻¹ *ᵥ y
    have hu : (W t)ᵀ *ᵥ u = y := by
      simp [u, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (by simpa using hw : (W t)ᵀ.det ≠ 0))]
    have hCu : embCov x (W t) *ᵥ u = W t *ᵥ v := by
      rw [fac, ← Matrix.mulVec_mulVec, hu, ← Matrix.mulVec_mulVec, hSy]
    have hinner : inner ℝ (E (W t *ᵥ v)) (E u) = v ⬝ᵥ y := by
      simp only [E, EuclideanSpace.inner_toLp_toLp, star_trivial]
      rw [← Matrix.dotProduct_transpose_mulVec, hu]
    have hcs := real_inner_le_norm (E (W t *ᵥ v)) (E u)
    rw [hinner] at hcs
    have hl := lower (embCov x (W t)) u
    rw [hCu] at hl
    apply (le_div_iff₀ hc).mpr
    calc
      _ ≤ minSingVal (embCov x (W t)) * (‖E (W t *ᵥ v)‖ * ‖E u‖) :=
        mul_le_mul_of_nonneg_left hcs (LinearMap.singularValues_nonneg _ _)
      _ = (minSingVal (embCov x (W t)) * ‖E u‖) * ‖E (W t *ᵥ v)‖ := by ring
      _ ≤ _ := by simpa [pow_two] using mul_le_mul_of_nonneg_right hl (norm_nonneg (E (W t *ᵥ v)))
  have lim : Tendsto (fun t : ℝ => Real.exp (μ*t) * ‖E (W 0 *ᵥ v)‖) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hμ)).mul_const ‖E (W 0 *ᵥ v)‖
  have lim2 := (lim.pow 2).div_const (v ⬝ᵥ y)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div] at lim2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim2
  · exact Eventually.of_forall fun t => LinearMap.singularValues_nonneg _ _
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    have he : W t *ᵥ v = Real.exp (μ*t) • (W 0 *ᵥ v) := funext fun a => hconst t ht a
    simpa [he, E, WithLp.toLp_smul, norm_smul, abs_of_pos (Real.exp_pos _)] using bound t

end DimensionalCollapse
