-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Advance50.P24.eigenbasisTightest
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:36:09.773388+00:00
-- url     : https://prove2.me/submissions/f2b9c7f5-43f0-4b90-bc63-eb241ea5a43b

import Definitions.hex_8b.hex_2d.Def_QAlgorithms_Papers_Independent_Advance50_P24

noncomputable section

open MeasureTheory Filter

open scoped BigOperators ENNReal Topology ComplexOrder Matrix.Norms.Elementwise

open QAlgorithms.Papers.Independent.Claimed50.P39 (g)

open QAlgorithms.Papers.Independent.Advance50.P24

open QAlgorithms.Papers.Independent.Dependency50.P16 (majorizedBy)

attribute [local instance] Classical.propDecidable Classical.decEq

lemma g_cont : Continuous g := by
  unfold g
  have h1 : Continuous (fun x : ℝ => x * Real.log x) := Real.continuous_mul_log
  have h2 : Continuous (fun x : ℝ => (x + 1) * Real.log (x + 1)) :=
    h1.comp (continuous_id.add continuous_const)
  exact h2.sub h1

lemma g_hasDeriv {y : ℝ} (hy : 0 < y) :
    HasDerivAt g (Real.log (y + 1) - Real.log y) y := by
  unfold g
  have h1 : HasDerivAt (fun x : ℝ => x + 1) 1 y := (hasDerivAt_id y).add_const 1
  have h2 := h1.mul (h1.log (by linarith))
  have h3 := (hasDerivAt_id y).mul ((hasDerivAt_id y).log hy.ne')
  refine (h2.sub h3).congr_deriv ?_
  have : y + 1 ≠ 0 := by linarith
  simp only [id]
  field_simp
  ring

lemma gd_hasDeriv {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y => Real.log (y + 1) - Real.log y) (1 / (y + 1) - 1 / y) y := by
  have h1 : HasDerivAt (fun x : ℝ => x + 1) 1 y := (hasDerivAt_id y).add_const 1
  have := (h1.log (by linarith)).sub ((hasDerivAt_id y).log hy.ne')
  exact this

lemma gd_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ Real.log (y + 1) - Real.log y := by
  have := Real.log_le_log hy (by linarith : y ≤ y + 1)
  linarith

lemma gdd_mono {p q : ℝ} (hq : 0 < q) (hqp : q ≤ p) :
    1 / (q + 1) - 1 / q ≤ 1 / (p + 1) - 1 / p := by
  have hp : 0 < p := lt_of_lt_of_le hq hqp
  have e1 : 1 / (p + 1) - 1 / p = -(1 / (p * (p + 1))) := by
    field_simp; ring
  have e2 : 1 / (q + 1) - 1 / q = -(1 / (q * (q + 1))) := by
    field_simp; ring
  rw [e1, e2, neg_le_neg_iff]
  apply one_div_le_one_div_of_le (by positivity)
  exact mul_le_mul hqp (by linarith) (by linarith) hp.le

/-- the function `η ↦ g(η x) - g((1-η) x)` -/
noncomputable def hfun (x η : ℝ) : ℝ := g (η * x) - g ((1 - η) * x)

lemma hfun_deriv {x η : ℝ} (hx : 0 < x) (h0 : 0 < η) (h1 : η < 1) :
    HasDerivAt (hfun x)
      ((Real.log (η * x + 1) - Real.log (η * x)) * x
        + (Real.log ((1 - η) * x + 1) - Real.log ((1 - η) * x)) * x) η := by
  have A := (g_hasDeriv (by positivity : 0 < η * x)).comp η ((hasDerivAt_id η).mul_const x)
  have B := (g_hasDeriv (by nlinarith : 0 < (1 - η) * x)).comp η
    (((hasDerivAt_const η (1:ℝ)).sub (hasDerivAt_id η)).mul_const x)
  refine (A.sub B).congr_deriv ?_
  simp

lemma hfun_deriv2 {x η : ℝ} (hx : 0 < x) (h0 : 0 < η) (h1 : η < 1) :
    HasDerivAt (fun η => (Real.log (η * x + 1) - Real.log (η * x)) * x
        + (Real.log ((1 - η) * x + 1) - Real.log ((1 - η) * x)) * x)
      ((1 / (η * x + 1) - 1 / (η * x)) * x * x
        - (1 / ((1 - η) * x + 1) - 1 / ((1 - η) * x)) * x * x) η := by
  have A := (gd_hasDeriv (by positivity : 0 < η * x)).comp η ((hasDerivAt_id η).mul_const x)
  have B := (gd_hasDeriv (by nlinarith : 0 < (1 - η) * x)).comp η
    (((hasDerivAt_const η (1:ℝ)).sub (hasDerivAt_id η)).mul_const x)
  refine ((A.mul_const x).add (B.mul_const x)).congr_deriv ?_
  simp
  ring

lemma hfun_convex {x : ℝ} (hx : 0 < x) : ConvexOn ℝ (Set.Icc (1/2 : ℝ) 1) (hfun x) := by
  have hint : interior (Set.Icc (1/2 : ℝ) 1) = Set.Ioo (1/2) 1 := interior_Icc
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
  · exact ((g_cont.comp (continuous_id.mul continuous_const)).sub
      (g_cont.comp ((continuous_const.sub continuous_id).mul continuous_const))).continuousOn
  · intro η hη
    rw [hint] at hη ⊢
    exact (hfun_deriv hx (by linarith [hη.1]) hη.2).hasDerivWithinAt
  · intro η hη
    rw [hint] at hη ⊢
    exact (hfun_deriv2 hx (by linarith [hη.1]) hη.2).hasDerivWithinAt
  · intro η hη
    rw [hint] at hη
    obtain ⟨h0, h1⟩ := hη
    have hq : 0 < (1 - η) * x := by nlinarith
    have hqp : (1 - η) * x ≤ η * x := by nlinarith
    have := gdd_mono hq hqp
    have : 0 ≤ ((1 / (η * x + 1) - 1 / (η * x)) - (1 / ((1 - η) * x + 1) - 1 / ((1 - η) * x))) * (x * x) :=
      mul_nonneg (by linarith) (by positivity)
    linarith

lemma hfun_mono {x : ℝ} (hx : 0 < x) : MonotoneOn (hfun x) (Set.Icc (1/2 : ℝ) 1) := by
  have hint : interior (Set.Icc (1/2 : ℝ) 1) = Set.Ioo (1/2) 1 := interior_Icc
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact ((g_cont.comp (continuous_id.mul continuous_const)).sub
      (g_cont.comp ((continuous_const.sub continuous_id).mul continuous_const))).continuousOn
  · intro η hη
    rw [hint] at hη
    exact (hfun_deriv hx (by linarith [hη.1]) hη.2).differentiableAt.differentiableWithinAt
  · intro η hη
    rw [hint] at hη
    obtain ⟨h0, h1⟩ := hη
    rw [(hfun_deriv hx (by linarith) h1).deriv]
    have := gd_nonneg (by positivity : 0 < η * x)
    have := gd_nonneg (by nlinarith : 0 < (1 - η) * x)
    have := mul_nonneg (add_nonneg ‹0 ≤ Real.log (η * x + 1) - Real.log (η * x)› this) hx.le
    linarith

lemma lowerBound_eq {x η : ℝ} : lowerBound η x = hfun x (max η (1/2)) := by
  unfold lowerBound hfun
  split_ifs with h
  · rw [max_eq_left h.le]
  · rw [max_eq_right (not_lt.mp h)]
    norm_num

lemma lowerBound_convex {x : ℝ} (hx : 0 ≤ x) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun η => lowerBound η x) := by
  rcases hx.lt_or_eq with hx | hx
  · refine ⟨convex_Icc _ _, ?_⟩
    intro u hu v hv a b ha hb hab
    simp only [lowerBound_eq, smul_eq_mul]
    have mu : max u (1/2) ∈ Set.Icc (1/2 : ℝ) 1 := ⟨le_max_right _ _, max_le hu.2 (by norm_num)⟩
    have mv : max v (1/2) ∈ Set.Icc (1/2 : ℝ) 1 := ⟨le_max_right _ _, max_le hv.2 (by norm_num)⟩
    have mw : a * max u (1/2) + b * max v (1/2) ∈ Set.Icc (1/2 : ℝ) 1 :=
      (convex_Icc _ _) mu mv ha hb hab
    have hle : max (a * u + b * v) (1/2) ≤ a * max u (1/2) + b * max v (1/2) := by
      apply max_le
      · nlinarith [le_max_left u (1/2), le_max_left v (1/2)]
      · nlinarith [le_max_right u (1/2), le_max_right v (1/2)]
    have mz : max (a * u + b * v) (1/2) ∈ Set.Icc (1/2 : ℝ) 1 :=
      ⟨le_max_right _ _, hle.trans mw.2⟩
    exact ((hfun_mono hx) mz mw hle).trans ((hfun_convex hx).2 mu mv ha hb hab)
  · subst hx
    simp only [lowerBound, mul_zero, ite_self, sub_self]
    exact convexOn_const 0 (convex_Icc _ _)

lemma lowerBound_cont (c : ℝ) : Continuous (fun x => lowerBound c x) := by
  unfold lowerBound
  split_ifs
  · exact (g_cont.comp (continuous_const.mul continuous_id)).sub
      (g_cont.comp (continuous_const.mul continuous_id))
  · exact continuous_const

lemma budget_compact (m : ℕ) (N : ℝ) : IsCompact (photonBudgetAllocations m N) := by
  have hcl : IsClosed (photonBudgetAllocations m N) := by
    have : photonBudgetAllocations m N =
        (⋂ i, {a : Fin m → ℝ | 0 ≤ a i}) ∩ {a | ∑ i, a i = N} := by
      ext a; simp [photonBudgetAllocations]
    rw [this]
    refine IsClosed.inter (isClosed_iInter fun i => ?_) ?_
    · exact isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  refine (isCompact_Icc (a := fun _ : Fin m => (0:ℝ)) (b := fun _ => N)).of_isClosed_subset hcl ?_
  intro a ha
  refine ⟨fun i => ha.1 i, fun i => ?_⟩
  rw [← ha.2]
  exact Finset.single_le_sum (fun j _ => ha.1 j) (Finset.mem_univ i)

lemma budget_nonempty {m : ℕ} (hm : 0 < m) {N : ℝ} (hN : 0 ≤ N) :
    (photonBudgetAllocations m N).Nonempty := by
  refine ⟨fun _ => N / m, fun _ => by positivity, ?_⟩
  simp
  field_simp

lemma lower_attain {m : ℕ} (hm : 0 < m) {N : ℝ} (hN : 0 ≤ N) (eta : Fin m → ℝ) :
    ∃ a ∈ photonBudgetAllocations m N,
      parallelLower eta N = ∑ i, lowerBound (eta i) (a i) ∧
      ∀ b ∈ photonBudgetAllocations m N,
        ∑ i, lowerBound (eta i) (b i) ≤ parallelLower eta N := by
  have hc : Continuous (fun a : Fin m → ℝ => ∑ i, lowerBound (eta i) (a i)) :=
    continuous_finsetSum _ fun i _ => (lowerBound_cont (eta i)).comp (continuous_apply i)
  obtain ⟨a, ha, hmax⟩ := (budget_compact m N).exists_isMaxOn (budget_nonempty hm hN)
    hc.continuousOn
  have hG : IsGreatest {r | ∃ a ∈ photonBudgetAllocations m N, r = ∑ i, lowerBound (eta i) (a i)}
      (∑ i, lowerBound (eta i) (a i)) := by
    refine ⟨⟨a, ha, rfl⟩, ?_⟩
    rintro r ⟨b, hb, rfl⟩
    exact hmax hb
  have heq : parallelLower eta N = ∑ i, lowerBound (eta i) (a i) := hG.csSup_eq
  refine ⟨a, ha, heq, fun b hb => ?_⟩
  rw [heq]; exact hmax hb

lemma cube_convex (m : ℕ) : Convex ℝ (transmissivityCube m) := by
  intro x hx y hy a b ha hb hab i
  exact (convex_Icc (0:ℝ) 1) (hx i) (hy i) ha hb hab

lemma lower_convex {m : ℕ} (hm : 0 < m) {N : ℝ} (hN : 0 ≤ N) :
    ConvexOn ℝ (transmissivityCube m) (fun eta => parallelLower eta N) := by
  refine ⟨cube_convex m, ?_⟩
  intro x hx y hy s t hs ht hst
  obtain ⟨a, ha, heq, -⟩ := lower_attain hm hN (s • x + t • y)
  obtain ⟨-, -, -, hx'⟩ := lower_attain hm hN x
  obtain ⟨-, -, -, hy'⟩ := lower_attain hm hN y
  simp only [smul_eq_mul]
  rw [heq]
  calc ∑ i, lowerBound ((s • x + t • y) i) (a i)
      ≤ ∑ i, (s * lowerBound (x i) (a i) + t * lowerBound (y i) (a i)) := by
        apply Finset.sum_le_sum
        intro i _
        have := (lowerBound_convex (ha.1 i)).2 (hx i) (hy i) hs ht hst
        simpa using this
    _ = s * ∑ i, lowerBound (x i) (a i) + t * ∑ i, lowerBound (y i) (a i) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ s * parallelLower x N + t * parallelLower y N := by
        gcongr
        · exact hx' a ha
        · exact hy' a ha

lemma lower_perm {m : ℕ} (hm : 0 < m) {N : ℝ} (hN : 0 ≤ N) (y : Fin m → ℝ)
    (p : Equiv.Perm (Fin m)) : parallelLower (fun i => y (p i)) N ≤ parallelLower y N := by
  obtain ⟨a, ha, heq, -⟩ := lower_attain hm hN (fun i => y (p i))
  obtain ⟨-, -, -, hy'⟩ := lower_attain hm hN y
  rw [heq]
  have hb : (fun j => a (p.symm j)) ∈ photonBudgetAllocations m N := by
    refine ⟨fun j => ha.1 _, ?_⟩
    rw [← ha.2]
    exact Equiv.sum_comp p.symm a
  have := hy' _ hb
  refine le_trans (le_of_eq ?_) this
  rw [← Equiv.sum_comp p (fun j => lowerBound (y j) (a (p.symm j)))]
  simp

lemma lower_schur {m : ℕ} (hm : 0 < m) {N : ℝ} (hN : 0 ≤ N) (x y : Fin m → ℝ)
    (hy : y ∈ transmissivityCube m) (hxy : majorizedBy x y) :
    parallelLower x N ≤ parallelLower y N := by
  have hsub : {z | ∃ p : Equiv.Perm (Fin m), z = fun i => y (p i)} ⊆ transmissivityCube m := by
    rintro z ⟨p, rfl⟩ i
    exact hy (p i)
  obtain ⟨z, ⟨p, rfl⟩, hz⟩ := (lower_convex hm hN).exists_ge_of_mem_convexHull hsub hxy
  exact hz.trans (lower_perm hm hN y p)

open Matrix in
theorem solution {m : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin m) ℂ) (hpos : A.PosSemidef)
    (hcontract : (1 - A).PosSemidef) (N : ℝ) (hN : 0 ≤ N) :
    (∀ U : Matrix.unitaryGroup (Fin m) ℂ,
      parallelLower (unitaryBasisDiagonal A U) N ≤ parallelLower hpos.isHermitian.eigenvalues N) ∧
    parallelLower (unitaryBasisDiagonal A hpos.isHermitian.eigenvectorUnitary) N =
      parallelLower hpos.isHermitian.eigenvalues N := by
  set hA := hpos.isHermitian with hAdef
  set lam := hA.eigenvalues with hlam
  set V : Matrix (Fin m) (Fin m) ℂ := (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) with hVdef
  have hVu : V ∈ Matrix.unitaryGroup (Fin m) ℂ := hA.eigenvectorUnitary.2
  have hVV : star V * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hVu
  have hVV' : V * star V = 1 := Matrix.mem_unitaryGroup_iff.mp hVu
  have hD := hA.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at hD
  change star V * A * V = diagonal (RCLike.ofReal ∘ lam) at hD
  have hAeq : A = V * diagonal (RCLike.ofReal ∘ lam) * star V := by
    rw [← hD]
    rw [show V * (star V * A * V) * star V = (V * star V) * A * (V * star V) by
      simp only [Matrix.mul_assoc]]
    rw [hVV', Matrix.one_mul, Matrix.mul_one]
  -- eigenvalues lie in [0,1]
  have hlam_cube : lam ∈ transmissivityCube m := by
    intro j
    refine ⟨hpos.eigenvalues_nonneg j, ?_⟩
    have hP := hcontract.conjTranspose_mul_mul_same V
    have hjj := hP.diag_nonneg (i := j)
    have : Vᴴ * (1 - A) * V = 1 - diagonal (RCLike.ofReal ∘ lam) := by
      rw [← hD, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ← Matrix.star_eq_conjTranspose, hVV]
    rw [this] at hjj
    simp [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply] at hjj
    exact_mod_cast hjj
  refine ⟨fun U => ?_, ?_⟩
  · set W' : Matrix.unitaryGroup (Fin m) ℂ := star U * hA.eigenvectorUnitary with hW'
    set W : Matrix (Fin m) (Fin m) ℂ := (W' : Matrix (Fin m) (Fin m) ℂ) with hWdef
    have hWeq : W = star (U : Matrix (Fin m) (Fin m) ℂ) * V := by
      simp [hWdef, hW', hVdef]
    have hWW : W * star W = 1 := Matrix.mem_unitaryGroup_iff.mp W'.2
    have hWW' : star W * W = 1 := Matrix.mem_unitaryGroup_iff'.mp W'.2
    set B : Matrix (Fin m) (Fin m) ℝ := fun i j => Complex.normSq (W i j) with hB
    have hconj : (U : Matrix (Fin m) (Fin m) ℂ)ᴴ * A * (U : Matrix (Fin m) (Fin m) ℂ) =
        W * diagonal (RCLike.ofReal ∘ lam) * star W := by
      rw [hAeq, hWeq, star_mul, star_star, ← Matrix.star_eq_conjTranspose]
      simp only [Matrix.mul_assoc]
    have hd : unitaryBasisDiagonal A U = B *ᵥ lam := by
      funext i
      have e : unitaryBasisDiagonal A U i =
          (((U : Matrix (Fin m) (Fin m) ℂ)ᴴ * A * (U : Matrix (Fin m) (Fin m) ℂ)) i i).re := rfl
      rw [e, hconj, Matrix.mul_apply]
      simp only [Matrix.mul_diagonal,
        Matrix.star_apply, Matrix.mulVec, dotProduct, hB, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_right_comm, Complex.star_def, Complex.mul_conj]
      simp
    have hrow : ∀ i, ∑ j, B i j = 1 := by
      intro i
      have := congrArg (fun M => (M i i).re) hWW
      simp only [Matrix.mul_apply, Matrix.star_apply, Complex.re_sum, Matrix.one_apply_eq,
        Complex.one_re] at this
      rw [← this]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.star_def, Complex.mul_conj]
      simp [hB]
    have hcol : ∀ j, ∑ i, B i j = 1 := by
      intro j
      have := congrArg (fun M => (M j j).re) hWW'
      simp only [Matrix.mul_apply, Matrix.star_apply, Complex.re_sum, Matrix.one_apply_eq,
        Complex.one_re] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
      simp [hB]
    have hBnn : ∀ i j, 0 ≤ B i j := fun i j => Complex.normSq_nonneg _
    have hBds : B ∈ doublyStochastic ℝ (Fin m) :=
      mem_doublyStochastic_iff_sum.mpr ⟨hBnn, hrow, hcol⟩
    have hBds2 : B ∈ convexHull ℝ {x | ∃ σ : Equiv.Perm (Fin m), σ.permMatrix ℝ = x} := by
      have := doublyStochastic_eq_convexHull_permMatrix (R := ℝ) (n := Fin m)
      rw [← this]; exact hBds
    let f : Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] (Fin m → ℝ) :=
      { toFun := fun M => M *ᵥ lam
        map_add' := fun M N => Matrix.add_mulVec M N lam
        map_smul' := fun c M => Matrix.smul_mulVec c M lam }
    have hmaj : majorizedBy (unitaryBasisDiagonal A U) lam := by
      have h1 : f B ∈ f '' convexHull ℝ {x | ∃ σ : Equiv.Perm (Fin m), σ.permMatrix ℝ = x} :=
        ⟨B, hBds2, rfl⟩
      rw [LinearMap.image_convexHull] at h1
      rw [hd]
      refine convexHull_mono ?_ h1
      rintro _ ⟨_, ⟨σ, rfl⟩, rfl⟩
      exact ⟨σ, by simp [f, Matrix.permMatrix_mulVec]; rfl⟩
    exact lower_schur hm hN _ lam hlam_cube hmaj
  · congr 1
    funext i
    change ((Vᴴ * A * V) i i).re = lam i
    rw [← Matrix.star_eq_conjTranspose, hD]
    simp [Matrix.diagonal_apply]
