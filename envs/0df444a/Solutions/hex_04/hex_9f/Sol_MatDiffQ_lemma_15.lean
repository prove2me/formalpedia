-- Prove2me | solution 1 for MatDiffQ.lemma_15
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:26:32.634644+00:00
-- url     : https://prove2.me/submissions/69a69768-6104-404b-96a8-018de98cf77a

import Mathlib
import Definitions.hex_68.hex_da.Def_MatDiffQ_Basic
import Definitions.hex_b3.hex_48.Def_MatDiffQ_TimeDep

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open scoped Matrix
open scoped Matrix.Norms.L2Operator
open MatDiffQ
open Set

section aux

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private noncomputable def entryL (i j : ι) : Matrix ι ι ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

private lemma entry_cont {f : ℝ → Matrix ι ι ℂ} {S : Set ℝ} (hf : ContinuousOn f S) (i j : ι) :
    ContinuousOn (fun s => f s i j) S :=
  (entryL i j).continuous.comp_continuousOn hf

private lemma mat_of_entries {Y : ℝ → Matrix ι ι ℂ} {Y' : Matrix ι ι ℂ} {s : Set ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivWithinAt (fun u => Y u i j) (Y' i j) s t) :
    HasDerivWithinAt Y Y' s t := by
  have hY : Y = fun u => ∑ i, ∑ j, (Y u i j) • Matrix.single i j (1 : ℂ) := by
    funext u
    conv_lhs => rw [Matrix.matrix_eq_sum_single (Y u)]
    congr 1; funext i; congr 1; funext j
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  have hY' : Y' = ∑ i, ∑ j, (Y' i j) • Matrix.single i j (1 : ℂ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single Y']
    congr 1; funext i; congr 1; funext j
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hY, hY']
  apply HasDerivWithinAt.fun_sum
  intro i _
  apply HasDerivWithinAt.fun_sum
  intro j _
  exact (h i j).smul_const _

private lemma matcont_of_entries {Y : ℝ → Matrix ι ι ℂ} {S : Set ℝ}
    (h : ∀ i j, ContinuousOn (fun u => Y u i j) S) : ContinuousOn Y S := by
  have hY : Y = fun u => ∑ i, ∑ j, (Y u i j) • Matrix.single i j (1 : ℂ) := by
    funext u
    conv_lhs => rw [Matrix.matrix_eq_sum_single (Y u)]
    congr 1; funext i; congr 1; funext j
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hY]
  apply continuousOn_finset_sum
  intro i _
  apply continuousOn_finset_sum
  intro j _
  exact (h i j).smul continuousOn_const

private lemma norm_one_le : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def, map_one]
  exact ContinuousLinearMap.norm_id_le

private lemma vnorm_eq (y : ι → ℂ) : vnorm y = ‖(EuclideanSpace.equiv ι ℂ).symm y‖ := by
  rw [EuclideanSpace.norm_eq, vnorm]
  rfl

private lemma vnorm_mulVec_le (P : Matrix ι ι ℂ) (y : ι → ℂ) : vnorm (P *ᵥ y) ≤ ‖P‖ * vnorm y := by
  rw [vnorm_eq, vnorm_eq]
  exact Matrix.l2_opNorm_mulVec P ((EuclideanSpace.equiv ι ℂ).symm y)

end aux

section trans

variable {ι : Type} [Fintype ι] [DecidableEq ι] (A : ℝ → Matrix ι ι ℂ) (T K : ℝ)
  (W : ℝ → ℝ → Matrix ι ι ℂ)

private lemma tderiv (hW : IsTransition A T W) {s u : ℝ} (hs : s ∈ Icc 0 T) (hu : u ∈ Icc 0 T) :
    HasDerivWithinAt (fun v => W v s) (W u s * A u) (Icc 0 T) u :=
  mat_of_entries ((hW s hs).2 u hu)

private lemma uniq_rmul (hK : ∀ u ∈ Icc 0 T, ‖A u‖ ≤ K) (F G : ℝ → Matrix ι ι ℂ)
    (hF : ∀ u ∈ Icc 0 T, HasDerivWithinAt F (F u * A u) (Icc 0 T) u)
    (hG : ∀ u ∈ Icc 0 T, HasDerivWithinAt G (G u * A u) (Icc 0 T) u)
    (r : ℝ) (hr : r ∈ Icc 0 T) (hFG : F r = G r) : ∀ t ∈ Icc 0 T, F t = G t := by
  have hlip : ∀ u ∈ Icc 0 T,
      LipschitzOnWith (Real.toNNReal K) (fun Z : Matrix ι ι ℂ => Z * A u) univ := by
    intro u hu
    apply LipschitzOnWith.of_dist_le_mul
    intro x _ y _
    rw [dist_eq_norm, dist_eq_norm, ← Matrix.sub_mul]
    calc ‖(x - y) * A u‖ ≤ ‖x - y‖ * ‖A u‖ := norm_mul_le _ _
      _ ≤ ‖x - y‖ * K := mul_le_mul_of_nonneg_left (hK u hu) (norm_nonneg _)
      _ ≤ (Real.toNNReal K : ℝ) * ‖x - y‖ := by
          rw [mul_comm]; gcongr; exact Real.le_coe_toNNReal K
  have hFc : ContinuousOn F (Icc 0 T) := fun u hu => (hF u hu).continuousWithinAt
  have hGc : ContinuousOn G (Icc 0 T) := fun u hu => (hG u hu).continuousWithinAt
  intro t ht
  rcases le_total r t with hrt | htr
  · have := ODE_solution_unique_of_mem_Icc_right (v := fun u Z => Z * A u) (s := fun _ => univ)
      (K := Real.toNNReal K) (f := F) (g := G) (a := r) (b := T)
      (fun u hu => hlip u ⟨hr.1.trans hu.1, hu.2.le⟩)
      (hFc.mono (Icc_subset_Icc hr.1 le_rfl))
      (fun u hu => (hF u ⟨hr.1.trans hu.1, hu.2.le⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Icc_mem_nhdsGE hu.2) (Icc_subset_Icc (hr.1.trans hu.1) le_rfl)))
      (fun _ _ => mem_univ _)
      (hGc.mono (Icc_subset_Icc hr.1 le_rfl))
      (fun u hu => (hG u ⟨hr.1.trans hu.1, hu.2.le⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Icc_mem_nhdsGE hu.2) (Icc_subset_Icc (hr.1.trans hu.1) le_rfl)))
      (fun _ _ => mem_univ _) hFG
    exact this ⟨hrt, ht.2⟩
  · have := ODE_solution_unique_of_mem_Icc_left (v := fun u Z => Z * A u) (s := fun _ => univ)
      (K := Real.toNNReal K) (f := F) (g := G) (a := 0) (b := r)
      (fun u hu => hlip u ⟨hu.1.le, hu.2.trans hr.2⟩)
      (hFc.mono (Icc_subset_Icc le_rfl hr.2))
      (fun u hu => (hF u ⟨hu.1.le, hu.2.trans hr.2⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Icc_mem_nhdsLE hu.1) (Icc_subset_Icc le_rfl (hu.2.trans hr.2))))
      (fun _ _ => mem_univ _)
      (hGc.mono (Icc_subset_Icc le_rfl hr.2))
      (fun u hu => (hG u ⟨hu.1.le, hu.2.trans hr.2⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Icc_mem_nhdsLE hu.1) (Icc_subset_Icc le_rfl (hu.2.trans hr.2))))
      (fun _ _ => mem_univ _) hFG
    exact this ⟨ht.1, htr⟩

private lemma tcomp (hW : IsTransition A T W) (hK : ∀ u ∈ Icc 0 T, ‖A u‖ ≤ K) {r s : ℝ}
    (hr : r ∈ Icc 0 T) (hs : s ∈ Icc 0 T) : ∀ t ∈ Icc 0 T, W t s = W r s * W t r := by
  apply uniq_rmul A T K hK (fun t => W t s) (fun t => W r s * W t r)
  · intro u hu; exact tderiv A T W hW hs hu
  · intro u hu
    have := (tderiv A T W hW hr hu).const_mul (W r s)
    rw [← Matrix.mul_assoc] at this
    exact this
  · exact hr
  · simp [(hW r hr).1]

private lemma tinv (hW : IsTransition A T W) (hK : ∀ u ∈ Icc 0 T, ‖A u‖ ≤ K) {r s : ℝ}
    (hr : r ∈ Icc 0 T) (hs : s ∈ Icc 0 T) : W r s * W s r = 1 := by
  have := tcomp A T K W hW hK hr hs s hs
  rw [(hW s hs).1] at this
  exact this.symm

/-- backward Grönwall: `‖W(s, r)‖ ≤ e^{K(r - s)}` for `0 ≤ s ≤ r ≤ T`. -/
private lemma tback (hW : IsTransition A T W) (hK : ∀ u ∈ Icc 0 T, ‖A u‖ ≤ K) (hK0 : 0 ≤ K)
    {r s : ℝ} (hs0 : 0 ≤ s) (hsr : s ≤ r) (hrT : r ≤ T) :
    ‖W s r‖ ≤ Real.exp (K * (r - s)) := by
  have hr : r ∈ Icc 0 T := ⟨hs0.trans hsr, hrT⟩
  set f : ℝ → Matrix ι ι ℂ := fun v => W (r - v) r with hf
  have hmaps : MapsTo (fun v : ℝ => r - v) (Icc 0 (r - s)) (Icc 0 T) := by
    intro v hv; exact ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hfd : ∀ v ∈ Icc 0 (r - s), HasDerivWithinAt f
      ((-1 : ℝ) • (W (r - v) r * A (r - v))) (Icc 0 (r - s)) v := by
    intro v hv
    have h1 := tderiv A T W hW hr (hmaps hv)
    have h2 : HasDerivWithinAt (fun v : ℝ => r - v) (-1) (Icc 0 (r - s)) v :=
      ((hasDerivAt_id v).const_sub r).hasDerivWithinAt
    exact h1.scomp v h2 hmaps
  have hfc : ContinuousOn f (Icc 0 (r - s)) := fun v hv => (hfd v hv).continuousWithinAt
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le (f := f)
    (f' := fun v => (-1 : ℝ) • (W (r - v) r * A (r - v))) (δ := 1) (K := K) (ε := 0)
    (a := 0) (b := r - s) hfc
    (fun v hv => (hfd v ⟨hv.1, hv.2.le⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE hv.2) (Icc_subset_Icc hv.1 le_rfl)))
    (by simp only [hf, sub_zero, (hW r hr).1]; exact norm_one_le)
    (by
      intro v hv
      rw [norm_smul, norm_neg, norm_one, one_mul, add_zero]
      calc ‖W (r - v) r * A (r - v)‖ ≤ ‖W (r - v) r‖ * ‖A (r - v)‖ := norm_mul_le _ _
        _ ≤ ‖W (r - v) r‖ * K := mul_le_mul_of_nonneg_left
            (hK _ (hmaps ⟨hv.1, hv.2.le⟩)) (norm_nonneg _)
        _ = K * ‖f v‖ := by rw [mul_comm])
    (r - s) ⟨by linarith, le_rfl⟩
  rw [gronwallBound_ε0, one_mul, sub_zero] at hg
  simpa [hf] using hg

/-- continuity of `s ↦ W(t, s)` -/
private lemma tcont2 (hW : IsTransition A T W) (hK : ∀ u ∈ Icc 0 T, ‖A u‖ ≤ K) (hT : 0 ≤ T)
    {t : ℝ} (ht : t ∈ Icc 0 T) : ContinuousOn (fun s => W t s) (Icc 0 T) := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have heq : ∀ s ∈ Icc 0 T, W t s = Ring.inverse (W s 0) * W t 0 := by
    intro s hs
    rw [tcomp A T K W hW hK h0 hs t ht]
    congr 1
    have h1 := tinv A T K W hW hK h0 hs
    have : (W s 0)⁻¹ = W 0 s := Matrix.inv_eq_left_inv h1
    rw [← this, Matrix.nonsing_inv_eq_ringInverse]
  have hc0 : ContinuousOn (fun s => W s 0) (Icc 0 T) :=
    fun u hu => (tderiv A T W hW h0 hu).continuousWithinAt
  have hci : ContinuousOn (fun s => Ring.inverse (W s 0)) (Icc 0 T) := by
    intro s hs
    let u : (Matrix ι ι ℂ)ˣ := ⟨W s 0, W 0 s, tinv A T K W hW hK hs h0, tinv A T K W hW hK h0 hs⟩
    have := NormedRing.inverse_continuousAt u
    exact ContinuousAt.comp_continuousWithinAt (f := fun s => W s 0) (x := s) this (hc0 s hs)
  exact (hci.mul continuousOn_const).congr heq

end trans


section l15

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma vnorm_mv_cont {F : ℝ → Matrix ι ι ℂ} {S : Set ℝ} (hF : ContinuousOn F S) (ϕ : ι → ℂ) :
    ContinuousOn (fun s => vnorm (F s *ᵥ ϕ) ^ 2) S := by
  have he : ∀ i, ContinuousOn (fun s => (F s *ᵥ ϕ) i) S := by
    intro i
    simp only [Matrix.mulVec, dotProduct]
    exact continuousOn_finset_sum _ (fun j _ => (entry_cont hF i j).mul continuousOn_const)
  unfold vnorm
  apply ContinuousOn.pow
  exact Real.continuous_sqrt.comp_continuousOn
    (continuousOn_finset_sum _ (fun i _ => (continuous_norm.comp_continuousOn (he i)).pow 2))

private lemma main15 (A : ℝ → Matrix ι ι ℂ) (a t : ℝ) (ha : 0 < a) (ht : 0 < t)
    (hAa : ∀ s ∈ Set.Icc 0 t, ‖A s‖ ≤ a) (W : ℝ → ℝ → Matrix ι ι ℂ)
    (hW : IsTransition A t W) (ϕ : ι → ℂ) :
    ∑ m ∈ Finset.range ⌈t * a⌉₊, vnorm (W t (((m + 1 : ℕ) : ℝ) * t / ⌈t * a⌉₊) *ᵥ ϕ) ^ 2 ≤
      Real.exp 2 * ((⌈t * a⌉₊ : ℝ) / t) * ∫ s in (0 : ℝ)..t, vnorm (W t s *ᵥ ϕ) ^ 2 := by
  set M := ⌈t * a⌉₊ with hM
  have hMpos : 0 < M := Nat.ceil_pos.mpr (by positivity)
  have hMR : (0 : ℝ) < M := by exact_mod_cast hMpos
  set hs := t / M with hhs
  have hspos : 0 < hs := div_pos ht hMR
  have hsa : hs * a ≤ 1 := by
    rw [hhs, div_mul_eq_mul_div, div_le_one hMR]
    exact Nat.le_ceil _
  have htmem : t ∈ Icc 0 t := ⟨ht.le, le_rfl⟩
  set g : ℝ → ℝ := fun s => vnorm (W t s *ᵥ ϕ) ^ 2 with hg
  have hgc : ContinuousOn g (Icc 0 t) := vnorm_mv_cont (tcont2 A t a W hW hAa ht.le htmem) ϕ
  have hMh : (M : ℝ) * hs = t := by rw [hhs]; field_simp
  -- pointwise comparison
  have hpt : ∀ m : ℕ, m < M → ∀ s ∈ Icc (hs * m) (hs * (m + 1)),
      vnorm (W t (hs * (m + 1)) *ᵥ ϕ) ^ 2 ≤ Real.exp 2 * g s := by
    intro m hm s hsI
    have hm1 : ((m : ℝ) + 1) ≤ M := by exact_mod_cast hm
    have hs0 : 0 ≤ s := le_trans (by positivity) hsI.1
    have hσt : hs * (m + 1) ≤ t := by rw [← hMh]; nlinarith
    have hsmem : s ∈ Icc 0 t := ⟨hs0, hsI.2.trans hσt⟩
    have hσmem : hs * (m + 1) ∈ Icc 0 t := ⟨hs0.trans hsI.2, hσt⟩
    have hcomp := tcomp A t a W hW hAa hsmem hσmem t htmem
    have h1 : vnorm (W t (hs * (m + 1)) *ᵥ ϕ) ≤ Real.exp 1 * vnorm (W t s *ᵥ ϕ) := by
      rw [hcomp, ← Matrix.mulVec_mulVec]
      refine (vnorm_mulVec_le _ _).trans ?_
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      refine (tback A t a W hW hAa ha.le hs0 hsI.2 hσt).trans (Real.exp_le_exp.mpr ?_)
      have : hs * (m + 1) - s ≤ hs := by nlinarith [hsI.1]
      calc a * (hs * (m + 1) - s) ≤ a * hs := mul_le_mul_of_nonneg_left this ha.le
        _ ≤ 1 := by linarith
    have h2 : 0 ≤ vnorm (W t (hs * (m + 1)) *ᵥ ϕ) := Real.sqrt_nonneg _
    calc vnorm (W t (hs * (m + 1)) *ᵥ ϕ) ^ 2 ≤ (Real.exp 1 * vnorm (W t s *ᵥ ϕ)) ^ 2 :=
          pow_le_pow_left₀ h2 h1 2
      _ = Real.exp 2 * g s := by
          rw [mul_pow, ← Real.exp_nat_mul]
          norm_num
          rfl
  have hsub : ∀ m : ℕ, m < M → Icc (hs * m) (hs * (m + 1)) ⊆ Icc 0 t := by
    intro m hm x hx
    have hm1 : ((m : ℝ) + 1) ≤ M := by exact_mod_cast hm
    exact ⟨le_trans (by positivity) hx.1, hx.2.trans (by rw [← hMh]; nlinarith)⟩
  have hint : ∀ m : ℕ, m < M → IntervalIntegrable g MeasureTheory.volume (hs * m) (hs * (m + 1)) := by
    intro m hm
    have hle : hs * m ≤ hs * (m + 1) := by nlinarith
    exact (hgc.mono (hsub m hm)).intervalIntegrable_of_Icc hle
  have hpiece : ∀ m : ℕ, m < M → hs * vnorm (W t (hs * (m + 1)) *ᵥ ϕ) ^ 2 ≤
      Real.exp 2 * ∫ s in (hs * m)..(hs * (m + 1)), g s := by
    intro m hm
    have hle : hs * m ≤ hs * (m + 1) := by nlinarith
    have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hle intervalIntegrable_const
      ((hint m hm).const_mul (Real.exp 2)) (fun s hsI => hpt m hm s hsI)
    rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at h
    calc hs * vnorm (W t (hs * (m + 1)) *ᵥ ϕ) ^ 2
        = (hs * (m + 1) - hs * m) * vnorm (W t (hs * (m + 1)) *ᵥ ϕ) ^ 2 := by ring
      _ ≤ Real.exp 2 * ∫ s in (hs * m)..(hs * (m + 1)), g s := h
  have hsum : ∑ m ∈ Finset.range M, ∫ s in (hs * m)..(hs * (m + 1)), g s
      = ∫ s in (0 : ℝ)..t, g s := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => hs * k)
      (n := M) (f := g) (μ := MeasureTheory.volume) (fun k hk => by
        have := hint k hk
        simpa using this)
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero] at h
    rw [h]
    congr 1
    rw [mul_comm]; exact hMh
  have htm : ∀ m : ℕ, (((m + 1 : ℕ) : ℝ) * t / M) = hs * (m + 1) := fun m => by
    rw [hhs]; push_cast; ring
  simp_rw [htm]
  have h1 : hs * ∑ m ∈ Finset.range M, vnorm (W t (hs * (m + 1)) *ᵥ ϕ) ^ 2 ≤
      Real.exp 2 * ∫ s in (0 : ℝ)..t, g s := by
    rw [Finset.mul_sum, ← hsum, Finset.mul_sum]
    exact Finset.sum_le_sum fun m hm => hpiece m (Finset.mem_range.1 hm)
  have hMt : (M : ℝ) / t = 1 / hs := by
    rw [hhs]
    field_simp
  rw [hMt]
  calc ∑ m ∈ Finset.range M, vnorm (W t (hs * (m + 1)) *ᵥ ϕ) ^ 2
      = (1 / hs) * (hs * ∑ m ∈ Finset.range M, vnorm (W t (hs * (m + 1)) *ᵥ ϕ) ^ 2) := by
        field_simp
    _ ≤ (1 / hs) * (Real.exp 2 * ∫ s in (0 : ℝ)..t, g s) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = Real.exp 2 * (1 / hs) * ∫ s in (0 : ℝ)..t, vnorm (W t s *ᵥ ϕ) ^ 2 := by ring

end l15

/-- **Lemma 15** (Norm of history states in the time-dependent setting; arXiv:2605.16195v1,
p. 30), **corrected: factor `e²M/t` in place of `a`**. Let `A` be continuous on `[0,t]` with
`‖A(s)‖ ≤ a` there, `t > 0`, `M = ⌈ta⌉`, `R ∈ ℕ`, `W_A` the transition matrix of `A` and
`N_A = R‖W_A(t,0)ϕ‖² + ∑_{m=R}^{R+M−1} ‖W_A(t,t_{m+1−R})ϕ‖²` (B19), `t_k = kt/M`. Then
`N_A ≤ R‖W_A(t,0)ϕ‖² + e² (M/t) ∫₀ᵗ ds ‖W_A(t,s)ϕ‖²` (the proof's own (B25)). -/
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (A : ℝ → Matrix ι ι ℂ) (a t : ℝ)
    (ha : 0 < a) (ht : 0 < t) (hA : MatContOn A (Set.Icc 0 t))
    (hAa : ∀ s ∈ Set.Icc 0 t, specNorm (A s) ≤ a) (R : ℕ) (W : ℝ → ℝ → Matrix ι ι ℂ)
    (hW : IsTransition A t W) (ϕ : ι → ℂ) :
    normHistT W t ⌈t * a⌉₊ R ϕ ≤
      R * vnorm (W t 0 *ᵥ ϕ) ^ 2 +
        Real.exp 2 * ((⌈t * a⌉₊ : ℝ) / t) * ∫ s in (0 : ℝ)..t, vnorm (W t s *ᵥ ϕ) ^ 2 := by
  unfold normHistT
  have := main15 A a t ha ht (fun s hs => hAa s hs) W hW ϕ
  linarith
