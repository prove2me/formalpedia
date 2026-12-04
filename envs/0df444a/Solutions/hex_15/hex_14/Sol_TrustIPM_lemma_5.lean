-- Prove2me | solution 1 for TrustIPM.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T16:27:36.92019+00:00
-- url     : https://prove2.me/submissions/84714468-9b09-41c6-a634-d9b2abfbb2a4

import Mathlib
import Definitions.hex_07.hex_ad.Def_TrustIPM_barrier
import Theorems.hex_3d.hex_d4.Thm_TrustIPM_taylor_eq_4
import Theorems.hex_a4.hex_44.Thm_TrustIPM_lemma_4
open scoped InnerProductSpace RealInnerProductSpace

open TrustIPM

private lemma isOpen_feasibleSet {n m : ℕ} (a : Fin m → E n → ℝ)
    (hcont : ∀ i, Continuous (a i)) : IsOpen (feasibleSet a) := by
  have heq : feasibleSet a = ⋂ i : Fin m, (a i) ⁻¹' Set.Ioi 0 := by
    ext x; simp [feasibleSet]
  rw [heq]
  exact isOpen_iInter_of_finite (fun i => isOpen_Ioi.preimage (hcont i))

private lemma abs_le_norm2 {m : ℕ} (u : Fin m → ℝ) (i : Fin m) : |u i| ≤ norm2 u := by
  unfold norm2
  have h1 : |u i| = Real.sqrt ((u i) ^ 2) := (Real.sqrt_sq_eq_abs (u i)).symm
  rw [h1]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i))

private lemma hasFDerivAt_eval_fderiv {n : ℕ} (w : E n → ℝ) (hw : Differentiable ℝ (fderiv ℝ w))
    (x v : E n) :
    HasFDerivAt (fun z => fderiv ℝ w z v) ((fderiv ℝ (fderiv ℝ w) x).flip v) x := by
  simpa using (hw x).hasFDerivAt.clm_apply (hasFDerivAt_const v x)

private lemma hasFDerivAt_eval_snd_fderiv {n : ℕ} (w : E n → ℝ) (hw : ThriceDifferentiable w)
    (x v r : E n) :
    HasFDerivAt (fun z => fderiv ℝ (fderiv ℝ w) z v r)
      (((fderiv ℝ (fderiv ℝ (fderiv ℝ w)) x).flip v).flip r) x := by
  have h1 : HasFDerivAt (fun z => fderiv ℝ (fderiv ℝ w) z v)
      ((fderiv ℝ (fderiv ℝ (fderiv ℝ w)) x).flip v) x := by
    simpa using (hw.2.2 x).hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  simpa using h1.clm_apply (hasFDerivAt_const r x)

private lemma dir_derivs_up_to_2 {n : ℕ} (w : E n → ℝ) (hw : ThriceDifferentiable w) (x v : E n) :
    (∀ θ : ℝ, deriv (fun t : ℝ => w (x + t • v)) θ = fderiv ℝ w (x + θ • v) v) ∧
    (∀ θ : ℝ, iteratedDeriv 2 (fun t : ℝ => w (x + t • v)) θ =
        fderiv ℝ (fderiv ℝ w) (x + θ • v) v v) ∧
    (∀ k ≤ 2, Differentiable ℝ (iteratedDeriv k (fun t : ℝ => w (x + t • v)))) := by
  have hline : ∀ θ : ℝ, HasDerivAt (fun t : ℝ => x + t • v) v θ := fun θ => by
    simpa using (hasDerivAt_const θ x).fun_add ((hasDerivAt_id θ).smul_const v)
  have h1 : ∀ θ : ℝ, deriv (fun t : ℝ => w (x + t • v)) θ = fderiv ℝ w (x + θ • v) v := fun θ =>
    ((hw.1 (x + θ • v)).hasFDerivAt.comp_hasDerivAt θ (hline θ)).deriv
  have h2 : ∀ θ : ℝ, iteratedDeriv 2 (fun t : ℝ => w (x + t • v)) θ =
      fderiv ℝ (fderiv ℝ w) (x + θ • v) v v := by
    intro θ
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have heq : deriv (fun t : ℝ => w (x + t • v)) = fun t => fderiv ℝ w (x + t • v) v :=
      funext h1
    rw [heq]
    have hd := (hasFDerivAt_eval_fderiv w hw.2.1 (x + θ • v) v).comp_hasDerivAt θ (hline θ)
    simpa [Function.comp_def] using hd.deriv
  have hdiff : ∀ k ≤ 2, Differentiable ℝ (iteratedDeriv k (fun t : ℝ => w (x + t • v))) := by
    intro k hk θ
    interval_cases k
    · rw [iteratedDeriv_zero]
      exact ((hw.1 (x + θ • v)).hasFDerivAt.comp_hasDerivAt θ (hline θ)).differentiableAt
    · rw [iteratedDeriv_one]
      have heq : deriv (fun t : ℝ => w (x + t • v)) = fun t => fderiv ℝ w (x + t • v) v :=
        funext h1
      rw [heq]
      exact ((hasFDerivAt_eval_fderiv w hw.2.1 (x + θ • v) v).comp_hasDerivAt θ
        (hline θ)).differentiableAt
    · have heq : iteratedDeriv 2 (fun t : ℝ => w (x + t • v)) =
          fun t => fderiv ℝ (fderiv ℝ w) (x + t • v) v v := funext h2
      rw [heq]
      exact ((hasFDerivAt_eval_snd_fderiv w hw (x + θ • v) v v).comp_hasDerivAt θ
        (hline θ)).differentiableAt
  exact ⟨h1, h2, hdiff⟩

private lemma log_comp_diff_up_to_2 (g : ℝ → ℝ) (r : ℝ)
    (hpos : ∀ t ∈ Set.Icc 0 r, 0 < g t)
    (hdiff : ∀ k ≤ 2, Differentiable ℝ (iteratedDeriv k g)) :
    ∀ k ≤ 2, ∀ t ∈ Set.Icc 0 r, DifferentiableAt ℝ (iteratedDeriv k (fun s => Real.log (g s))) t := by
  have hopen : ∀ t ∈ Set.Icc 0 r, {s : ℝ | 0 < g s} ∈ nhds t := by
    intro t ht
    exact ((hdiff 0 (by omega)).continuous.continuousAt).eventually (Ioi_mem_nhds (hpos t ht))
  have hderiv1 : ∀ t ∈ Set.Icc 0 r,
      deriv (fun s => Real.log (g s)) =ᶠ[nhds t] fun s => deriv g s / g s := by
    intro t ht
    filter_upwards [hopen t ht] with s hs
    have hd : DifferentiableAt ℝ g s := by simpa [iteratedDeriv_zero] using (hdiff 0 (by omega)) s
    exact (hd.hasDerivAt.log (ne_of_gt hs)).deriv
  have hderiv2 : ∀ t ∈ Set.Icc 0 r,
      iteratedDeriv 2 (fun s => Real.log (g s)) =ᶠ[nhds t]
        fun s => (iteratedDeriv 2 g s * g s - deriv g s ^ 2) / g s ^ 2 := by
    intro t ht
    obtain ⟨U, hUsub, hUopen, htU⟩ := mem_nhds_iff.mp (hopen t ht)
    filter_upwards [hUopen.mem_nhds htU] with s hs
    have hgs : 0 < g s := hUsub hs
    have hev : deriv (fun u => Real.log (g u)) =ᶠ[nhds s] fun u => deriv g u / g u := by
      filter_upwards [hUopen.mem_nhds hs] with u hu
      have hd : DifferentiableAt ℝ g u := by simpa [iteratedDeriv_zero] using (hdiff 0 (by omega)) u
      exact (hd.hasDerivAt.log (ne_of_gt (hUsub hu))).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
    have hd0 : DifferentiableAt ℝ g s := by simpa [iteratedDeriv_zero] using (hdiff 0 (by omega)) s
    have hd1 : DifferentiableAt ℝ (deriv g) s := by
      simpa [iteratedDeriv_one] using (hdiff 1 (by omega)) s
    have hq : HasDerivAt (fun u => deriv g u / g u)
        ((deriv (deriv g) s * g s - deriv g s * deriv g s) / g s ^ 2) s :=
      hd1.hasDerivAt.div hd0.hasDerivAt (ne_of_gt hgs)
    rw [hq.deriv, iteratedDeriv_succ, iteratedDeriv_one]
    ring
  intro k hk t ht
  have hd0 : DifferentiableAt ℝ g t := by simpa [iteratedDeriv_zero] using (hdiff 0 (by omega)) t
  have hd1 : DifferentiableAt ℝ (deriv g) t := by
    simpa [iteratedDeriv_one] using (hdiff 1 (by omega)) t
  have hd2 : DifferentiableAt ℝ (iteratedDeriv 2 g) t := (hdiff 2 (by omega)) t
  have hgt : g t ≠ 0 := ne_of_gt (hpos t ht)
  interval_cases k
  · rw [iteratedDeriv_zero]
    exact hd0.log hgt
  · rw [iteratedDeriv_one]
    exact (hd1.div hd0 hgt).congr_of_eventuallyEq (hderiv1 t ht)
  · have hnum : DifferentiableAt ℝ (fun s => iteratedDeriv 2 g s * g s - deriv g s ^ 2) t :=
      (hd2.mul hd0).sub (hd1.pow 2)
    have hden : DifferentiableAt ℝ (fun s => g s ^ 2) t := hd0.pow 2
    exact (hnum.div hden (pow_ne_zero 2 hgt)).congr_of_eventuallyEq (hderiv2 t ht)

private lemma taylor2_of_third_deriv_bound (h : ℝ → ℝ) (r M : ℝ) (hr : 0 < r)
    (hdiff : ∀ k ≤ 2, ∀ t ∈ Set.Icc 0 r, DifferentiableAt ℝ (iteratedDeriv k h) t)
    (hbound : ∀ t ∈ Set.Ioo 0 r, |iteratedDeriv 3 h t| ≤ M) :
    |h 0 + r * deriv h 0 + r ^ 2 / 2 * iteratedDeriv 2 h 0 - h r| ≤ M * r ^ 3 / 6 := by
  have hd0 : ∀ t ∈ Set.Icc 0 r, DifferentiableAt ℝ h t := fun t ht => by
    simpa [iteratedDeriv_zero] using hdiff 0 (by omega) t ht
  have hd1 : ∀ t ∈ Set.Icc 0 r, DifferentiableAt ℝ (deriv h) t := fun t ht => by
    simpa [iteratedDeriv_one] using hdiff 1 (by omega) t ht
  have hd2 : ∀ t ∈ Set.Icc 0 r, DifferentiableAt ℝ (iteratedDeriv 2 h) t := fun t ht =>
    hdiff 2 (by omega) t ht
  have h2_bound : ∀ t ∈ Set.Icc 0 r, |iteratedDeriv 2 h t - iteratedDeriv 2 h 0| ≤ M * t := by
    intro t ht
    let R2 : ℝ → ℝ := fun s => iteratedDeriv 2 h s - iteratedDeriv 2 h 0
    let B2 : ℝ → ℝ := fun s => M * s
    have hR2d : ∀ s ∈ Set.Icc 0 t, HasDerivAt R2 (iteratedDeriv 3 h s) s := fun s hs => by
      have h3 : iteratedDeriv 3 h s = deriv (iteratedDeriv 2 h) s := by rw [iteratedDeriv_succ]
      rw [h3]
      have hsub := (hd2 s ((Set.Icc_subset_Icc_right ht.2) hs)).hasDerivAt.fun_sub
        (hasDerivAt_const s (iteratedDeriv 2 h 0))
      simpa [R2] using hsub
    have hB2d : ∀ s : ℝ, HasDerivAt B2 M s := fun s => by
      simpa [B2] using (hasDerivAt_id s).const_mul M
    have hm1 : MonotoneOn (fun s => B2 s - R2 s) (Set.Icc 0 t) := by
      have hd_on : ∀ s ∈ Set.Icc 0 t, HasDerivAt (fun u => B2 u - R2 u) (M - iteratedDeriv 3 h s) s :=
        fun s hs => (hB2d s).fun_sub (hR2d s hs)
      have hdiff_on : DifferentiableOn ℝ (fun u => B2 u - R2 u) (Set.Icc 0 t) :=
        fun s hs => (hd_on s hs).differentiableAt.differentiableWithinAt
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        hdiff_on.continuousOn (hdiff_on.mono interior_subset)
      intro s hs
      have hsIoo : s ∈ Set.Ioo 0 r := by
        rw [interior_Icc] at hs
        exact ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩
      rw [(hd_on s (interior_subset hs)).deriv]
      linarith [(abs_le.mp (hbound s hsIoo)).2]
    have hm2 : MonotoneOn (fun s => B2 s + R2 s) (Set.Icc 0 t) := by
      have hd_on : ∀ s ∈ Set.Icc 0 t, HasDerivAt (fun u => B2 u + R2 u) (M + iteratedDeriv 3 h s) s :=
        fun s hs => (hB2d s).fun_add (hR2d s hs)
      have hdiff_on : DifferentiableOn ℝ (fun u => B2 u + R2 u) (Set.Icc 0 t) :=
        fun s hs => (hd_on s hs).differentiableAt.differentiableWithinAt
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        hdiff_on.continuousOn (hdiff_on.mono interior_subset)
      intro s hs
      have hsIoo : s ∈ Set.Ioo 0 r := by
        rw [interior_Icc] at hs
        exact ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩
      rw [(hd_on s (interior_subset hs)).deriv]
      linarith [(abs_le.mp (hbound s hsIoo)).1]
    have ha := hm1 (Set.left_mem_Icc.mpr ht.1) (Set.right_mem_Icc.mpr ht.1) ht.1
    have hb := hm2 (Set.left_mem_Icc.mpr ht.1) (Set.right_mem_Icc.mpr ht.1) ht.1
    dsimp only [B2, R2] at ha hb
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h1_bound : ∀ t ∈ Set.Icc 0 r,
      |deriv h 0 + t * iteratedDeriv 2 h 0 - deriv h t| ≤ M * t ^ 2 / 2 := by
    intro t ht
    let R1 : ℝ → ℝ := fun s => deriv h 0 + s * iteratedDeriv 2 h 0 - deriv h s
    let B1 : ℝ → ℝ := fun s => M * (s ^ 2 / 2)
    have hR1d : ∀ s ∈ Set.Icc 0 t, HasDerivAt R1 (iteratedDeriv 2 h 0 - iteratedDeriv 2 h s) s := by
      intro s hs
      have h2 : iteratedDeriv 2 h s = deriv (deriv h) s := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hlin : HasDerivAt (fun u : ℝ => deriv h 0 + u * iteratedDeriv 2 h 0)
          (0 + 1 * iteratedDeriv 2 h 0) s :=
        (hasDerivAt_const s (deriv h 0)).fun_add ((hasDerivAt_id s).mul_const (iteratedDeriv 2 h 0))
      have hdh : HasDerivAt (deriv h) (iteratedDeriv 2 h s) s := by
        rw [h2]; exact (hd1 s ((Set.Icc_subset_Icc_right ht.2) hs)).hasDerivAt
      simpa [R1] using hlin.fun_sub hdh
    have hB1d : ∀ s : ℝ, HasDerivAt B1 (M * s) s := fun s => by
      have h0 : HasDerivAt (fun u : ℝ => M * (u ^ 2 / 2)) (M * (2 * s / 2)) s := by
        simpa using ((hasDerivAt_pow 2 s).div_const 2).const_mul M
      convert h0 using 1; ring
    have hm1 : MonotoneOn (fun s => B1 s - R1 s) (Set.Icc 0 t) := by
      have hd_on : ∀ s ∈ Set.Icc 0 t,
          HasDerivAt (fun u => B1 u - R1 u) (M * s - (iteratedDeriv 2 h 0 - iteratedDeriv 2 h s)) s :=
        fun s hs => (hB1d s).fun_sub (hR1d s hs)
      have hdiff_on : DifferentiableOn ℝ (fun u => B1 u - R1 u) (Set.Icc 0 t) :=
        fun s hs => (hd_on s hs).differentiableAt.differentiableWithinAt
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        hdiff_on.continuousOn (hdiff_on.mono interior_subset)
      intro s hs
      have hs' : s ∈ Set.Icc 0 r := (Set.Icc_subset_Icc_right ht.2) (interior_subset hs)
      rw [(hd_on s (interior_subset hs)).deriv]
      have hb := h2_bound s hs'
      rw [abs_sub_comm] at hb
      linarith [(abs_le.mp hb).2]
    have hm2 : MonotoneOn (fun s => B1 s + R1 s) (Set.Icc 0 t) := by
      have hd_on : ∀ s ∈ Set.Icc 0 t,
          HasDerivAt (fun u => B1 u + R1 u) (M * s + (iteratedDeriv 2 h 0 - iteratedDeriv 2 h s)) s :=
        fun s hs => (hB1d s).fun_add (hR1d s hs)
      have hdiff_on : DifferentiableOn ℝ (fun u => B1 u + R1 u) (Set.Icc 0 t) :=
        fun s hs => (hd_on s hs).differentiableAt.differentiableWithinAt
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        hdiff_on.continuousOn (hdiff_on.mono interior_subset)
      intro s hs
      have hs' : s ∈ Set.Icc 0 r := (Set.Icc_subset_Icc_right ht.2) (interior_subset hs)
      rw [(hd_on s (interior_subset hs)).deriv]
      have hb := h2_bound s hs'
      rw [abs_sub_comm] at hb
      linarith [(abs_le.mp hb).1]
    have ha := hm1 (Set.left_mem_Icc.mpr ht.1) (Set.right_mem_Icc.mpr ht.1) ht.1
    have hb := hm2 (Set.left_mem_Icc.mpr ht.1) (Set.right_mem_Icc.mpr ht.1) ht.1
    dsimp only [B1, R1] at ha hb
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let R0 : ℝ → ℝ := fun s => h 0 + s * deriv h 0 + s ^ 2 / 2 * iteratedDeriv 2 h 0 - h s
  let B0 : ℝ → ℝ := fun s => M * (s ^ 3 / 6)
  have hR0d : ∀ s ∈ Set.Icc 0 r,
      HasDerivAt R0 (deriv h 0 + s * iteratedDeriv 2 h 0 - deriv h s) s := by
    intro s hs
    have hlin : HasDerivAt (fun u : ℝ => h 0 + u * deriv h 0) (0 + 1 * deriv h 0) s :=
      (hasDerivAt_const s (h 0)).fun_add ((hasDerivAt_id s).mul_const (deriv h 0))
    have hq : HasDerivAt (fun u : ℝ => u ^ 2 / 2 * iteratedDeriv 2 h 0)
        (2 * s / 2 * iteratedDeriv 2 h 0) s := by
      simpa using ((hasDerivAt_pow 2 s).div_const 2).mul_const (iteratedDeriv 2 h 0)
    have hdh : HasDerivAt h (deriv h s) s := (hd0 s hs).hasDerivAt
    have hcomb : HasDerivAt R0 ((0 + 1 * deriv h 0 + 2 * s / 2 * iteratedDeriv 2 h 0) - deriv h s) s :=
      (hlin.fun_add hq).fun_sub hdh
    have hval : (0 + 1 * deriv h 0 + 2 * s / 2 * iteratedDeriv 2 h 0) - deriv h s =
        deriv h 0 + s * iteratedDeriv 2 h 0 - deriv h s := by ring
    rwa [hval] at hcomb
  have hB0d : ∀ s : ℝ, HasDerivAt B0 (M * s ^ 2 / 2) s := fun s => by
    have h0 : HasDerivAt (fun u : ℝ => M * (u ^ 3 / 6)) (M * (3 * s ^ 2 / 6)) s := by
      simpa using ((hasDerivAt_pow 3 s).div_const 6).const_mul M
    have hval : M * (3 * s ^ 2 / 6) = M * s ^ 2 / 2 := by ring
    rwa [hval] at h0
  have hm1 : MonotoneOn (fun s => B0 s - R0 s) (Set.Icc 0 r) := by
    have hd_on : ∀ s ∈ Set.Icc 0 r,
        HasDerivAt (fun u => B0 u - R0 u)
          (M * s ^ 2 / 2 - (deriv h 0 + s * iteratedDeriv 2 h 0 - deriv h s)) s :=
      fun s hs => (hB0d s).fun_sub (hR0d s hs)
    have hdiff_on : DifferentiableOn ℝ (fun u => B0 u - R0 u) (Set.Icc 0 r) :=
      fun s hs => (hd_on s hs).differentiableAt.differentiableWithinAt
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
      hdiff_on.continuousOn (hdiff_on.mono interior_subset)
    intro s hs
    have hs' : s ∈ Set.Icc 0 r := interior_subset hs
    rw [(hd_on s hs').deriv]
    linarith [(abs_le.mp (h1_bound s hs')).2]
  have hm2 : MonotoneOn (fun s => B0 s + R0 s) (Set.Icc 0 r) := by
    have hd_on : ∀ s ∈ Set.Icc 0 r,
        HasDerivAt (fun u => B0 u + R0 u)
          (M * s ^ 2 / 2 + (deriv h 0 + s * iteratedDeriv 2 h 0 - deriv h s)) s :=
      fun s hs => (hB0d s).fun_add (hR0d s hs)
    have hdiff_on : DifferentiableOn ℝ (fun u => B0 u + R0 u) (Set.Icc 0 r) :=
      fun s hs => (hd_on s hs).differentiableAt.differentiableWithinAt
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
      hdiff_on.continuousOn (hdiff_on.mono interior_subset)
    intro s hs
    have hs' : s ∈ Set.Icc 0 r := interior_subset hs
    rw [(hd_on s hs').deriv]
    linarith [(abs_le.mp (h1_bound s hs')).1]
  have ha := hm1 (Set.left_mem_Icc.mpr (le_of_lt hr)) (Set.right_mem_Icc.mpr (le_of_lt hr))
    (le_of_lt hr)
  have hb := hm2 (Set.left_mem_Icc.mpr (le_of_lt hr)) (Set.right_mem_Icc.mpr (le_of_lt hr))
    (le_of_lt hr)
  dsimp only [B0, R0] at ha hb
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma inner_gradient_eq_fderiv {n : ℕ} (w : E n → ℝ) (x v : E n) :
    ⟪gradient w x, v⟫_ℝ = fderiv ℝ w x v := by
  change (InnerProductSpace.toDual ℝ (E n) ((InnerProductSpace.toDual ℝ (E n)).symm (fderiv ℝ w x))) v = _
  rw [LinearIsometryEquiv.apply_symm_apply]

private lemma differentiable_gradient {n : ℕ} (w : E n → ℝ) (hw : Differentiable ℝ (fderiv ℝ w)) :
    Differentiable ℝ (gradient w) := by
  change Differentiable ℝ (fun x => (InnerProductSpace.toDual ℝ (E n)).symm (fderiv ℝ w x))
  exact (InnerProductSpace.toDual ℝ (E n)).symm.toContinuousLinearMap.differentiable.comp hw

private lemma model_barrier_dir_eq {n m : ℕ} (f : E n → ℝ) (a : Fin m → E n → ℝ) (μ : ℝ)
    (hf : ThriceDifferentiable f) (ha : ∀ i, ThriceDifferentiable (a i))
    (x v : E n) (hx : x ∈ feasibleSet a) (r : ℝ) :
    model f a μ x (r • v) =
      r * deriv (fun θ : ℝ => f (x + θ • v)) 0 +
        r ^ 2 / 2 * iteratedDeriv 2 (fun θ : ℝ => f (x + θ • v)) 0 -
      μ * ∑ i, (r * deriv (fun θ : ℝ => Real.log (a i (x + θ • v))) 0 +
        r ^ 2 / 2 * iteratedDeriv 2 (fun θ : ℝ => Real.log (a i (x + θ • v))) 0) := by
  have hopen : IsOpen (feasibleSet a) := isOpen_feasibleSet a (fun i => (ha i).1.continuous)
  have hgrad_ev : gradient (barrier f a μ) =ᶠ[nhds x]
      fun z => gradient f z - μ • ∑ i, (a i z)⁻¹ • gradient (a i) z := by
    filter_upwards [hopen.mem_nhds hx] with z hz
    have hsum : HasFDerivAt (fun w => ∑ i, Real.log (a i w))
        (∑ i, (a i z)⁻¹ • fderiv ℝ (a i) z) z :=
      HasFDerivAt.fun_sum (fun i _ => ((ha i).1 z).hasFDerivAt.log (ne_of_gt (hz i)))
    have hb : HasFDerivAt (barrier f a μ)
        (fderiv ℝ f z - μ • ∑ i, (a i z)⁻¹ • fderiv ℝ (a i) z) z := by
      unfold barrier
      exact (hf.1 z).hasFDerivAt.sub (hsum.const_mul μ)
    change (InnerProductSpace.toDual ℝ (E n)).symm (fderiv ℝ (barrier f a μ) z) = _
    rw [hb.fderiv, map_sub, map_smul, map_sum]
    congr 1; congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]; rfl
  have hbar_diff_nhds : ∀ᶠ z in nhds x, DifferentiableAt ℝ (barrier f a μ) z := by
    filter_upwards [hopen.mem_nhds hx] with z hz
    unfold barrier
    exact (hf.1 z).sub ((DifferentiableAt.fun_sum (fun i _ =>
      ((ha i).1 z).log (ne_of_gt (hz i)))).const_mul μ)
  have hgrad_diff_x : DifferentiableAt ℝ (gradient (barrier f a μ)) x := by
    have h1 : DifferentiableAt ℝ
        (fun z => gradient f z - μ • ∑ i, (a i z)⁻¹ • gradient (a i) z) x := by
      refine (differentiable_gradient f hf.2.1 x).sub ?_
      refine (DifferentiableAt.fun_sum (fun i _ => ?_)).const_smul μ
      exact (((ha i).1 x).inv (ne_of_gt (hx i))).smul (differentiable_gradient (a i) (ha i).2.1 x)
    exact h1.congr_of_eventuallyEq hgrad_ev
  let ψ : ℝ → ℝ := fun θ => barrier f a μ (x + θ • v)
  have hline : ∀ θ : ℝ, HasDerivAt (fun t : ℝ => x + t • v) v θ := fun θ => by
    simpa using (hasDerivAt_const θ x).fun_add ((hasDerivAt_id θ).smul_const v)
  have hline_cont : Continuous (fun t : ℝ => x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h0_nhds : ∀ᶠ θ in nhds (0 : ℝ), DifferentiableAt ℝ (barrier f a μ) (x + θ • v) := by
    have := hline_cont.continuousAt.eventually (by simpa using hbar_diff_nhds :
      ∀ᶠ z in nhds (x + (0 : ℝ) • v), DifferentiableAt ℝ (barrier f a μ) z)
    exact this
  have hψ1_ev : deriv ψ =ᶠ[nhds (0 : ℝ)] fun θ => ⟪v, gradient (barrier f a μ) (x + θ • v)⟫_ℝ := by
    filter_upwards [h0_nhds] with θ hθ
    have hd := hθ.hasFDerivAt.comp_hasDerivAt θ (hline θ)
    have hderiv : deriv ψ θ = fderiv ℝ (barrier f a μ) (x + θ • v) v := by
      simpa [ψ, Function.comp_def] using hd.deriv
    rw [hderiv, ← inner_gradient_eq_fderiv, real_inner_comm]
  have hψ1_0 : deriv ψ 0 = ⟪gradient (barrier f a μ) x, v⟫_ℝ := by
    have h := hψ1_ev.self_of_nhds
    simp only [zero_smul, add_zero] at h
    rwa [real_inner_comm] at h
  have hψ2_0 : iteratedDeriv 2 ψ 0 = ⟪hess (barrier f a μ) x v, v⟫_ℝ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hψ1_ev.deriv_eq]
    have hx0 : x + (0 : ℝ) • v = x := by simp
    have hfd : HasFDerivAt (fun z => ⟪v, gradient (barrier f a μ) z⟫_ℝ)
        ((innerSL ℝ v).comp (hess (barrier f a μ) x)) (x + (0 : ℝ) • v) := by
      rw [hx0]
      simpa [Function.comp_def, hess, innerSL_apply_apply] using
        (innerSL ℝ v).hasFDerivAt.comp x hgrad_diff_x.hasFDerivAt
    have hcomp := hfd.comp_hasDerivAt (0 : ℝ) (hline 0)
    have hderiv : deriv (fun θ : ℝ => ⟪v, gradient (barrier f a μ) (x + θ • v)⟫_ℝ) 0 =
        ⟪v, hess (barrier f a μ) x v⟫_ℝ := by
      simpa [Function.comp_def, hess, innerSL_apply_apply] using hcomp.deriv
    rw [hderiv, real_inner_comm]
  have hmodel : model f a μ x (r • v) = r * deriv ψ 0 + r ^ 2 / 2 * iteratedDeriv 2 ψ 0 := by
    unfold model trsModel
    rw [hψ1_0, hψ2_0, map_smul, inner_smul_left, inner_smul_right, inner_smul_right]
    simp only [conj_trivial]
    ring
  rw [hmodel]
  have hf_d := (dir_derivs_up_to_2 f hf x v).2.2
  have ha_d : ∀ i, ∀ k ≤ 2, Differentiable ℝ (iteratedDeriv k (fun θ : ℝ => a i (x + θ • v))) :=
    fun i => (dir_derivs_up_to_2 (a i) (ha i) x v).2.2
  have hlog_d : ∀ i, ∀ k ≤ 2,
      DifferentiableAt ℝ (iteratedDeriv k (fun θ : ℝ => Real.log (a i (x + θ • v)))) 0 := by
    intro i k hk
    have hpos0 : ∀ t ∈ Set.Icc (0 : ℝ) 0, 0 < a i (x + t • v) := by
      intro t ht
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      subst ht0; simpa using hx i
    exact log_comp_diff_up_to_2 (fun θ : ℝ => a i (x + θ • v)) 0 hpos0 (ha_d i) k hk 0
      (Set.left_mem_Icc.mpr le_rfl)
  have hlog_ev : ∀ i, ∀ᶠ θ in nhds (0 : ℝ),
      DifferentiableAt ℝ (fun t : ℝ => Real.log (a i (x + t • v))) θ := by
    intro i
    have hpos_ev : ∀ᶠ θ in nhds (0 : ℝ), 0 < a i (x + θ • v) :=
      ((ha i).1.continuous.comp hline_cont).continuousAt.eventually (Ioi_mem_nhds (by simpa using hx i))
    filter_upwards [hpos_ev] with θ hθ
    exact (((ha i).1 (x + θ • v)).comp θ (hline θ).differentiableAt).log (ne_of_gt hθ)
  have hψ_eq : ψ = fun θ : ℝ => f (x + θ • v) - μ * ∑ i, Real.log (a i (x + θ • v)) := rfl
  have hψ_d1_ev : deriv ψ =ᶠ[nhds (0 : ℝ)]
      fun θ : ℝ => deriv (fun t : ℝ => f (x + t • v)) θ -
        μ * ∑ i, deriv (fun t : ℝ => Real.log (a i (x + t • v))) θ := by
    have hall : ∀ᶠ θ in nhds (0 : ℝ), ∀ i,
        DifferentiableAt ℝ (fun t : ℝ => Real.log (a i (x + t • v))) θ :=
      Filter.eventually_all.mpr hlog_ev
    filter_upwards [hall] with θ hθ
    rw [hψ_eq]
    have h1 : HasDerivAt (fun t : ℝ => f (x + t • v)) (deriv (fun t : ℝ => f (x + t • v)) θ) θ :=
      (by simpa [iteratedDeriv_zero] using hf_d 0 (by omega) θ :
        DifferentiableAt ℝ (fun t : ℝ => f (x + t • v)) θ).hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => ∑ i, Real.log (a i (x + t • v)))
        (∑ i, deriv (fun t : ℝ => Real.log (a i (x + t • v))) θ) θ :=
      HasDerivAt.fun_sum (fun i _ => (hθ i).hasDerivAt)
    exact (h1.fun_sub (h2.const_mul μ)).deriv
  have hψ_d1 : deriv ψ 0 = deriv (fun t : ℝ => f (x + t • v)) 0 -
      μ * ∑ i, deriv (fun t : ℝ => Real.log (a i (x + t • v))) 0 := hψ_d1_ev.self_of_nhds
  have hψ_d2 : iteratedDeriv 2 ψ 0 = iteratedDeriv 2 (fun t : ℝ => f (x + t • v)) 0 -
      μ * ∑ i, iteratedDeriv 2 (fun t : ℝ => Real.log (a i (x + t • v))) 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hψ_d1_ev.deriv_eq]
    have h1 : HasDerivAt (deriv (fun t : ℝ => f (x + t • v)))
        (iteratedDeriv 2 (fun t : ℝ => f (x + t • v)) 0) 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (by simpa [iteratedDeriv_one] using hf_d 1 (by omega) 0 :
        DifferentiableAt ℝ (deriv (fun t : ℝ => f (x + t • v))) 0).hasDerivAt
    have h2 : HasDerivAt (fun θ : ℝ => ∑ i, deriv (fun t : ℝ => Real.log (a i (x + t • v))) θ)
        (∑ i, iteratedDeriv 2 (fun t : ℝ => Real.log (a i (x + t • v))) 0) 0 := by
      refine HasDerivAt.fun_sum (fun i _ => ?_)
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (by simpa [iteratedDeriv_one] using hlog_d i 1 (by omega) :
        DifferentiableAt ℝ (deriv (fun t : ℝ => Real.log (a i (x + t • v)))) 0).hasDerivAt
    exact (h1.fun_sub (h2.const_mul μ)).deriv
  rw [hψ_d1, hψ_d2]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem solution {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (f : E n → ℝ) (a : Fin m → E n → ℝ)
    (L₁ L₂ μ κ : ℝ) (x d : E n) (hA1 : Assumption1 f a L₁ L₂) (hμ : 0 < μ)
    (hx : x ∈ feasibleSet a) (hκ : 0 < κ) (hκ' : κ ≤ 1 / 4)
    (h8 : norm2 (scaledSlackDir a x d) + L₁ * ‖d‖ ^ 2 * norm2 (centralDual a μ x) / μ ≤ κ) :
    segment ℝ x (x + d) ⊆ feasibleSet a ∧
      |barrier f a μ x + model f a μ x d - barrier f a μ (x + d)| ≤
        L₂ / 6 * (1 + 2 * norm1 (centralDual a μ x)) * ‖d‖ ^ 3 +
          4 / 3 * L₁ * ‖d‖ ^ 2 * norm1 (centralDual a μ x) * κ + 5 / 3 * μ * κ ^ 3 := by
  have hnorm1_nn : 0 ≤ norm1 (centralDual a μ x) :=
    Finset.sum_nonneg (fun i _ => abs_nonneg _)
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨?_, ?_⟩
    · intro z hz
      rw [add_zero, segment_same, Set.mem_singleton_iff] at hz
      subst hz
      exact hx
    · simp only [add_zero, model, trsModel, map_zero, inner_zero_right,
        mul_zero, sub_self, abs_zero, norm_zero]
      positivity [hA1.1, hA1.2.1]
  · set r : ℝ := ‖d‖
    have hr : 0 < r := norm_pos_iff.mpr hd0
    set v : E n := r⁻¹ • d
    have hv_norm : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ (ne_of_gt hr), r]
    have hrv : r • v = d := by simp [v, smul_smul, mul_inv_cancel₀ (ne_of_gt hr)]
    let g : Fin m → ℝ → ℝ := fun i θ => a i (x + θ • v)
    let φ : ℝ → ℝ := fun θ => f (x + θ • v)
    let h : Fin m → ℝ → ℝ := fun i θ => Real.log (g i θ)
    have hg0_pos : ∀ i, 0 < g i 0 := fun i => by simpa [g] using hx i
    have hgd0 : ∀ i, r * deriv (g i) 0 = jac a x d i := by
      intro i
      rw [(dir_derivs_up_to_2 (a i) (hA1.2.2.2.1 i) x v).1 0]
      simp only [zero_smul, add_zero]
      rw [← smul_eq_mul, ← map_smul, hrv]
      rfl
    let β : Fin m → ℝ := fun i => |r * deriv (g i) 0| / g i 0 + L₁ * r ^ 2 / g i 0
    have hβ_pos : ∀ i, 0 < β i := by
      intro i
      have h1 : 0 ≤ |r * deriv (g i) 0| / g i 0 := div_nonneg (abs_nonneg _) (le_of_lt (hg0_pos i))
      have h2 : 0 < L₁ * r ^ 2 / g i 0 := by positivity [hA1.1, hg0_pos i]
      linarith
    have hβ_le_κ : ∀ i, β i ≤ κ := by
      intro i
      have ht1 : |r * deriv (g i) 0| / g i 0 ≤ norm2 (scaledSlackDir a x d) := by
        rw [hgd0 i]
        have heq : |jac a x d i| / g i 0 = |scaledSlackDir a x d i| := by
          simp only [scaledSlackDir, g, zero_smul, add_zero, abs_div, abs_of_pos (hx i)]
        rw [heq]
        exact abs_le_norm2 _ i
      have ht2 : L₁ * r ^ 2 / g i 0 ≤ L₁ * r ^ 2 * norm2 (centralDual a μ x) / μ := by
        have heq : L₁ * r ^ 2 / g i 0 = (L₁ * r ^ 2 / μ) * |centralDual a μ x i| := by
          simp only [centralDual, g, zero_smul, add_zero, abs_div, abs_of_pos hμ, abs_of_pos (hx i)]
          field_simp [ne_of_gt hμ, ne_of_gt (hx i)]
        have hrhs : L₁ * r ^ 2 * norm2 (centralDual a μ x) / μ =
            (L₁ * r ^ 2 / μ) * norm2 (centralDual a μ x) := by ring
        rw [heq, hrhs]
        exact mul_le_mul_of_nonneg_left (abs_le_norm2 (centralDual a μ x) i) (by positivity [hA1.1])
      linarith
    have hg_diff : ∀ i, ∀ k ≤ 2, Differentiable ℝ (iteratedDeriv k (g i)) :=
      fun i => (dir_derivs_up_to_2 (a i) (hA1.2.2.2.1 i) x v).2.2
    -- Part 1: show segment ℝ x (x + d) ⊆ feasibleSet a via supremum of feasible prefix
    have hfeas_line : ∀ s ∈ Set.Icc 0 r, x + s • v ∈ feasibleSet a := by
      let F : Set ℝ := {t ∈ Set.Icc 0 r | ∀ s ∈ Set.Icc 0 t, ∀ i, (3 / 5) * g i 0 ≤ g i s}
      have h0F : (0 : ℝ) ∈ F := by
        refine ⟨⟨le_rfl, le_of_lt hr⟩, ?_⟩
        intro s hs i
        have hs0 : s = 0 := le_antisymm hs.2 hs.1
        subst hs0
        linarith [hg0_pos i]
      have hBdd : BddAbove F := ⟨r, fun t ht => ht.1.2⟩
      set tstar : ℝ := sSup F
      have htstar_nn : 0 ≤ tstar := le_csSup hBdd h0F
      have htstar_le : tstar ≤ r := csSup_le ⟨0, h0F⟩ (fun t ht => ht.1.2)
      have htstar_F : tstar ∈ F := by
        refine ⟨⟨htstar_nn, htstar_le⟩, ?_⟩
        intro s hs i
        rcases eq_or_lt_of_le hs.2 with rfl | hslt
        · rcases eq_or_lt_of_le htstar_nn with h0 | hpos
          · rw [← h0]; linarith [hg0_pos i]
          · have hcont : ContinuousAt (g i) tstar :=
              (by simpa [iteratedDeriv_zero] using hg_diff i 0 (by omega) :
                Differentiable ℝ (g i)).continuous.continuousAt
            have htd : Filter.Tendsto (g i) (nhdsWithin tstar (Set.Iio tstar)) (nhds (g i tstar)) :=
              hcont.tendsto.mono_left nhdsWithin_le_nhds
            have hev : ∀ᶠ u in nhdsWithin tstar (Set.Iio tstar), (3 / 5) * g i 0 ≤ g i u := by
              filter_upwards [Ioo_mem_nhdsLT hpos] with u hu
              obtain ⟨t, htF, hut⟩ := exists_lt_of_lt_csSup ⟨0, h0F⟩ hu.2
              exact htF.2 u ⟨le_of_lt hu.1, le_of_lt hut⟩ i
            exact ge_of_tendsto htd hev
        · obtain ⟨t, htF, hst⟩ := exists_lt_of_lt_csSup ⟨0, h0F⟩ hslt
          exact htF.2 s ⟨hs.1, le_of_lt hst⟩ i
      have hfeas_tstar : ∀ s ∈ Set.Icc 0 tstar, x + s • v ∈ feasibleSet a := by
        intro s hs i
        have := htstar_F.2 s hs i
        linarith [hg0_pos i]
      have hgtstar_34 : ∀ i, (3 / 4) * g i 0 ≤ g i tstar := by
        intro i
        have hsub : Set.Icc 0 tstar ⊆ {θ | x + θ • v ∈ feasibleSet a} := hfeas_tstar
        have hlip1 : HasLipDerivOn 1 L₁ (g i) (Set.Icc 0 tstar) :=
          fun θ₁ θ₂ hle hIcc => (hA1.2.2.2.2.2.2 i).1 x hx v (le_of_eq hv_norm)
            θ₁ θ₂ hle (hIcc.trans hsub)
        have hlip2 : HasLipDerivOn 2 L₂ (g i) (Set.Icc 0 tstar) :=
          fun θ₁ θ₂ hle hIcc => (hA1.2.2.2.2.2.2 i).2 x hx v (le_of_eq hv_norm)
            θ₁ θ₂ hle (hIcc.trans hsub)
        have hcond : |tstar * deriv (g i) 0| / g i 0 + L₁ * tstar ^ 2 / g i 0 ≤ β i := by
          have ht1 : |tstar * deriv (g i) 0| ≤ |r * deriv (g i) 0| := by
            rw [abs_mul, abs_mul, abs_of_nonneg htstar_nn, abs_of_pos hr]
            exact mul_le_mul_of_nonneg_right htstar_le (abs_nonneg _)
          have ht2 : L₁ * tstar ^ 2 ≤ L₁ * r ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ htstar_nn htstar_le 2) (le_of_lt hA1.1)
          have h1 := div_le_div_of_nonneg_right ht1 (le_of_lt (hg0_pos i))
          have h2 := div_le_div_of_nonneg_right ht2 (le_of_lt (hg0_pos i))
          linarith
        have hlem := TrustIPM.lemma_4 (g i) L₁ L₂ tstar (β i) hA1.1 hA1.2.1 htstar_nn
          (fun k hk t _ => hg_diff i k hk t) hlip1 hlip2 (hg0_pos i) (hβ_pos i)
          (le_trans (hβ_le_κ i) hκ') hcond
        exact (le_div_iff₀ (hg0_pos i)).mp hlem.1.1
      have htstar_eq : tstar = r := by
        by_contra hne
        have hlt : tstar < r := lt_of_le_of_ne htstar_le hne
        have hnhds : {s : ℝ | ∀ i, (3 / 5) * g i 0 < g i s} ∈ nhds tstar := by
          have hall : ∀ᶠ s in nhds tstar, ∀ i, (3 / 5) * g i 0 < g i s := by
            refine Filter.eventually_all.mpr (fun i => ?_)
            have hcont : ContinuousAt (g i) tstar :=
              (by simpa [iteratedDeriv_zero] using hg_diff i 0 (by omega) :
                Differentiable ℝ (g i)).continuous.continuousAt
            have hstrict : (3 / 5) * g i 0 < g i tstar := by linarith [hgtstar_34 i, hg0_pos i]
            exact hcont.eventually (Ioi_mem_nhds hstrict)
          exact hall
        obtain ⟨δ, hδpos, hδball⟩ := Metric.mem_nhds_iff.mp hnhds
        set t' : ℝ := min r (tstar + δ / 2)
        have ht'_gt : tstar < t' := lt_min hlt (by linarith)
        have ht'_F : t' ∈ F := by
          refine ⟨⟨by linarith, min_le_left _ _⟩, ?_⟩
          intro s hs i
          rcases le_or_gt s tstar with hle | hgt
          · exact htstar_F.2 s ⟨hs.1, hle⟩ i
          · have hdist : dist s tstar < δ := by
              rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
              have : s ≤ tstar + δ / 2 := le_trans hs.2 (min_le_right _ _)
              linarith
            exact le_of_lt (hδball hdist i)
        have : t' ≤ tstar := le_csSup hBdd ht'_F
        linarith
      rw [← htstar_eq]
      exact hfeas_tstar
    have hseg : segment ℝ x (x + d) ⊆ feasibleSet a := by
      intro z hz
      obtain ⟨c₁, c₂, hc₁, hc₂, hsum, hcomb⟩ := hz
      have hz_eq : z = x + (c₂ * r) • v := by
        rw [← hcomb, ← hrv]
        have hc1_eq : c₁ = 1 - c₂ := by linarith
        rw [hc1_eq, sub_smul, one_smul, smul_add, smul_smul]
        abel
      rw [hz_eq]
      have hc2_le : c₂ ≤ 1 := by linarith
      exact hfeas_line (c₂ * r) ⟨mul_nonneg hc₂ (le_of_lt hr), by nlinarith⟩
    -- Part 2: Taylor error bound for the log barrier
    have hφ_tay : |φ 0 + r * deriv φ 0 + r ^ 2 / 2 * iteratedDeriv 2 φ 0 - φ r| ≤
        L₂ / 6 * r ^ 3 := by
      have hsub : Set.uIcc 0 r ⊆ {θ : ℝ | x + θ • v ∈ feasibleSet a} := by
        rw [Set.uIcc_of_le (le_of_lt hr)]; exact hfeas_line
      have hlip_φ : HasLipDerivOn 2 L₂ φ (Set.uIcc 0 r) :=
        fun θ₁ θ₂ hle hIcc => hA1.2.2.2.2.2.1 x hx v (le_of_eq hv_norm) θ₁ θ₂ hle (hIcc.trans hsub)
      have ht := TrustIPM.taylor_eq_4 φ 2 L₂ r hA1.2.1
        (dir_derivs_up_to_2 f hA1.2.2.1 x v).2.2 hlip_φ 0 (by omega)
      simp only [Nat.sub_zero, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
        one_mul, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
        iteratedDeriv_one, Nat.factorial_one, abs_of_pos hr] at ht
      have hfac2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
      have hfac3 : ((1 + 2 : ℕ).factorial : ℝ) = 6 := by norm_num
      rw [hfac2, hfac3] at ht
      have hlhs : φ 0 + r * deriv φ 0 + r ^ 2 * iteratedDeriv 2 φ 0 / 2 - φ r =
          φ 0 + r * deriv φ 0 + r ^ 2 / 2 * iteratedDeriv 2 φ 0 - φ r := by ring
      rw [hlhs] at ht
      linarith
    have hh_tay : ∀ i, |h i 0 + r * deriv (h i) 0 + r ^ 2 / 2 * iteratedDeriv 2 (h i) 0 - h i r| ≤
        (2 * L₂ * r ^ 3 + 8 * L₁ * r ^ 2 * β i) / (6 * g i 0) + 5 * β i ^ 3 / 6 := by
      intro i
      let Mi : ℝ := ((2 * L₂ * r ^ 3 + 8 * L₁ * r ^ 2 * β i) / g i 0 + 5 * β i ^ 3) / r ^ 3
      have hpos_i : ∀ t ∈ Set.Icc 0 r, 0 < g i t := fun t ht => hfeas_line t ht i
      have hh_diff : ∀ k ≤ 2, ∀ t ∈ Set.Icc 0 r, DifferentiableAt ℝ (iteratedDeriv k (h i)) t :=
        log_comp_diff_up_to_2 (g i) r hpos_i (hg_diff i)
      have hh_b3 : ∀ t ∈ Set.Ioo 0 r, |iteratedDeriv 3 (h i) t| ≤ Mi := by
        intro t ht
        set βt : ℝ := (t / r) * β i
        have htr_pos : 0 < t / r := div_pos ht.1 hr
        have htr_le : t / r ≤ 1 := (div_le_one hr).mpr (le_of_lt ht.2)
        have hβt_pos : 0 < βt := mul_pos htr_pos (hβ_pos i)
        have hβt_le : βt ≤ 1 / 4 := by
          have : βt ≤ β i := mul_le_of_le_one_left (le_of_lt (hβ_pos i)) htr_le
          linarith [hβ_le_κ i]
        have hsub : Set.Icc 0 t ⊆ {θ : ℝ | x + θ • v ∈ feasibleSet a} :=
          (Set.Icc_subset_Icc_right (le_of_lt ht.2)).trans hfeas_line
        have hlip1 : HasLipDerivOn 1 L₁ (g i) (Set.Icc 0 t) :=
          fun θ₁ θ₂ hle hIcc => (hA1.2.2.2.2.2.2 i).1 x hx v (le_of_eq hv_norm)
            θ₁ θ₂ hle (hIcc.trans hsub)
        have hlip2 : HasLipDerivOn 2 L₂ (g i) (Set.Icc 0 t) :=
          fun θ₁ θ₂ hle hIcc => (hA1.2.2.2.2.2.2 i).2 x hx v (le_of_eq hv_norm)
            θ₁ θ₂ hle (hIcc.trans hsub)
        have hcond : |t * deriv (g i) 0| / g i 0 + L₁ * t ^ 2 / g i 0 ≤ βt := by
          have ht1 : |t * deriv (g i) 0| / g i 0 = (t / r) * (|r * deriv (g i) 0| / g i 0) := by
            rw [abs_mul, abs_mul, abs_of_pos ht.1, abs_of_pos hr]
            field_simp [ne_of_gt hr, ne_of_gt (hg0_pos i)]
          have ht2 : L₁ * t ^ 2 / g i 0 ≤ (t / r) * (L₁ * r ^ 2 / g i 0) := by
            have heq : L₁ * t ^ 2 / g i 0 = (t / r) * (t / r) * (L₁ * r ^ 2 / g i 0) := by
              field_simp [ne_of_gt hr, ne_of_gt (hg0_pos i)]
            rw [heq]
            have h1 : (t / r) * (t / r) ≤ t / r := mul_le_of_le_one_right (le_of_lt htr_pos) htr_le
            exact mul_le_mul_of_nonneg_right h1 (by positivity [hA1.1, hg0_pos i])
          have hβt_eq : βt = (t / r) * (|r * deriv (g i) 0| / g i 0) +
              (t / r) * (L₁ * r ^ 2 / g i 0) := by simp only [βt, β]; ring
          linarith
        have hlem := TrustIPM.lemma_4 (g i) L₁ L₂ t βt hA1.1 hA1.2.1 (le_of_lt ht.1)
          (fun k hk s _ => hg_diff i k hk s) hlip1 hlip2 (hg0_pos i) hβt_pos hβt_le hcond
        have hrhs_eq : (2 * L₂ * t ^ 3 + 8 * L₁ * t ^ 2 * βt) / g i 0 + 5 * βt ^ 3 =
            t ^ 3 * Mi := by
          simp only [Mi, βt]
          field_simp [ne_of_gt hr, ne_of_gt (hg0_pos i)]
        have h3 := hlem.2
        rw [hrhs_eq] at h3
        exact le_of_mul_le_mul_left h3 (pow_pos ht.1 3)
      have htay := taylor2_of_third_deriv_bound (h i) r Mi hr hh_diff hh_b3
      have hM_eq : Mi * r ^ 3 / 6 =
          (2 * L₂ * r ^ 3 + 8 * L₁ * r ^ 2 * β i) / (6 * g i 0) + 5 * β i ^ 3 / 6 := by
        simp only [Mi]
        field_simp [ne_of_gt hr, ne_of_gt (hg0_pos i)]
      linarith
    -- Auxiliary sum of β_i^3 ≤ 2 κ^3
    have hβ_sq_sum : ∑ i : Fin m, β i ^ 2 ≤ 2 * κ ^ 2 := by
      have hterm : ∀ i, β i ^ 2 ≤ 2 * (scaledSlackDir a x d i ^ 2 +
          (L₁ * r ^ 2 / μ) ^ 2 * centralDual a μ x i ^ 2) := by
        intro i
        have hβ_eq : β i = |scaledSlackDir a x d i| + (L₁ * r ^ 2 / μ) * centralDual a μ x i := by
          simp only [β, hgd0 i, scaledSlackDir, centralDual, g, zero_smul, add_zero, abs_div,
            abs_of_pos (hx i)]
          field_simp [ne_of_gt hμ, ne_of_gt (hx i)]
        rw [hβ_eq]
        have hsq : |scaledSlackDir a x d i| ^ 2 = scaledSlackDir a x d i ^ 2 := sq_abs _
        nlinarith [sq_nonneg (|scaledSlackDir a x d i| - (L₁ * r ^ 2 / μ) * centralDual a μ x i)]
      have hsum1 : ∑ i : Fin m, β i ^ 2 ≤
          2 * (∑ i, scaledSlackDir a x d i ^ 2 +
            (L₁ * r ^ 2 / μ) ^ 2 * ∑ i, centralDual a μ x i ^ 2) := by
        calc ∑ i, β i ^ 2
            ≤ ∑ i, 2 * (scaledSlackDir a x d i ^ 2 +
                (L₁ * r ^ 2 / μ) ^ 2 * centralDual a μ x i ^ 2) :=
              Finset.sum_le_sum (fun i _ => hterm i)
          _ = 2 * (∑ i, scaledSlackDir a x d i ^ 2 +
                (L₁ * r ^ 2 / μ) ^ 2 * ∑ i, centralDual a μ x i ^ 2) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      have ha_sq : ∑ i, scaledSlackDir a x d i ^ 2 = norm2 (scaledSlackDir a x d) ^ 2 :=
        (Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))).symm
      have hb_sq : ∑ i, centralDual a μ x i ^ 2 = norm2 (centralDual a μ x) ^ 2 :=
        (Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))).symm
      rw [ha_sq, hb_sq] at hsum1
      have hA_nn : 0 ≤ norm2 (scaledSlackDir a x d) := Real.sqrt_nonneg _
      have hB_nn : 0 ≤ L₁ * r ^ 2 * norm2 (centralDual a μ x) / μ := by
        positivity [hA1.1, Real.sqrt_nonneg (∑ i, centralDual a μ x i ^ 2)]
      have hAB : (norm2 (scaledSlackDir a x d) + L₁ * r ^ 2 * norm2 (centralDual a μ x) / μ) ^ 2 ≤
          κ ^ 2 := pow_le_pow_left₀ (by linarith) h8 2
      have hB_eq : (L₁ * r ^ 2 / μ) ^ 2 * norm2 (centralDual a μ x) ^ 2 =
          (L₁ * r ^ 2 * norm2 (centralDual a μ x) / μ) ^ 2 := by ring
      rw [hB_eq] at hsum1
      nlinarith
    have hβ_cube_sum : ∑ i : Fin m, β i ^ 3 ≤ 2 * κ ^ 3 := by
      have h1 : ∑ i : Fin m, β i ^ 3 ≤ ∑ i, β i ^ 2 * κ := by
        apply Finset.sum_le_sum
        intro i _
        have : β i ^ 3 = β i ^ 2 * β i := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left (hβ_le_κ i) (sq_nonneg _)
      rw [← Finset.sum_mul] at h1
      have h2 : (∑ i : Fin m, β i ^ 2) * κ ≤ (2 * κ ^ 2) * κ :=
        mul_le_mul_of_nonneg_right hβ_sq_sum (le_of_lt hκ)
      linarith
    -- Combine into barrier model error
    refine ⟨hseg, ?_⟩
    have hdecomp : barrier f a μ x + model f a μ x d - barrier f a μ (x + d) =
        (φ 0 + r * deriv φ 0 + r ^ 2 / 2 * iteratedDeriv 2 φ 0 - φ r) -
        μ * ∑ i, (h i 0 + r * deriv (h i) 0 + r ^ 2 / 2 * iteratedDeriv 2 (h i) 0 - h i r) := by
      have hmod := model_barrier_dir_eq f a μ hA1.2.2.1 hA1.2.2.2.1 x v hx r
      rw [hrv] at hmod
      rw [hmod]
      unfold barrier
      have hxr : x + d = x + r • v := by rw [hrv]
      rw [hxr]
      simp only [φ, h, g, zero_smul, add_zero, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      ring
    rw [hdecomp]
    have htri : |(φ 0 + r * deriv φ 0 + r ^ 2 / 2 * iteratedDeriv 2 φ 0 - φ r) -
          μ * ∑ i, (h i 0 + r * deriv (h i) 0 + r ^ 2 / 2 * iteratedDeriv 2 (h i) 0 - h i r)| ≤
        |φ 0 + r * deriv φ 0 + r ^ 2 / 2 * iteratedDeriv 2 φ 0 - φ r| +
        μ * ∑ i, |h i 0 + r * deriv (h i) 0 + r ^ 2 / 2 * iteratedDeriv 2 (h i) 0 - h i r| := by
      have h1 := abs_sub
        (φ 0 + r * deriv φ 0 + r ^ 2 / 2 * iteratedDeriv 2 φ 0 - φ r)
        (μ * ∑ i, (h i 0 + r * deriv (h i) 0 + r ^ 2 / 2 * iteratedDeriv 2 (h i) 0 - h i r))
      rw [abs_mul, abs_of_pos hμ] at h1
      have h2 := Finset.abs_sum_le_sum_abs
        (fun i => h i 0 + r * deriv (h i) 0 + r ^ 2 / 2 * iteratedDeriv 2 (h i) 0 - h i r) Finset.univ
      nlinarith
    have hsum_h : μ * ∑ i, |h i 0 + r * deriv (h i) 0 + r ^ 2 / 2 * iteratedDeriv 2 (h i) 0 - h i r| ≤
        L₂ / 3 * norm1 (centralDual a μ x) * r ^ 3 +
          4 / 3 * L₁ * r ^ 2 * norm1 (centralDual a μ x) * κ + 5 / 3 * μ * κ ^ 3 := by
      have hs1 : μ * ∑ i, |h i 0 + r * deriv (h i) 0 + r ^ 2 / 2 * iteratedDeriv 2 (h i) 0 - h i r| ≤
          μ * ∑ i, ((2 * L₂ * r ^ 3 + 8 * L₁ * r ^ 2 * β i) / (6 * g i 0) + 5 * β i ^ 3 / 6) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hh_tay i)) (le_of_lt hμ)
      have hs2 : μ * ∑ i, ((2 * L₂ * r ^ 3 + 8 * L₁ * r ^ 2 * β i) / (6 * g i 0) + 5 * β i ^ 3 / 6) =
          ∑ i, (|centralDual a μ x i| * (L₂ / 3 * r ^ 3 + 4 / 3 * L₁ * r ^ 2 * β i) +
            5 / 6 * μ * β i ^ 3) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        have hyi : |centralDual a μ x i| = μ / g i 0 := by
          simp only [centralDual, g, zero_smul, add_zero, abs_div, abs_of_pos hμ, abs_of_pos (hx i)]
        rw [hyi]
        field_simp [ne_of_gt (hg0_pos i)]
        ring
      have hs3 : ∑ i, (|centralDual a μ x i| * (L₂ / 3 * r ^ 3 + 4 / 3 * L₁ * r ^ 2 * β i) +
            5 / 6 * μ * β i ^ 3) ≤
          ∑ i, (|centralDual a μ x i| * (L₂ / 3 * r ^ 3 + 4 / 3 * L₁ * r ^ 2 * κ) +
            5 / 6 * μ * β i ^ 3) := by
        apply Finset.sum_le_sum
        intro i _
        gcongr
        · positivity [hA1.1]
        · exact hβ_le_κ i
      have hs4 : ∑ i, (|centralDual a μ x i| * (L₂ / 3 * r ^ 3 + 4 / 3 * L₁ * r ^ 2 * κ) +
            5 / 6 * μ * β i ^ 3) =
          norm1 (centralDual a μ x) * (L₂ / 3 * r ^ 3 + 4 / 3 * L₁ * r ^ 2 * κ) +
            5 / 6 * μ * ∑ i, β i ^ 3 := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        rfl
      nlinarith
    linarith
