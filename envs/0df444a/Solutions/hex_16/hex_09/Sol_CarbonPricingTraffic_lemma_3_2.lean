-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:54:40.143379+00:00
-- url     : https://prove2.me/submissions/6e1b667d-24bc-462d-be00-e85874be1288

import Mathlib
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

namespace CarbonPricingTraffic.L32

variable {N : Inst}

def orth (N : Inst) : Set N.Flow := {z : N.Flow | ∀ ip, 0 ≤ z ip}

theorem smul_mem {x : N.Flow} (hx : x ∈ orth N) {s : ℝ} (hs : 0 ≤ s) : s • x ∈ orth N :=
  fun ip => by simp only [Pi.smul_apply, smul_eq_mul]; exact mul_nonneg hs (hx ip)

/-- The linear functional `v ↦ ∑ w_ip v_ip`. -/
noncomputable def Lw (w : N.Flow) : N.Flow →L[ℝ] ℝ :=
  ∑ ip, w ip • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : N.Path => ℝ) ip

theorem Lw_apply (w v : N.Flow) : Lw w v = ∑ ip, w ip * v ip := by
  simp [Lw, ContinuousLinearMap.sum_apply]

variable (c : N.Flow → N.Flow) (Jc : N.Flow → N.Flow →L[ℝ] N.Flow)

theorem cont_J (hcont : ContinuousOn Jc (orth N)) (x : N.Flow) (hx : x ∈ orth N) (w v : N.Flow) :
    ContinuousOn (fun s : ℝ => ∑ ip, w ip * Jc (s • x) v ip) (Set.Icc 0 1) := by
  have h1 : ContinuousOn (fun s : ℝ => Jc (s • x)) (Set.Icc 0 1) :=
    hcont.comp (continuous_id.smul continuous_const).continuousOn (fun s hs => smul_mem hx hs.1)
  have h2 : ContinuousOn (fun s : ℝ => Lw w (Jc (s • x) v)) (Set.Icc 0 1) :=
    (Lw w).continuous.comp_continuousOn (h1.clm_apply continuousOn_const)
  refine h2.congr fun s _ => ?_
  simp only [Lw_apply]

theorem ftc (hderiv : ∀ x ∈ orth N, HasFDerivWithinAt c (Jc x) (orth N) x)
    (hcont : ContinuousOn Jc (orth N)) (x : N.Flow) (hx : x ∈ orth N) (w : N.Flow) :
    ∑ ip, w ip * c x ip - ∑ ip, w ip * c 0 ip =
      ∫ s in (0 : ℝ)..1, ∑ ip, w ip * Jc (s • x) x ip := by
  have hc : ContinuousOn c (orth N) := fun z hz => (hderiv z hz).continuousWithinAt
  have hφc : ContinuousOn (fun s : ℝ => Lw w (c (s • x))) (Set.Icc 0 1) :=
    (Lw w).continuous.comp_continuousOn
      (hc.comp (continuous_id.smul continuous_const).continuousOn (fun s hs => smul_mem hx hs.1))
  have key := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (zero_le_one' ℝ) hφc
    (f' := fun s => Lw w (Jc (s • x) x)) (fun s hs => by
      have h1 : HasFDerivWithinAt c (Jc (s • x)) (orth N) (s • x) :=
        hderiv _ (smul_mem hx hs.1.le)
      have h2 : HasDerivWithinAt (fun t : ℝ => t • x) x (Set.Ici 0) s := by
        simpa using ((hasDerivAt_id s).smul_const x).hasDerivWithinAt
      have h3 := h1.comp_hasDerivWithinAt s h2 (fun t ht => smul_mem hx ht)
      have h4 := (Lw w).hasFDerivAt.comp_hasDerivWithinAt s h3
      exact h4.mono (fun t ht => le_of_lt (lt_trans hs.1 ht)))
    (by
      have := cont_J Jc hcont x hx w x
      refine (this.congr fun s _ => ?_).intervalIntegrable_of_Icc (zero_le_one' ℝ)
      simp only [Lw_apply])
  simp only [Lw_apply, one_smul, zero_smul] at key
  rw [key]

theorem amgm (L P R γ θ κ : ℝ) (hP : 0 ≤ P) (hR : 0 ≤ R) (hθ : 0 < θ) (hκ : 0 < κ)
    (h4 : γ ^ 2 ≤ 4 * θ * κ) (hL : L ^ 2 ≤ γ ^ 2 * P * R) : L ≤ θ * P + κ * R := by
  have hM : 0 ≤ θ * P + κ * R := by positivity
  have hPR : 0 ≤ P * R := mul_nonneg hP hR
  have h1 : γ ^ 2 * P * R ≤ 4 * θ * κ * (P * R) := by
    have := mul_le_mul_of_nonneg_right h4 hPR; linarith
  have h2 : 4 * θ * κ * (P * R) ≤ (θ * P + κ * R) ^ 2 := by nlinarith [sq_nonneg (θ * P - κ * R)]
  by_contra hc
  push Not at hc
  nlinarith

theorem smooth_core (hderiv : ∀ x ∈ orth N, HasFDerivWithinAt c (Jc x) (orth N) x)
    (hcont : ContinuousOn Jc (orth N))
    (hnonneg : ∀ x ∈ orth N, ∀ ip, 0 ≤ c x ip)
    (hpsd : ∀ x ∈ orth N, ∀ v : N.Flow, 0 ≤ ∑ ip, v ip * Jc x v ip)
    (A γ : ℝ)
    (hnonlin : ∀ x ∈ orth N, ∀ y ∈ orth N, ∀ v : N.Flow,
      ∑ ip, v ip * Jc x v ip ≤ A * ∑ ip, v ip * Jc y v ip)
    (hasym : ∀ x ∈ orth N, ∀ u v : N.Flow,
      (∑ ip, u ip * Jc x v ip) ^ 2 ≤
        γ ^ 2 * (∑ ip, u ip * Jc x u ip) * (∑ ip, v ip * Jc x v ip))
    (α β θ κ : ℝ) (hθ : 0 < θ) (hκ : 0 < κ) (h4 : γ ^ 2 ≤ 4 * θ * κ) (hα1 : 1 ≤ α)
    (hαθ : θ * A ≤ α) (hβκ : κ ≤ β) (x y : N.Flow) (hx : x ∈ orth N) (hy : y ∈ orth N) :
    ∑ ip, c x ip * y ip ≤ α * ∑ ip, c y ip * y ip + β * ∑ ip, c x ip * x ip := by
  have e1 := ftc c Jc hderiv hcont x hx y
  have e2 := ftc c Jc hderiv hcont y hy y
  have e3 := ftc c Jc hderiv hcont x hx x
  have ii : ∀ z ∈ orth N, ∀ w v : N.Flow,
      IntervalIntegrable (fun s : ℝ => ∑ ip, w ip * Jc (s • z) v ip) MeasureTheory.volume 0 1 :=
    fun z hz w v => (cont_J Jc hcont z hz w v).intervalIntegrable_of_Icc (zero_le_one' ℝ)
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∑ ip, y ip * Jc (s • x) x ip ≤
        θ * A * ∑ ip, y ip * Jc (s • y) y ip + κ * ∑ ip, x ip * Jc (s • x) x ip := by
    intro s hs
    have hz := smul_mem hx hs.1
    have hz' := smul_mem hy hs.1
    have h1 := amgm _ _ _ γ θ κ (hpsd _ hz y) (hpsd _ hz x) hθ hκ h4 (hasym _ hz y x)
    have h2 := hnonlin _ hz _ hz' y
    have h3 := mul_le_mul_of_nonneg_left h2 hθ.le
    linarith
  have hI := intervalIntegral.integral_mono_on (zero_le_one' ℝ) (ii x hx y x)
    (((ii y hy y y).const_mul (θ * A)).add ((ii x hx x x).const_mul κ)) hpt
  rw [intervalIntegral.integral_add ((ii y hy y y).const_mul (θ * A)) ((ii x hx x x).const_mul κ),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hI
  have hIP : 0 ≤ ∫ s in (0 : ℝ)..1, ∑ ip, y ip * Jc (s • y) y ip :=
    intervalIntegral.integral_nonneg (zero_le_one' ℝ) fun s hs => hpsd _ (smul_mem hy hs.1) y
  have hIR : 0 ≤ ∫ s in (0 : ℝ)..1, ∑ ip, x ip * Jc (s • x) x ip :=
    intervalIntegral.integral_nonneg (zero_le_one' ℝ) fun s hs => hpsd _ (smul_mem hx hs.1) x
  have h0 : (0 : N.Flow) ∈ orth N := fun _ => le_refl 0
  have hc0y : 0 ≤ ∑ ip, y ip * c 0 ip :=
    Finset.sum_nonneg fun ip _ => mul_nonneg (hy ip) (hnonneg 0 h0 ip)
  have hc0x : 0 ≤ ∑ ip, x ip * c 0 ip :=
    Finset.sum_nonneg fun ip _ => mul_nonneg (hx ip) (hnonneg 0 h0 ip)
  have s1 : ∑ ip, c x ip * y ip = ∑ ip, y ip * c x ip := Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have s2 : ∑ ip, c y ip * y ip = ∑ ip, y ip * c y ip := Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have s3 : ∑ ip, c x ip * x ip = ∑ ip, x ip * c x ip := Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [s1, s2, s3]
  have hβ0 : 0 ≤ β := le_trans hκ.le hβκ
  have m1 := mul_nonneg (sub_nonneg.2 hα1) hc0y
  have m2 := mul_nonneg (sub_nonneg.2 hαθ) hIP
  have m3 := mul_nonneg hβ0 hc0x
  have m4 := mul_nonneg (sub_nonneg.2 hβκ) hIR
  nlinarith

end CarbonPricingTraffic.L32

namespace CarbonPricingTraffic.L32

theorem main (N : Inst) (c : N.Flow → N.Flow) (Jc : N.Flow → N.Flow →L[ℝ] N.Flow)
    (hderiv : ∀ x : N.Flow, (∀ ip, 0 ≤ x ip) →
      HasFDerivWithinAt c (Jc x) {z : N.Flow | ∀ ip, 0 ≤ z ip} x)
    (hcont : ContinuousOn Jc {z : N.Flow | ∀ ip, 0 ≤ z ip})
    (hnonneg : ∀ x : N.Flow, (∀ ip, 0 ≤ x ip) → ∀ ip, 0 ≤ c x ip)
    (hpd : ∀ x : N.Flow, (∀ ip, 0 ≤ x ip) → ∀ v : N.Flow, v ≠ 0 →
      0 < ∑ ip, v ip * Jc x v ip)
    (A γ : ℝ) (hA : 1 ≤ A) (hγ : 1 ≤ γ)
    (hnonlin : ∀ x y : N.Flow, (∀ ip, 0 ≤ x ip) → (∀ ip, 0 ≤ y ip) → ∀ v : N.Flow,
      ∑ ip, v ip * Jc x v ip ≤ A * ∑ ip, v ip * Jc y v ip)
    (hasym : ∀ x : N.Flow, (∀ ip, 0 ≤ x ip) → ∀ u v : N.Flow,
      (∑ ip, u ip * Jc x v ip) ^ 2 ≤
        γ ^ 2 * (∑ ip, u ip * Jc x u ip) * (∑ ip, v ip * Jc x v ip)) :
    IsSmooth N c (if γ ^ 2 ≤ 2 / A then 1 else γ ^ 2 * A ^ 2 / 2 - A + 1)
        (if γ ^ 2 ≤ 2 / A then γ ^ 2 * A / 4 else 1 / 2) ∧
      (if γ ^ 2 ≤ 2 / A then 1 else γ ^ 2 * A ^ 2 / 2 - A + 1) /
          (1 - if γ ^ 2 ≤ 2 / A then γ ^ 2 * A / 4 else 1 / 2) =
        if γ ^ 2 ≤ 2 / A then 4 / (4 - γ ^ 2 * A) else γ ^ 2 * A ^ 2 - 2 * (A - 1) := by
  have hpsd : ∀ x ∈ orth N, ∀ v : N.Flow, 0 ≤ ∑ ip, v ip * Jc x v ip := by
    intro x hx v
    by_cases hv : v = 0
    · subst hv; simp
    · exact (hpd x hx v hv).le
  have hA0 : 0 < A := by linarith
  have hγ2 : 1 ≤ γ ^ 2 := by nlinarith
  have core := smooth_core c Jc hderiv hcont hnonneg hpsd A γ
    (fun x hx y hy v => hnonlin x y hx hy v) hasym
  have hfe : ∀ x ∈ N.feasible, x ∈ orth N := fun x hx => hx.1
  by_cases hcase : γ ^ 2 ≤ 2 / A
  · simp only [if_pos hcase]
    have hgA : γ ^ 2 * A ≤ 2 := by rwa [le_div_iff₀ hA0] at hcase
    refine ⟨⟨one_pos, by positivity, by linarith, fun x hx => hnonneg x (hfe x hx),
      fun x hx y hy => ?_⟩, ?_⟩
    · exact core 1 (γ ^ 2 * A / 4) (1 / A) (γ ^ 2 * A / 4) (by positivity) (by positivity)
        (by field_simp; nlinarith) le_rfl (by field_simp; rfl) le_rfl x y (hfe x hx) (hfe y hy)
    · have : (4 : ℝ) - γ ^ 2 * A ≠ 0 := by nlinarith
      field_simp
  · simp only [if_neg hcase]
    have hgA : 2 < γ ^ 2 * A := by
      push Not at hcase; rwa [div_lt_iff₀ hA0] at hcase
    have hα : γ ^ 2 * A / 2 ≤ γ ^ 2 * A ^ 2 / 2 - A + 1 := by nlinarith
    refine ⟨⟨by nlinarith, by norm_num, by norm_num, fun x hx => hnonneg x (hfe x hx),
      fun x hx y hy => ?_⟩, ?_⟩
    · exact core _ (1 / 2) (γ ^ 2 / 2) (1 / 2) (by positivity) (by norm_num)
        (by nlinarith) (by nlinarith) (by nlinarith) le_rfl x y (hfe x hx) (hfe y hy)
    · ring

end CarbonPricingTraffic.L32

open CarbonPricingTraffic in
theorem solution (N : Inst) (c : N.Flow → N.Flow) (Jc : N.Flow → N.Flow →L[ℝ] N.Flow)
    (hderiv : ∀ x : N.Flow, (∀ ip, 0 ≤ x ip) →
      HasFDerivWithinAt c (Jc x) {z : N.Flow | ∀ ip, 0 ≤ z ip} x)
    (hcont : ContinuousOn Jc {z : N.Flow | ∀ ip, 0 ≤ z ip})
    (hnonneg : ∀ x : N.Flow, (∀ ip, 0 ≤ x ip) → ∀ ip, 0 ≤ c x ip)
    (hpd : ∀ x : N.Flow, (∀ ip, 0 ≤ x ip) → ∀ v : N.Flow, v ≠ 0 →
      0 < ∑ ip, v ip * Jc x v ip)
    (A γ : ℝ) (hA : 1 ≤ A) (hγ : 1 ≤ γ)
    (hnonlin : ∀ x y : N.Flow, (∀ ip, 0 ≤ x ip) → (∀ ip, 0 ≤ y ip) → ∀ v : N.Flow,
      ∑ ip, v ip * Jc x v ip ≤ A * ∑ ip, v ip * Jc y v ip)
    (hasym : ∀ x : N.Flow, (∀ ip, 0 ≤ x ip) → ∀ u v : N.Flow,
      (∑ ip, u ip * Jc x v ip) ^ 2 ≤
        γ ^ 2 * (∑ ip, u ip * Jc x u ip) * (∑ ip, v ip * Jc x v ip)) :
    IsSmooth N c (if γ ^ 2 ≤ 2 / A then 1 else γ ^ 2 * A ^ 2 / 2 - A + 1)
        (if γ ^ 2 ≤ 2 / A then γ ^ 2 * A / 4 else 1 / 2) ∧
      (if γ ^ 2 ≤ 2 / A then 1 else γ ^ 2 * A ^ 2 / 2 - A + 1) /
          (1 - if γ ^ 2 ≤ 2 / A then γ ^ 2 * A / 4 else 1 / 2) =
        if γ ^ 2 ≤ 2 / A then 4 / (4 - γ ^ 2 * A) else γ ^ 2 * A ^ 2 - 2 * (A - 1) :=
  CarbonPricingTraffic.L32.main N c Jc hderiv hcont hnonneg hpd A γ hA hγ hnonlin hasym
