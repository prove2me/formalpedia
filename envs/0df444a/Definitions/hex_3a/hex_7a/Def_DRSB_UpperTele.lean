-- Prove2me | Definitions.hex_3a.hex_7a.Def_DRSB_UpperTele
-- name    : DRSB_UpperTele
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T09:57:58.838236+00:00
-- url     : https://prove2.me/theorems/3a7aa476-4ad3-5164-83e5-7787549752c7
-- title:
--   Telescoping the incentive conditions
-- statement:
--   $\mathbb E[D\,W]\le\mathbb E[D]$ for $W=\exp(\int_0^Tw\,dM-\frac12\int_0^Tw^2u-2r\int_0^Tkc_1)$, by telescoping the local first-order conditions over dyadic cells.
--
--   Part of the Lean library proving the second-best value formula of Proposition 3.2.
-- source:
--   Aïd, Possamaï, Touzi, Optimal electricity demand response contracting with responsiveness incentives, arXiv:1810.09063v3, Proposition 3.2 (p. 11) and Appendix A.3 (pp. 28-31)

import Definitions.hex_f4.hex_9f.Def_DRSB_UpperFOC
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace DRS
namespace MD
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {T : ℝ} {𝓕 : Filtration (Set.Icc (0 : ℝ) T) mΩ} {Q : Measure Ω}
lemma tele_pr_coe (D : MD T 𝓕 Q) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ T) : (D.pr s : ℝ) = s := by
  simp [pr, Set.coe_projIcc, h0, h1]
lemma tele_pr_mono (D : MD T 𝓕 Q) : Monotone D.pr := Set.monotone_projIcc D.hT.le
lemma tele_pr_self (D : MD T 𝓕 Q) (t : Set.Icc (0 : ℝ) T) : D.pr t = t := Set.projIcc_val _ _
lemma tele_measurable_pr (D : MD T 𝓕 Q) : Measurable D.pr :=
  (continuous_projIcc (h := D.hT.le)).measurable
lemma tele_grid_coe (D : MD T 𝓕 Q) (n j : ℕ) (hj : j ≤ 2 ^ n) :
    (D.grid n j : ℝ) = j * T / 2 ^ n := by
  have hT := D.hT
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hj' : (j : ℝ) ≤ 2 ^ n := by exact_mod_cast hj
  apply tele_pr_coe
  · positivity
  · rw [div_le_iff₀ h2]; nlinarith
lemma tele_grid_zero (D : MD T 𝓕 Q) (n : ℕ) : D.grid n 0 = D.t0 := by
  apply Subtype.ext; rw [tele_grid_coe D n 0 (Nat.zero_le _)]; simp [t0]
lemma tele_grid_top (D : MD T 𝓕 Q) (n : ℕ) : D.grid n (2 ^ n) = D.tT := by
  apply Subtype.ext; rw [tele_grid_coe D n _ le_rfl]; simp [tT]
lemma tele_grid_mono (D : MD T 𝓕 Q) (n : ℕ) {j k : ℕ} (h : j ≤ k) :
    D.grid n j ≤ D.grid n k := by
  apply tele_pr_mono
  have := D.hT
  have : (j : ℝ) ≤ k := by exact_mod_cast h
  gcongr
lemma tele_grid_h (D : MD T 𝓕 Q) (n j : ℕ) (hj : j < 2 ^ n) :
    (D.grid n (j + 1) : ℝ) - D.grid n j = T / 2 ^ n := by
  rw [tele_grid_coe D n _ hj, tele_grid_coe D n _ hj.le]; push_cast; ring
lemma tele_sect_meas (D : MD T 𝓕 Q) {f : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (hf : IsStronglyProgressive 𝓕 f) (ω : Ω) : Measurable (fun s : ℝ => f (D.pr s) ω) := by
  have h := (hf D.tT).measurable
  have hle : ∀ s, D.pr s ≤ D.tT := fun s => by
    show (D.pr s : ℝ) ≤ T; exact (D.pr s).2.2
  have hm : @Measurable ℝ (Set.Iic D.tT × Ω) _ (Subtype.instMeasurableSpace.prod (𝓕 D.tT))
      (fun s => ((⟨D.pr s, hle s⟩ : Set.Iic D.tT), ω)) :=
by
    apply Measurable.prodMk
    · exact (tele_measurable_pr D).subtype_mk
    · exact measurable_const
  exact h.comp hm
lemma tele_tint_sm (D : MD T 𝓕 Q) {f : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (hf : IsStronglyProgressive 𝓕 f) (t : Set.Icc (0 : ℝ) T) :
    StronglyMeasurable[𝓕 t] (fun ω => ∫ s in (0 : ℝ)..(t : ℝ), f (D.pr s) ω) := by
  have hle : ∀ s : ℝ, D.pr (min s t) ≤ t := fun s => by
    calc D.pr (min s t) ≤ D.pr t := tele_pr_mono D (min_le_right _ _)
      _ = t := tele_pr_self D t
  let e : Ω × ℝ → Set.Iic t × Ω := fun x => ((⟨D.pr (min x.2 t), hle x.2⟩ : Set.Iic t), x.1)
  have he : @Measurable (Ω × ℝ) (Set.Iic t × Ω) ((𝓕 t).prod Real.measurableSpace)
      (Subtype.instMeasurableSpace.prod (𝓕 t)) e := by
    apply Measurable.prodMk
    · refine Measurable.subtype_mk ?_
      exact (tele_measurable_pr D).comp
        ((@measurable_snd Ω ℝ (𝓕 t) _).min measurable_const)
    · exact @measurable_fst Ω ℝ (𝓕 t) _
  have hF := (hf t).comp_measurable he
  have hI := @StronglyMeasurable.integral_prod_right' Ω ℝ ℝ (𝓕 t) _
    (volume.restrict (Set.Ioc (0 : ℝ) t)) _ _ _ _ hF
  have heq : (fun ω => ∫ s in (0 : ℝ)..(t : ℝ), f (D.pr s) ω) =
      (fun ω => ∫ y in Set.Ioc (0 : ℝ) t, ((fun p : Set.Iic t × Ω => f p.1 p.2) ∘ e) (ω, y)) := by
    funext ω
    simp only [e, Function.comp]
    rw [intervalIntegral.integral_of_le t.2.1]
    refine setIntegral_congr_fun measurableSet_Ioc (fun s hs => ?_)
    simp [min_eq_left hs.2]
  rw [heq]; exact hI
lemma tele_tint_meas (D : MD T 𝓕 Q) {f : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (hf : IsStronglyProgressive 𝓕 f) (t : Set.Icc (0 : ℝ) T) :
    StronglyMeasurable (fun ω => ∫ s in (0 : ℝ)..(t : ℝ), f (D.pr s) ω) :=
  (tele_tint_sm D hf t).mono (𝓕.le t)
lemma tele_ii (D : MD T 𝓕 Q) {f : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (hf : IsStronglyProgressive 𝓕 f) (C : ℝ) (hC : ∀ s ω, |f s ω| ≤ C) (ω : Ω) (a b : ℝ) :
    IntervalIntegrable (fun s => f (D.pr s) ω) volume a b := by
  refine (intervalIntegrable_const (c := C)).mono_fun'
    (tele_sect_meas D hf ω).aestronglyMeasurable (ae_of_all _ fun s => ?_)
  simpa [Real.norm_eq_abs] using hC (D.pr s) ω
lemma tele_tint_abs (D : MD T 𝓕 Q) {f : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (C : ℝ) (hC : ∀ s ω, |f s ω| ≤ C) (ω : Ω) (a b : ℝ) :
    |∫ s in a..b, f (D.pr s) ω| ≤ C * |b - a| := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (f := fun s => f (D.pr s) ω) (C := C) (fun s _ => by simpa [Real.norm_eq_abs] using hC _ ω)
  simpa [Real.norm_eq_abs] using this
lemma tele_qv_prog (D : MD T 𝓕 Q) {φ : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (hφ : IsStronglyProgressive 𝓕 φ) :
    IsStronglyProgressive 𝓕 (fun s ω => φ s ω ^ 2 * D.a s ω) := fun i =>
  ((hφ i).pow 2).mul (D.a_prog i)
structure TeleData (D : MD T 𝓕 Q) where
  φ : Set.Icc (0 : ℝ) T → Ω → ℝ
  I : Set.Icc (0 : ℝ) T → Ω → ℝ
  g : Set.Icc (0 : ℝ) T → Ω → ℝ
  hφ : IsStronglyProgressive 𝓕 φ
  B : ℝ
  hB : ∀ s ω, |φ s ω| ≤ B
  hI : D.IsSI φ I
  hg : IsStronglyProgressive 𝓕 g
  Cg : ℝ
  hgB : ∀ s ω, |g s ω| ≤ Cg
  c : ℝ
namespace TeleData
variable {D : MD T 𝓕 Q} (X : TeleData D)
noncomputable def V (t : Set.Icc (0 : ℝ) T) (ω : Ω) : ℝ :=
  X.I t ω - (1 / 2) * D.qv X.φ 0 t ω - X.c * ∫ s in (0 : ℝ)..(t : ℝ), X.g (D.pr s) ω
noncomputable def W (t : Set.Icc (0 : ℝ) T) (ω : Ω) : ℝ := Real.exp (X.V t ω)
noncomputable def dI (n j : ℕ) (ω : Ω) : ℝ := X.I (D.grid n (j + 1)) ω - X.I (D.grid n j) ω
noncomputable def K (n j : ℕ) (ω : Ω) : ℝ :=
  ∫ s in (D.grid n j : ℝ)..(D.grid n (j + 1) : ℝ), X.g (D.pr s) ω
noncomputable def Qc (n j : ℕ) (ω : Ω) : ℝ := D.qv X.φ (D.grid n j) (D.grid n (j + 1)) ω
noncomputable def L (n j : ℕ) (ω : Ω) : ℝ := X.dI n j ω - X.c * X.K n j ω
noncomputable def Dl (n j : ℕ) (ω : Ω) : ℝ := X.V (D.grid n (j + 1)) ω - X.V (D.grid n j) ω
noncomputable def E (n j : ℕ) (ω : Ω) : ℝ := Real.exp (X.Dl n j ω) - 1 - X.L n j ω
noncomputable def Zm (n j : ℕ) (ω : Ω) : ℝ := X.dI n j ω ^ 2 - X.Qc n j ω
noncomputable def ρ (n j : ℕ) (ω : Ω) : ℝ := X.E n j ω - (1 / 2) * X.Zm n j ω
noncomputable def Xs (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range (2 ^ n), X.W (D.grid n j) ω * X.Zm n j ω
noncomputable def Ys (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range (2 ^ n), X.W (D.grid n j) ω * X.ρ n j ω
noncomputable def R (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range (2 ^ n), X.W (D.grid n j) ω * X.E n j ω
noncomputable def vp : ℝ := X.B ^ 2 * |D.S| + 1
noncomputable def hh (_ : TeleData D) (n : ℕ) : ℝ := T / 2 ^ n
noncomputable def σ (n : ℕ) : ℝ := Real.sqrt (X.vp * X.hh n)
noncomputable def σm : ℝ := Real.sqrt (X.vp * T)
noncomputable def CV : ℝ := |X.c| * |X.Cg| * T
noncomputable def Cb : ℝ := ((1 / 2) * X.vp + |X.c| * |X.Cg|) / X.vp
lemma R_eq (n : ℕ) (ω : Ω) : X.R n ω = X.Ys n ω + (1 / 2) * X.Xs n ω := by
  simp only [R, Ys, Xs, ρ, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring
lemma vp_pos : 0 < X.vp := by unfold vp; positivity
include X in
lemma hh_pos (n : ℕ) : 0 < X.hh n := by unfold hh; have := D.hT; positivity
include X in
lemma hh_le (n : ℕ) : X.hh n ≤ T := by
  unfold hh; have := D.hT
  rw [div_le_iff₀ (by positivity)]
  have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  nlinarith
lemma σ_pos (n : ℕ) : 0 < X.σ n := Real.sqrt_pos.2 (mul_pos X.vp_pos (X.hh_pos n))
lemma σ_sq (n : ℕ) : X.σ n ^ 2 = X.vp * X.hh n :=
  Real.sq_sqrt (mul_pos X.vp_pos (X.hh_pos n)).le
lemma σ_le (n : ℕ) : X.σ n ≤ X.σm :=
  Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (X.hh_le n) X.vp_pos.le)
lemma σm_nonneg : 0 ≤ X.σm := Real.sqrt_nonneg _
lemma Cb_nonneg : 0 ≤ X.Cb := by
  unfold Cb; have := X.vp_pos; positivity
lemma CV_nonneg : 0 ≤ X.CV := by unfold CV; have := D.hT; positivity
omit X in
lemma S_le (s : Set.Icc (0 : ℝ) T) (ω : Ω) : D.a s ω ≤ |D.S| := (D.a_le s ω).trans (le_abs_self _)
lemma qvint_abs (s : Set.Icc (0 : ℝ) T) (ω : Ω) : |X.φ s ω ^ 2 * D.a s ω| ≤ X.B ^ 2 * |D.S| := by
  have h1 : X.φ s ω ^ 2 ≤ X.B ^ 2 := by
    have := X.hB s ω
    have h0 : 0 ≤ X.B := (abs_nonneg _).trans this
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have h2 := D.a_nonneg s ω
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_mul h1 (S_le s ω) h2 (sq_nonneg _)
lemma qv_ii (ω : Ω) (a b : ℝ) :
    IntervalIntegrable (fun u => X.φ (D.pr u) ω ^ 2 * D.a (D.pr u) ω) volume a b :=
  tele_ii D (tele_qv_prog D X.hφ) _ (fun s ω => X.qvint_abs s ω) ω a b
lemma g_ii (ω : Ω) (a b : ℝ) : IntervalIntegrable (fun u => X.g (D.pr u) ω) volume a b :=
  tele_ii D X.hg _ X.hgB ω a b
lemma qv_add (ω : Ω) (a b c : ℝ) : D.qv X.φ a b ω + D.qv X.φ b c ω = D.qv X.φ a c ω :=
  intervalIntegral.integral_add_adjacent_intervals (X.qv_ii ω a b) (X.qv_ii ω b c)
lemma g_add (ω : Ω) (a b c : ℝ) :
    (∫ s in a..b, X.g (D.pr s) ω) + (∫ s in b..c, X.g (D.pr s) ω) = ∫ s in a..c, X.g (D.pr s) ω :=
  intervalIntegral.integral_add_adjacent_intervals (X.g_ii ω a b) (X.g_ii ω b c)
lemma Dl_eq (n j : ℕ) (ω : Ω) : X.Dl n j ω = X.L n j ω - (1 / 2) * X.Qc n j ω := by
  have h1 := X.qv_add ω 0 (D.grid n j) (D.grid n (j + 1))
  have h2 := X.g_add ω 0 (D.grid n j) (D.grid n (j + 1))
  simp only [Dl, V, L, dI, K, Qc] at *
  rw [← h1, ← h2]; ring
lemma qv_nonneg (ω : Ω) {a b : ℝ} (hab : a ≤ b) : 0 ≤ D.qv X.φ a b ω :=
  intervalIntegral.integral_nonneg hab fun _ _ => mul_nonneg (sq_nonneg _) (D.a_nonneg _ _)
lemma Qc_nonneg (n j : ℕ) (ω : Ω) : 0 ≤ X.Qc n j ω :=
  X.qv_nonneg ω (tele_grid_mono D n (Nat.le_succ j))
lemma Qc_le (n j : ℕ) (hj : j < 2 ^ n) (ω : Ω) : X.Qc n j ω ≤ X.vp * X.hh n := by
  have h := tele_tint_abs D (f := fun s ω => X.φ s ω ^ 2 * D.a s ω) _ (fun s ω => X.qvint_abs s ω) ω (D.grid n j) (D.grid n (j + 1))
  rw [tele_grid_h D n j hj] at h
  have h3 : |T / 2 ^ n| = X.hh n := abs_of_pos (X.hh_pos n)
  rw [h3] at h
  have := X.hh_pos n
  calc X.Qc n j ω ≤ |X.Qc n j ω| := le_abs_self _
    _ ≤ X.B ^ 2 * |D.S| * X.hh n := h
    _ ≤ X.vp * X.hh n := by unfold vp; nlinarith
lemma K_abs (n j : ℕ) (hj : j < 2 ^ n) (ω : Ω) : |X.K n j ω| ≤ |X.Cg| * X.hh n := by
  have h := tele_tint_abs D (f := X.g) |X.Cg| (fun s ω => (X.hgB s ω).trans (le_abs_self _)) ω
    (D.grid n j) (D.grid n (j + 1))
  rw [tele_grid_h D n j hj] at h
  have h3 : |T / 2 ^ n| = X.hh n := abs_of_pos (X.hh_pos n)
  rw [h3] at h
  exact h
lemma Dl_sub_dI (n j : ℕ) (hj : j < 2 ^ n) (ω : Ω) :
    |X.Dl n j ω - X.dI n j ω| ≤ X.Cb * X.σ n ^ 2 := by
  rw [X.Dl_eq, X.σ_sq]
  have hK := X.K_abs n j hj ω
  have hQ0 := X.Qc_nonneg n j ω
  have hQ := X.Qc_le n j hj ω
  have hvp := X.vp_pos
  have hcb : X.Cb * (X.vp * X.hh n) = ((1 / 2) * X.vp + |X.c| * |X.Cg|) * X.hh n := by
    unfold Cb; field_simp
  rw [hcb]
  have : X.L n j ω - 1 / 2 * X.Qc n j ω - X.dI n j ω = -(X.c * X.K n j ω) - (1 / 2) * X.Qc n j ω := by
    unfold L; ring
  rw [this]
  have hcK : |X.c * X.K n j ω| ≤ |X.c| * (|X.Cg| * X.hh n) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hK (abs_nonneg _)
  calc |-(X.c * X.K n j ω) - 1 / 2 * X.Qc n j ω|
      ≤ |X.c * X.K n j ω| + |1 / 2 * X.Qc n j ω| := by
        rw [sub_eq_add_neg]; refine (abs_add_le _ _).trans ?_; simp
    _ ≤ |X.c| * (|X.Cg| * X.hh n) + 1 / 2 * (X.vp * X.hh n) := by
        gcongr; rw [abs_of_nonneg (by positivity)]; linarith
    _ = ((1 / 2) * X.vp + |X.c| * |X.Cg|) * X.hh n := by ring
lemma V_le (t : Set.Icc (0 : ℝ) T) (ω : Ω) : X.V t ω ≤ X.I t ω + X.CV := by
  unfold V CV
  have h1 := X.qv_nonneg ω t.2.1
  have h2 := tele_tint_abs D (f := X.g) |X.Cg| (fun s ω => (X.hgB s ω).trans (le_abs_self _)) ω
    0 t
  have h3 : |(t : ℝ) - 0| ≤ T := by rw [sub_zero, abs_of_nonneg t.2.1]; exact t.2.2
  have h4 : |X.c * ∫ s in (0 : ℝ)..(t : ℝ), X.g (D.pr s) ω| ≤ |X.c| * |X.Cg| * T := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)))
      (abs_nonneg _)
  have := neg_abs_le (X.c * ∫ s in (0 : ℝ)..(t : ℝ), X.g (D.pr s) ω)
  linarith
lemma V_sm (t : Set.Icc (0 : ℝ) T) : StronglyMeasurable[𝓕 t] (X.V t) := by
  have h1 : StronglyMeasurable[𝓕 t] (X.I t) := X.hI.1 t
  have h2 : StronglyMeasurable[𝓕 t] (fun ω => D.qv X.φ 0 t ω) :=
    tele_tint_sm D (tele_qv_prog D X.hφ) t
  have h3 := tele_tint_sm D X.hg t
  exact (h1.sub (h2.const_mul _)).sub (h3.const_mul _)
lemma W_sm (t : Set.Icc (0 : ℝ) T) : StronglyMeasurable[𝓕 t] (X.W t) :=
  (Real.continuous_exp.comp_stronglyMeasurable (X.V_sm t))
lemma qv0_sm (t : Set.Icc (0 : ℝ) T) : StronglyMeasurable[𝓕 t] (fun ω => D.qv X.φ 0 t ω) :=
  tele_tint_sm D (tele_qv_prog D X.hφ) t
lemma dI_sm (n j : ℕ) : StronglyMeasurable[𝓕 (D.grid n (j + 1))] (X.dI n j) :=
  (X.hI.1 _).sub ((X.hI.1 _).mono (𝓕.mono (tele_grid_mono D n (Nat.le_succ j))))
lemma Qc_sm (n j : ℕ) : StronglyMeasurable[𝓕 (D.grid n (j + 1))] (X.Qc n j) := by
  have hfun : X.Qc n j = fun ω => D.qv X.φ 0 (D.grid n (j + 1)) ω - D.qv X.φ 0 (D.grid n j) ω := by
    funext ω; have := X.qv_add ω 0 (D.grid n j) (D.grid n (j + 1)); unfold Qc; linarith
  rw [hfun]
  exact (X.qv0_sm _).sub ((X.qv0_sm _).mono (𝓕.mono (tele_grid_mono D n (Nat.le_succ j))))
lemma K_sm (n j : ℕ) : StronglyMeasurable[𝓕 (D.grid n (j + 1))] (X.K n j) := by
  have hfun : X.K n j = fun ω => (∫ s in (0 : ℝ)..(D.grid n (j + 1) : ℝ), X.g (D.pr s) ω) -
      ∫ s in (0 : ℝ)..(D.grid n j : ℝ), X.g (D.pr s) ω := by
    funext ω; have := X.g_add ω 0 (D.grid n j) (D.grid n (j + 1)); unfold K; linarith
  rw [hfun]
  exact (tele_tint_sm D X.hg _).sub
    ((tele_tint_sm D X.hg _).mono (𝓕.mono (tele_grid_mono D n (Nat.le_succ j))))
lemma Zm_sm (n j : ℕ) : StronglyMeasurable[𝓕 (D.grid n (j + 1))] (X.Zm n j) :=
  ((X.dI_sm n j).pow 2).sub (X.Qc_sm n j)
lemma L_sm (n j : ℕ) : StronglyMeasurable[𝓕 (D.grid n (j + 1))] (X.L n j) :=
  (X.dI_sm n j).sub ((X.K_sm n j).const_mul _)
lemma E_sm (n j : ℕ) : StronglyMeasurable[𝓕 (D.grid n (j + 1))] (X.E n j) := by
  have hD : StronglyMeasurable[𝓕 (D.grid n (j + 1))] (X.Dl n j) :=
    (X.V_sm _).sub ((X.V_sm _).mono (𝓕.mono (tele_grid_mono D n (Nat.le_succ j))))
  exact ((Real.continuous_exp.comp_stronglyMeasurable hD).sub stronglyMeasurable_const).sub
    (X.L_sm n j)
end TeleData
namespace TeleData
variable {D : MD T 𝓕 Q} (X : TeleData D) [IsProbabilityMeasure Q]
lemma cond_exp_le (s t : Set.Icc (0 : ℝ) T) (hst : s ≤ t) (lam : ℝ) (U : Ω → ℝ≥0∞)
    (hU : Measurable[𝓕 s] U) :
    ∫⁻ ω, U ω * ENNReal.ofReal (Real.exp (lam * (X.I t ω - X.I s ω))) ∂Q ≤
      ENNReal.ofReal (Real.exp (lam ^ 2 / 2 * (X.B ^ 2 * D.S * ((t : ℝ) - s)))) *
        ∫⁻ ω, U ω ∂Q := by
  set F : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (lam * (X.I t ω - X.I s ω))) with hFdef
  have hF : Measurable F := by
    have h1 := ((X.hI.1 t).mono (𝓕.le t)).measurable
    have h2 := ((X.hI.1 s).mono (𝓕.le s)).measurable
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((h1.sub h2).const_mul lam))
  set Kc := ENNReal.ofReal (Real.exp (lam ^ 2 / 2 * (X.B ^ 2 * D.S * ((t : ℝ) - s))))
  have hle : (Q.withDensity F).trim (𝓕.le s) ≤ Kc • Q.trim (𝓕.le s) := by
    refine Measure.le_iff.2 fun G hG => ?_
    rw [trim_measurableSet_eq _ hG, Measure.smul_apply, trim_measurableSet_eq _ hG,
      withDensity_apply _ (𝓕.le s G hG), smul_eq_mul]
    exact SI_expbound D X.hφ X.B X.hB X.hI s t hst lam G hG
  have hUm : Measurable U := hU.mono (𝓕.le s) le_rfl
  calc ∫⁻ ω, U ω * F ω ∂Q = ∫⁻ ω, (F * U) ω ∂Q := by
        congr 1; funext ω; simp [mul_comm]
    _ = ∫⁻ ω, U ω ∂(Q.withDensity F) := (lintegral_withDensity_eq_lintegral_mul _ hF hUm).symm
    _ = ∫⁻ ω, U ω ∂((Q.withDensity F).trim (𝓕.le s)) := (lintegral_trim _ hU).symm
    _ ≤ ∫⁻ ω, U ω ∂(Kc • Q.trim (𝓕.le s)) := lintegral_mono' hle le_rfl
    _ = Kc * ∫⁻ ω, U ω ∂(Q.trim (𝓕.le s)) := lintegral_smul_measure _ _
    _ = Kc * ∫⁻ ω, U ω ∂Q := by rw [lintegral_trim _ hU]
omit [IsProbabilityMeasure Q] in
lemma exp_abs_le (l x : ℝ) (_hl : 0 ≤ l) :
    Real.exp (l * |x|) ≤ Real.exp (l * x) + Real.exp ((-l) * x) := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]; have := Real.exp_pos ((-l) * x); linarith
  · rw [abs_of_nonpos h]; have := Real.exp_pos (l * x); rw [neg_mul, mul_neg]; linarith
lemma cond_expabs_le (s t : Set.Icc (0 : ℝ) T) (hst : s ≤ t) (lam : ℝ) (hlam : 0 ≤ lam)
    (U : Ω → ℝ≥0∞) (hU : Measurable[𝓕 s] U) :
    ∫⁻ ω, U ω * ENNReal.ofReal (Real.exp (lam * |X.I t ω - X.I s ω|)) ∂Q ≤
      2 * ENNReal.ofReal (Real.exp (lam ^ 2 / 2 * (X.B ^ 2 * D.S * ((t : ℝ) - s)))) *
        ∫⁻ ω, U ω ∂Q := by
  have hUm : Measurable U := hU.mono (𝓕.le s) le_rfl
  have hm : ∀ l : ℝ, Measurable fun ω => ENNReal.ofReal (Real.exp (l * (X.I t ω - X.I s ω))) := by
    intro l
    have h1 := ((X.hI.1 t).mono (𝓕.le t)).measurable
    have h2 := ((X.hI.1 s).mono (𝓕.le s)).measurable
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((h1.sub h2).const_mul l))
  calc ∫⁻ ω, U ω * ENNReal.ofReal (Real.exp (lam * |X.I t ω - X.I s ω|)) ∂Q
      ≤ ∫⁻ ω, (U ω * ENNReal.ofReal (Real.exp (lam * (X.I t ω - X.I s ω))) +
          U ω * ENNReal.ofReal (Real.exp ((-lam) * (X.I t ω - X.I s ω)))) ∂Q := by
        refine lintegral_mono fun ω => ?_
        rw [← mul_add, ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
        gcongr
        exact exp_abs_le lam _ hlam
    _ = (∫⁻ ω, U ω * ENNReal.ofReal (Real.exp (lam * (X.I t ω - X.I s ω))) ∂Q) +
          ∫⁻ ω, U ω * ENNReal.ofReal (Real.exp ((-lam) * (X.I t ω - X.I s ω))) ∂Q :=
        lintegral_add_left (hUm.mul (hm lam)) _
    _ ≤ _ := by
        have h1 := X.cond_exp_le s t hst lam U hU
        have h2 := X.cond_exp_le s t hst (-lam) U hU
        rw [neg_sq] at h2
        calc _ ≤ _ + _ := add_le_add h1 h2
          _ = _ := by ring
lemma W_pow_le (p : ℕ) (t : Set.Icc (0 : ℝ) T) :
    ∫⁻ ω, ENNReal.ofReal (X.W t ω ^ p) ∂Q ≤
      ENNReal.ofReal (Real.exp (p * X.CV + (p : ℝ) ^ 2 / 2 * (X.vp * T))) := by
  have h0 : X.I D.t0 =ᵐ[Q] 0 := SI_zero D X.hI
  have ht0 : D.t0 ≤ t := by show (0 : ℝ) ≤ t; exact t.2.1
  have hc := X.cond_exp_le D.t0 t ht0 p (fun _ => 1) measurable_const
  simp only [one_mul, lintegral_const, measure_univ, mul_one] at hc
  have hbound : ∀ᵐ ω ∂Q, ENNReal.ofReal (X.W t ω ^ p) ≤
      ENNReal.ofReal (Real.exp (p * X.CV)) *
        ENNReal.ofReal (Real.exp (p * (X.I t ω - X.I D.t0 ω))) := by
    filter_upwards [h0] with ω hω
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    rw [W, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have := X.V_le t ω
    simp only [hω, Pi.zero_apply, sub_zero]
    have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    nlinarith
  calc ∫⁻ ω, ENNReal.ofReal (X.W t ω ^ p) ∂Q
      ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (p * X.CV)) *
          ENNReal.ofReal (Real.exp (p * (X.I t ω - X.I D.t0 ω))) ∂Q := lintegral_mono_ae hbound
    _ = ENNReal.ofReal (Real.exp (p * X.CV)) *
          ∫⁻ ω, ENNReal.ofReal (Real.exp (p * (X.I t ω - X.I D.t0 ω))) ∂Q :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp (p * X.CV)) *
          ENNReal.ofReal (Real.exp ((p : ℝ) ^ 2 / 2 * (X.B ^ 2 * D.S * ((t : ℝ) - D.t0)))) := by
        gcongr
    _ ≤ ENNReal.ofReal (Real.exp (p * X.CV)) *
          ENNReal.ofReal (Real.exp ((p : ℝ) ^ 2 / 2 * (X.vp * T))) := by
        have ht : ((t : ℝ) - D.t0) = t := by simp [t0]
        have h1 : X.B ^ 2 * D.S * t ≤ X.B ^ 2 * |D.S| * T := by
          have := t.2.1; have := t.2.2
          have h2 : D.S ≤ |D.S| := le_abs_self _
          calc X.B ^ 2 * D.S * t ≤ X.B ^ 2 * |D.S| * t := by gcongr
            _ ≤ X.B ^ 2 * |D.S| * T := by gcongr
        have h3 : X.B ^ 2 * |D.S| * T ≤ X.vp * T := by
          unfold vp; have := D.hT; nlinarith
        have h4 : X.B ^ 2 * D.S * t ≤ X.vp * T := h1.trans h3
        have hreal : (p : ℝ) ^ 2 / 2 * (X.B ^ 2 * D.S * ((t : ℝ) - D.t0)) ≤
            (p : ℝ) ^ 2 / 2 * (X.vp * T) := by
          rw [ht]; exact mul_le_mul_of_nonneg_left h4 (by positivity)
        exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hreal))
    _ = ENNReal.ofReal (Real.exp (p * X.CV + (p : ℝ) ^ 2 / 2 * (X.vp * T))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
noncomputable def Cm (p : ℕ) : ℝ :=
  2 * Real.exp (2 * (p : ℝ) ^ 2 * (1 + X.σm) ^ 2) *
    Real.exp ((2 * p : ℕ) * X.CV + ((2 * p : ℕ) : ℝ) ^ 2 / 2 * (X.vp * T))
omit [IsProbabilityMeasure Q] in
lemma Cm_pos (p : ℕ) : 0 < X.Cm p := by unfold Cm; positivity
lemma mom (p n j : ℕ) (hj : j < 2 ^ n) (Z : Ω → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hZ : ∀ ω, |Z ω| ≤ A * X.W (D.grid n j) ω * Real.exp ((1 / X.σ n + 1) * |X.dI n j ω|)) :
    ∫⁻ ω, ENNReal.ofReal (Z ω ^ (2 * p)) ∂Q ≤ ENNReal.ofReal (A ^ (2 * p) * X.Cm p) := by
  set μ := 1 / X.σ n + 1 with hμ
  set lam := (2 * p : ℝ) * μ with hlam
  have hσ := X.σ_pos n
  have hμ0 : 0 ≤ μ := by positivity
  have hlam0 : 0 ≤ lam := by positivity
  have hpt : ∀ ω, ENNReal.ofReal (Z ω ^ (2 * p)) ≤ ENNReal.ofReal (A ^ (2 * p)) *
      (ENNReal.ofReal (X.W (D.grid n j) ω ^ (2 * p)) *
        ENNReal.ofReal (Real.exp (lam * |X.I (D.grid n (j + 1)) ω - X.I (D.grid n j) ω|))) := by
    intro ω
    have hW0' : 0 ≤ X.W (D.grid n j) ω := (Real.exp_pos _).le
    rw [← ENNReal.ofReal_mul (pow_nonneg hW0' _),
      ← ENNReal.ofReal_mul (pow_nonneg hA _)]
    apply ENNReal.ofReal_le_ofReal
    have h1 : Z ω ^ (2 * p) = |Z ω| ^ (2 * p) := by
      rw [pow_mul, pow_mul, sq_abs]
    rw [h1]
    have hW0 : 0 ≤ X.W (D.grid n j) ω := (Real.exp_pos _).le
    calc |Z ω| ^ (2 * p) ≤ (A * X.W (D.grid n j) ω * Real.exp (μ * |X.dI n j ω|)) ^ (2 * p) :=
          pow_le_pow_left₀ (abs_nonneg _) (hZ ω) _
      _ = A ^ (2 * p) * (X.W (D.grid n j) ω ^ (2 * p) *
            Real.exp (lam * |X.I (D.grid n (j + 1)) ω - X.I (D.grid n j) ω|)) := by
          rw [mul_pow, mul_pow, ← Real.exp_nat_mul, hlam, dI]; push_cast; ring_nf
  have hU : Measurable[𝓕 (D.grid n j)] fun ω => ENNReal.ofReal (X.W (D.grid n j) ω ^ (2 * p)) :=
    ENNReal.measurable_ofReal.comp ((X.W_sm _).measurable.pow_const _)
  have hc := X.cond_expabs_le (D.grid n j) (D.grid n (j + 1))
    (tele_grid_mono D n (Nat.le_succ j)) lam hlam0 _ hU
  have hW := X.W_pow_le (2 * p) (D.grid n j)
  have hexp : lam ^ 2 / 2 * (X.B ^ 2 * D.S * ((D.grid n (j + 1) : ℝ) - D.grid n j)) ≤
      2 * (p : ℝ) ^ 2 * (1 + X.σm) ^ 2 := by
    rw [tele_grid_h D n j hj]
    have h1 : X.B ^ 2 * D.S * (T / 2 ^ n) ≤ X.σ n ^ 2 := by
      rw [X.σ_sq]; unfold vp hh
      have : 0 < T / 2 ^ n := X.hh_pos n
      have h2 : X.B ^ 2 * D.S ≤ X.B ^ 2 * |D.S| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
      nlinarith
    have h3 : lam ^ 2 / 2 * X.σ n ^ 2 = 2 * (p : ℝ) ^ 2 * (1 + X.σ n) ^ 2 := by
      rw [hlam, hμ]; field_simp
    have h4 : (1 + X.σ n) ^ 2 ≤ (1 + X.σm) ^ 2 := by
      have := X.σ_le n; nlinarith
    calc lam ^ 2 / 2 * (X.B ^ 2 * D.S * (T / 2 ^ n)) ≤ lam ^ 2 / 2 * X.σ n ^ 2 := by gcongr
      _ = 2 * (p : ℝ) ^ 2 * (1 + X.σ n) ^ 2 := h3
      _ ≤ 2 * (p : ℝ) ^ 2 * (1 + X.σm) ^ 2 := by gcongr
  calc ∫⁻ ω, ENNReal.ofReal (Z ω ^ (2 * p)) ∂Q
      ≤ ∫⁻ ω, ENNReal.ofReal (A ^ (2 * p)) *
          (ENNReal.ofReal (X.W (D.grid n j) ω ^ (2 * p)) *
            ENNReal.ofReal (Real.exp (lam * |X.I (D.grid n (j + 1)) ω - X.I (D.grid n j) ω|))) ∂Q :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (A ^ (2 * p)) * ∫⁻ ω, ENNReal.ofReal (X.W (D.grid n j) ω ^ (2 * p)) *
            ENNReal.ofReal (Real.exp (lam * |X.I (D.grid n (j + 1)) ω - X.I (D.grid n j) ω|)) ∂Q :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (A ^ (2 * p)) * (2 * ENNReal.ofReal (Real.exp (2 * (p : ℝ) ^ 2 *
          (1 + X.σm) ^ 2)) * ENNReal.ofReal (Real.exp ((2 * p : ℕ) * X.CV +
            ((2 * p : ℕ) : ℝ) ^ 2 / 2 * (X.vp * T)))) := by
        gcongr
        refine hc.trans ?_
        gcongr
    _ = ENNReal.ofReal (A ^ (2 * p) * X.Cm p) := by
        unfold Cm
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity)]
        simp
end TeleData
lemma tele_g_bound (y : ℝ) : |Real.exp y - 1 - y - y ^ 2 / 2| ≤ 4 * |y| ^ 3 * Real.exp |y| := by
  have he1 : 1 ≤ Real.exp |y| := Real.one_le_exp (abs_nonneg _)
  by_cases h : |y| ≤ 1
  · have hb := Real.exp_bound h (n := 3) (by norm_num)
    have hs : ∑ i ∈ Finset.range 3, y ^ i / (Nat.factorial i) = 1 + y + y ^ 2 / 2 := by
      simp [Finset.sum_range_succ, Nat.factorial]; try ring
    rw [hs] at hb
    have h3 : 0 ≤ |y| ^ 3 := by positivity
    have : Real.exp y - 1 - y - y ^ 2 / 2 = Real.exp y - (1 + y + y ^ 2 / 2) := by ring
    rw [this]
    refine hb.trans ?_
    norm_num
    try nlinarith
  · have h' : 1 < |y| := lt_of_not_ge h
    have hy3 : 1 ≤ |y| ^ 3 := one_le_pow₀ h'.le
    have hy2' : 1 ≤ |y| ^ 2 := one_le_pow₀ h'.le
    have hy2 : y ^ 2 ≤ |y| ^ 3 := by
      rw [← sq_abs]
      have : |y| ^ 3 = |y| ^ 2 * |y| := by ring
      rw [this]; exact le_mul_of_one_le_right (sq_nonneg _) h'.le
    have hy1 : |y| ≤ |y| ^ 3 := by
      have : |y| ^ 3 = |y| * |y| ^ 2 := by ring
      rw [this]; exact le_mul_of_one_le_right (abs_nonneg _) hy2'
    have hey : Real.exp y ≤ Real.exp |y| := Real.exp_le_exp.2 (le_abs_self y)
    have hpos := Real.exp_pos y
    have hA : |Real.exp y - 1 - y - y ^ 2 / 2| ≤ Real.exp y + 1 + |y| + y ^ 2 / 2 := by
      have h1 := abs_sub (Real.exp y - 1 - y) (y ^ 2 / 2)
      have h2 := abs_sub (Real.exp y - 1) y
      have h3 := abs_sub (Real.exp y) 1
      rw [abs_of_pos hpos] at h3
      rw [abs_of_nonneg (by positivity : 0 ≤ y ^ 2 / 2)] at h1
      simp only [abs_one] at h3
      linarith
    have e1 : Real.exp |y| ≤ |y| ^ 3 * Real.exp |y| := le_mul_of_one_le_left (Real.exp_pos _).le hy3
    have e2 : |y| ^ 3 ≤ |y| ^ 3 * Real.exp |y| := le_mul_of_one_le_right (by positivity) he1
    linarith
lemma tele_pow_le_exp (x σ : ℝ) (hx : 0 ≤ x) (hσ : 0 < σ) (k : ℕ) :
    x ^ k ≤ (Nat.factorial k) * σ ^ k * Real.exp (x / σ) := by
  have h := Real.pow_div_factorial_le_exp (x / σ) (div_nonneg hx hσ.le) k
  rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h
  calc x ^ k ≤ Real.exp (x / σ) * (σ ^ k * (Nat.factorial k)) := h
    _ = _ := by ring
lemma tele_rho_bound (σ σm Cb d β : ℝ) (hσ : 0 < σ) (hσm : σ ≤ σm) (hCb : 0 ≤ Cb)
    (hβ : |β| ≤ Cb * σ ^ 2) :
    |Real.exp (d + β) - 1 - (d + β) - d ^ 2 / 2| ≤
      (16 * (6 + (Cb * σm) ^ 3) * Real.exp (Cb * σm ^ 2) + Cb + Cb ^ 2 * σm) * σ ^ 3 *
        Real.exp ((1 / σ + 1) * |d|) := by
  set x := |d| with hx
  have hx0 : 0 ≤ x := abs_nonneg d
  set y := d + β with hy
  have hσm0 : 0 < σm := hσ.trans_le hσm
  set b := Cb * σm with hb
  have hb0 : 0 ≤ b := mul_nonneg hCb hσm0.le
  have hβσ : |β| ≤ b * σ := by
    calc |β| ≤ Cb * σ ^ 2 := hβ
      _ = Cb * σ * σ := by ring
      _ ≤ Cb * σm * σ := by gcongr
  have hyx : |y| ≤ x + b * σ := (abs_add_le d β).trans (by linarith)
  have hexs : 1 ≤ Real.exp (x / σ) := Real.one_le_exp (div_nonneg hx0 hσ.le)
  have hex : 1 ≤ Real.exp x := Real.one_le_exp hx0
  have hE : Real.exp ((1 / σ + 1) * x) = Real.exp (x / σ) * Real.exp x := by
    rw [← Real.exp_add]; congr 1; field_simp
  have hx3 := tele_pow_le_exp x σ hx0 hσ 3
  norm_num [Nat.factorial] at hx3
  have hbs : 0 ≤ b * σ := mul_nonneg hb0 hσ.le
  have hcube : (x + b * σ) ^ 3 ≤ 4 * (x ^ 3 + (b * σ) ^ 3) := by
    nlinarith [mul_nonneg (add_nonneg hx0 hbs) (sq_nonneg (x - b * σ))]
  have hσ3 : 0 ≤ σ ^ 3 := pow_nonneg hσ.le 3
  have hb3 : 0 ≤ b ^ 3 := pow_nonneg hb0 3
  have hy3 : |y| ^ 3 ≤ 4 * (6 + b ^ 3) * σ ^ 3 * Real.exp (x / σ) := by
    have h1 : |y| ^ 3 ≤ (x + b * σ) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hyx 3
    have h5 : b ^ 3 * σ ^ 3 ≤ b ^ 3 * σ ^ 3 * Real.exp (x / σ) :=
      le_mul_of_one_le_right (mul_nonneg hb3 hσ3) hexs
    have h6 : (b * σ) ^ 3 = b ^ 3 * σ ^ 3 := mul_pow b σ 3
    have h7 : 4 * (6 + b ^ 3) * σ ^ 3 * Real.exp (x / σ) =
        4 * (6 * σ ^ 3 * Real.exp (x / σ) + b ^ 3 * σ ^ 3 * Real.exp (x / σ)) := by ring
    rw [h7]
    linarith
  have hey : Real.exp |y| ≤ Real.exp x * Real.exp (Cb * σm ^ 2) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2
    have : b * σ ≤ Cb * σm ^ 2 := by
      calc b * σ ≤ b * σm := mul_le_mul_of_nonneg_left hσm hb0
        _ = Cb * σm ^ 2 := by rw [hb]; ring
    linarith
  have hg := tele_g_bound y
  have hgb : |Real.exp y - 1 - y - y ^ 2 / 2| ≤
      16 * (6 + b ^ 3) * Real.exp (Cb * σm ^ 2) * σ ^ 3 * (Real.exp (x / σ) * Real.exp x) := by
    have hy3' : 0 ≤ |y| ^ 3 := pow_nonneg (abs_nonneg _) 3
    calc _ ≤ 4 * |y| ^ 3 * Real.exp |y| := hg
      _ ≤ 4 * (4 * (6 + b ^ 3) * σ ^ 3 * Real.exp (x / σ)) *
          (Real.exp x * Real.exp (Cb * σm ^ 2)) := by
          apply mul_le_mul _ hey (Real.exp_pos _).le (by positivity)
          linarith
      _ = _ := by ring
  have hxσ : x ≤ σ * Real.exp (x / σ) := by
    have := Real.add_one_le_exp (x / σ)
    have h2 : x = σ * (x / σ) := by field_simp
    nlinarith
  have hq : |(y ^ 2 - d ^ 2) / 2| ≤ (Cb + Cb ^ 2 * σm) * σ ^ 3 * Real.exp (x / σ) := by
    have hyd : y ^ 2 - d ^ 2 = β * (2 * d + β) := by rw [hy]; ring
    rw [hyd, abs_div, abs_mul, abs_two]
    have h2 : |2 * d + β| ≤ 2 * x + |β| := by
      calc |2 * d + β| ≤ |2 * d| + |β| := abs_add_le _ _
        _ = 2 * x + |β| := by rw [abs_mul, abs_two]
    have hβ0 : 0 ≤ |β| := abs_nonneg _
    have hσ4 : σ ^ 4 ≤ σm * σ ^ 3 := by
      have : σ ^ 4 = σ * σ ^ 3 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hσm hσ3
    have hCb2 : 0 ≤ Cb ^ 2 := sq_nonneg _
    have h5 : (Cb * σ ^ 2) ^ 2 / 2 ≤ Cb ^ 2 * σm * σ ^ 3 := by
      have e : (Cb * σ ^ 2) ^ 2 = Cb ^ 2 * σ ^ 4 := by ring
      have := mul_le_mul_of_nonneg_left hσ4 hCb2
      have h0 : 0 ≤ Cb ^ 2 * σ ^ 4 := by positivity
      rw [e]; nlinarith
    have h6 : Cb ^ 2 * σm * σ ^ 3 ≤ Cb ^ 2 * σm * σ ^ 3 * Real.exp (x / σ) :=
      le_mul_of_one_le_right (mul_nonneg (mul_nonneg hCb2 hσm0.le) hσ3) hexs
    have h8 : |β| * x ≤ Cb * σ ^ 2 * (σ * Real.exp (x / σ)) :=
      mul_le_mul hβ hxσ hx0 (mul_nonneg hCb (sq_nonneg _))
    have h9 : |β| ^ 2 ≤ (Cb * σ ^ 2) ^ 2 := pow_le_pow_left₀ hβ0 hβ 2
    have h10 : Cb * σ ^ 2 * (σ * Real.exp (x / σ)) = Cb * σ ^ 3 * Real.exp (x / σ) := by ring
    calc |β| * |2 * d + β| / 2 ≤ |β| * (2 * x + |β|) / 2 := by
          have := mul_le_mul_of_nonneg_left h2 hβ0; linarith
      _ = |β| * x + |β| ^ 2 / 2 := by ring
      _ ≤ (Cb + Cb ^ 2 * σm) * σ ^ 3 * Real.exp (x / σ) := by
          have e2 : (Cb + Cb ^ 2 * σm) * σ ^ 3 * Real.exp (x / σ) =
              Cb * σ ^ 3 * Real.exp (x / σ) + Cb ^ 2 * σm * σ ^ 3 * Real.exp (x / σ) := by ring
          rw [e2]; linarith
  have hsplit : Real.exp y - 1 - y - d ^ 2 / 2 =
      (Real.exp y - 1 - y - y ^ 2 / 2) + (y ^ 2 - d ^ 2) / 2 := by ring
  rw [hsplit, hE]
  refine (abs_add_le _ _).trans ?_
  have hA0 : 0 ≤ (Cb + Cb ^ 2 * σm) * σ ^ 3 :=
    mul_nonneg (add_nonneg hCb (mul_nonneg (sq_nonneg _) hσm0.le)) hσ3
  have hE1 : Real.exp (x / σ) ≤ Real.exp (x / σ) * Real.exp x :=
    le_mul_of_one_le_right (Real.exp_pos _).le hex
  have h7 : (Cb + Cb ^ 2 * σm) * σ ^ 3 * Real.exp (x / σ) ≤
      (Cb + Cb ^ 2 * σm) * σ ^ 3 * (Real.exp (x / σ) * Real.exp x) :=
    mul_le_mul_of_nonneg_left hE1 hA0
  have e3 : (16 * (6 + b ^ 3) * Real.exp (Cb * σm ^ 2) + Cb + Cb ^ 2 * σm) * σ ^ 3 *
      (Real.exp (x / σ) * Real.exp x) =
      16 * (6 + b ^ 3) * Real.exp (Cb * σm ^ 2) * σ ^ 3 * (Real.exp (x / σ) * Real.exp x) +
      (Cb + Cb ^ 2 * σm) * σ ^ 3 * (Real.exp (x / σ) * Real.exp x) := by ring
  rw [e3]
  linarith [hgb, hq, h7]
lemma tele_Zm_bound (σ d q : ℝ) (hσ : 0 < σ) (hq0 : 0 ≤ q) (hq : q ≤ σ ^ 2) :
    |d ^ 2 - q| ≤ 3 * σ ^ 2 * Real.exp ((1 / σ + 1) * |d|) := by
  have hx := tele_pow_le_exp |d| σ (abs_nonneg d) hσ 2
  norm_num [Nat.factorial] at hx
  have he1 : Real.exp (|d| / σ) ≤ Real.exp ((1 / σ + 1) * |d|) := by
    apply Real.exp_le_exp.2
    have : (1 / σ + 1) * |d| = |d| / σ + |d| := by ring
    rw [this]; linarith [abs_nonneg d]
  have hexs : 1 ≤ Real.exp (|d| / σ) := Real.one_le_exp (div_nonneg (abs_nonneg _) hσ.le)
  have hd2 : 0 ≤ d ^ 2 := sq_nonneg d
  have hσ2 : 0 ≤ σ ^ 2 := sq_nonneg σ
  have h1 : σ ^ 2 ≤ σ ^ 2 * Real.exp (|d| / σ) := le_mul_of_one_le_right hσ2 hexs
  have h2 : σ ^ 2 * Real.exp (|d| / σ) ≤ σ ^ 2 * Real.exp ((1 / σ + 1) * |d|) :=
    mul_le_mul_of_nonneg_left he1 hσ2
  rw [abs_le]; constructor <;> nlinarith
lemma tele_sum_pow (N p : ℕ) (hp : 1 ≤ p) (z : ℕ → ℝ) :
    (∑ j ∈ Finset.range N, z j) ^ (2 * p) ≤ (N : ℝ) ^ (2 * p - 1) * ∑ j ∈ Finset.range N, z j ^ (2 * p) := by
  have hev : Even (2 * p) := even_two_mul p
  have h1 : (∑ j ∈ Finset.range N, z j) ^ (2 * p) ≤ (∑ j ∈ Finset.range N, |z j|) ^ (2 * p) := by
    rw [← hev.pow_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) _
  have h2 := pow_sum_div_card_le_sum_pow (s := Finset.range N) (f := fun j => |z j|)
    (fun _ _ => abs_nonneg _) (2 * p - 1)
  have he : 2 * p - 1 + 1 = 2 * p := by omega
  rw [he, Finset.card_range] at h2
  have h3 : ∑ j ∈ Finset.range N, |z j| ^ (2 * p) = ∑ j ∈ Finset.range N, z j ^ (2 * p) :=
    Finset.sum_congr rfl fun j _ => hev.pow_abs (z j)
  rw [h3] at h2
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp only [Finset.range_zero, Finset.sum_empty, mul_zero]
    exact le_of_eq (zero_pow (by omega))
  · have hNp : (0 : ℝ) < (N : ℝ) ^ (2 * p - 1) := by positivity
    rw [div_le_iff₀ hNp] at h2
    linarith
section prob
variable [IsProbabilityMeasure Q]
lemma tele_int_of_lint (f : Ω → ℝ) (hf : AEStronglyMeasurable f Q) (h0 : ∀ ω, 0 ≤ f ω)
    (h : ∫⁻ ω, ENNReal.ofReal (f ω) ∂Q < ⊤) : Integrable f Q :=
  ⟨hf, (hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)).2 h⟩
lemma tele_memLp2 (f : Ω → ℝ) (hf : AEStronglyMeasurable f Q)
    (h : ∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂Q < ⊤) : MemLp f 2 Q :=
  (memLp_two_iff_integrable_sq hf).2
    (tele_int_of_lint _ (hf.pow 2) (fun ω => sq_nonneg _) h)
lemma tele_rpow_le (z q : ℝ) (k : ℕ) (hq2 : 2 ≤ q) (hqk : q ≤ 2 * k) :
    |z| ^ q ≤ z ^ 2 + z ^ (2 * k) := by
  have hev : Even (2 * k) := even_two_mul k
  rcases le_total |z| 1 with h | h
  · have h1 : |z| ^ q ≤ |z| ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) h (by norm_num) hq2
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs] at h1
    have := hev.pow_nonneg z
    linarith
  · have h1 : |z| ^ q ≤ |z| ^ (((2 * k : ℕ)) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h (by push_cast; exact hqk)
    rw [Real.rpow_natCast, hev.pow_abs] at h1
    nlinarith [sq_nonneg z]
lemma tele_young_int (Y Z : Ω → ℝ) (m1 q : ℝ) (hpq : m1.HolderConjugate q) (k : ℕ)
    (hq2 : 2 ≤ q) (hqk : q ≤ 2 * k) (hY0 : ∀ ω, 0 ≤ Y ω) (hYm : AEStronglyMeasurable Y Q)
    (hYi : Integrable (fun ω => Y ω ^ m1) Q) (hZm : AEStronglyMeasurable Z Q)
    (hZ2 : ∫⁻ ω, ENNReal.ofReal (Z ω ^ 2) ∂Q < ⊤)
    (hZk : ∫⁻ ω, ENNReal.ofReal (Z ω ^ (2 * k)) ∂Q < ⊤) :
    Integrable (fun ω => Y ω * Z ω) Q := by
  have i2 := tele_int_of_lint _ (hZm.pow 2) (fun ω => sq_nonneg _) hZ2
  have ik := tele_int_of_lint _ (hZm.pow (2 * k)) (fun ω => (even_two_mul k).pow_nonneg _) hZk
  refine Integrable.mono' (hYi.add (i2.add ik)) (hYm.mul hZm) (ae_of_all _ fun ω => ?_)
  have hy := Real.young_inequality_of_nonneg (hY0 ω) (abs_nonneg (Z ω)) hpq
  have hm1 : 1 < m1 := hpq.lt
  have hq1 : 1 < q := hpq.symm.lt
  have hYp : 0 ≤ Y ω ^ m1 := Real.rpow_nonneg (hY0 ω) _
  have hZp : 0 ≤ |Z ω| ^ q := Real.rpow_nonneg (abs_nonneg _) _
  have h1 : Y ω ^ m1 / m1 ≤ Y ω ^ m1 := div_le_self hYp hm1.le
  have h2 : |Z ω| ^ q / q ≤ |Z ω| ^ q := div_le_self hZp hq1.le
  have h3 := tele_rpow_le (Z ω) q k hq2 hqk
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hY0 ω)]
  simp only [Pi.add_apply, Pi.pow_apply]
  linarith
lemma tele_orth (s : Set.Icc (0 : ℝ) T) (U Zf : Ω → ℝ) (hU : StronglyMeasurable[𝓕 s] U)
    (hZ : Integrable Zf Q) (hUZ : Integrable (fun ω => U ω * Zf ω) Q)
    (h : ∀ G, MeasurableSet[𝓕 s] G → ∫ ω in G, Zf ω ∂Q = 0) :
    ∫ ω, U ω * Zf ω ∂Q = 0 := by
  have hce : (0 : Ω → ℝ) =ᵐ[Q] Q[Zf | 𝓕 s] :=
    ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le s) hZ (fun _ _ _ => integrableOn_zero)
      (fun G hG _ => by simp [h G hG]) stronglyMeasurable_zero.aestronglyMeasurable
  have h1 := condExp_mul_of_stronglyMeasurable_left hU hUZ hZ
  calc ∫ ω, U ω * Zf ω ∂Q = ∫ ω, (Q[(fun ω => U ω * Zf ω) | 𝓕 s]) ω ∂Q :=
        (integral_condExp (𝓕.le s)).symm
    _ = ∫ ω, (U * Q[Zf | 𝓕 s]) ω ∂Q := integral_congr_ae h1
    _ = 0 := by
        rw [integral_congr_ae (g := fun _ => (0 : ℝ))]
        · simp
        · filter_upwards [hce] with ω hω
          simp [← hω]
lemma tele_sum_mom (N p : ℕ) (hp : 1 ≤ p) (a : ℕ → Ω → ℝ) (ha : ∀ j, Measurable (a j))
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ j < N, ∫⁻ ω, ENNReal.ofReal (a j ω ^ (2 * p)) ∂Q ≤ ENNReal.ofReal M) :
    ∫⁻ ω, ENNReal.ofReal ((∑ j ∈ Finset.range N, a j ω) ^ (2 * p)) ∂Q ≤
      ENNReal.ofReal ((N : ℝ) ^ (2 * p) * M) := by
  have hev : Even (2 * p) := even_two_mul p
  have hpt : ∀ ω, ENNReal.ofReal ((∑ j ∈ Finset.range N, a j ω) ^ (2 * p)) ≤
      ENNReal.ofReal ((N : ℝ) ^ (2 * p - 1)) *
        ∑ j ∈ Finset.range N, ENNReal.ofReal (a j ω ^ (2 * p)) := by
    intro ω
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hev.pow_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (tele_sum_pow N p hp _)
  calc ∫⁻ ω, ENNReal.ofReal ((∑ j ∈ Finset.range N, a j ω) ^ (2 * p)) ∂Q
      ≤ ∫⁻ ω, ENNReal.ofReal ((N : ℝ) ^ (2 * p - 1)) *
          ∑ j ∈ Finset.range N, ENNReal.ofReal (a j ω ^ (2 * p)) ∂Q := lintegral_mono hpt
    _ = ENNReal.ofReal ((N : ℝ) ^ (2 * p - 1)) *
          ∑ j ∈ Finset.range N, ∫⁻ ω, ENNReal.ofReal (a j ω ^ (2 * p)) ∂Q := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum]
        intro j _
        exact ENNReal.measurable_ofReal.comp ((ha j).pow_const _)
    _ ≤ ENNReal.ofReal ((N : ℝ) ^ (2 * p - 1)) *
          ∑ j ∈ Finset.range N, ENNReal.ofReal M := by
        gcongr with j hj
        exact hb j (Finset.mem_range.1 hj)
    _ = ENNReal.ofReal ((N : ℝ) ^ (2 * p) * M) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have : (N : ℝ) ^ (2 * p) = (N : ℝ) ^ (2 * p - 1) * N := by
          rw [← pow_succ]; congr 1; omega
        rw [this]; ring
lemma tele_cs (f : Ω → ℝ) (hf : Measurable f) (k : ℕ) (hk : 1 ≤ k) :
    ∫⁻ ω, ENNReal.ofReal (f ω ^ (2 * k)) ∂Q ≤
      (∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂Q) ^ (1 / (2 : ℝ)) *
        (∫⁻ ω, ENNReal.ofReal (f ω ^ (2 * (2 * k - 1))) ∂Q) ^ (1 / (2 : ℝ)) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq Q Real.HolderConjugate.two_two
    (f := fun ω => ENNReal.ofReal |f ω|) (g := fun ω => ENNReal.ofReal (|f ω| ^ (2 * k - 1)))
    (ENNReal.measurable_ofReal.comp hf.abs).aemeasurable
    (ENNReal.measurable_ofReal.comp (hf.abs.pow_const _)).aemeasurable
  have e1 : ∀ ω, ENNReal.ofReal (f ω ^ (2 * k)) =
      (fun ω => ENNReal.ofReal |f ω|) ω * (fun ω => ENNReal.ofReal (|f ω| ^ (2 * k - 1))) ω := by
    intro ω
    simp only
    rw [← ENNReal.ofReal_mul (abs_nonneg _), ← pow_succ', show 2 * k - 1 + 1 = 2 * k by omega,
      (even_two_mul k).pow_abs]
  have e2 : ∀ ω, ENNReal.ofReal |f ω| ^ (2 : ℝ) = ENNReal.ofReal (f ω ^ 2) := by
    intro ω
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  have e3 : ∀ ω, ENNReal.ofReal (|f ω| ^ (2 * k - 1)) ^ (2 : ℝ) =
      ENNReal.ofReal (f ω ^ (2 * (2 * k - 1))) := by
    intro ω
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul,
      mul_comm (2 * k - 1) 2, (even_two_mul _).pow_abs]
  simp only [Pi.mul_apply] at h
  simp only [e2, e3] at h
  calc ∫⁻ ω, ENNReal.ofReal (f ω ^ (2 * k)) ∂Q
      = ∫⁻ ω, ENNReal.ofReal |f ω| * ENNReal.ofReal (|f ω| ^ (2 * k - 1)) ∂Q :=
        lintegral_congr fun ω => e1 ω
    _ ≤ _ := h
end prob
lemma tele_msr {t : Set.Icc (0 : ℝ) T} {f : Ω → ℝ} (h : StronglyMeasurable[𝓕 t] f) :
    Measurable f :=
  h.measurable.mono (𝓕.le t) le_rfl
lemma tele_int_mul2 [IsProbabilityMeasure Q] (f g : Ω → ℝ) (hf : AEStronglyMeasurable f Q) (hg : AEStronglyMeasurable g Q)
    (hf2 : ∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂Q < ⊤) (hg2 : ∫⁻ ω, ENNReal.ofReal (g ω ^ 2) ∂Q < ⊤) :
    Integrable (fun ω => f ω * g ω) Q := by
  have i1 := tele_int_of_lint _ (hf.pow 2) (fun ω => sq_nonneg _) hf2
  have i2 := tele_int_of_lint _ (hg.pow 2) (fun ω => sq_nonneg _) hg2
  refine Integrable.mono' (i1.add i2) (hf.mul hg) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  simp only [Pi.add_apply, Pi.pow_apply]
  nlinarith [sq_nonneg (|f ω| - |g ω|), sq_abs (f ω), sq_abs (g ω)]
lemma tele_lint_comb (f g h : Ω → ℝ) (hf : Measurable f) (c : ℝ) (hc : 0 ≤ c)
    (hf0 : ∀ ω, 0 ≤ f ω) (hg0 : ∀ ω, 0 ≤ g ω) (hh : ∀ ω, h ω ≤ c * (f ω + g ω)) (a b : ℝ)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha : ∫⁻ ω, ENNReal.ofReal (f ω) ∂Q ≤ ENNReal.ofReal a)
    (hb : ∫⁻ ω, ENNReal.ofReal (g ω) ∂Q ≤ ENNReal.ofReal b) :
    ∫⁻ ω, ENNReal.ofReal (h ω) ∂Q ≤ ENNReal.ofReal (c * (a + b)) := by
  have hpt : ∀ ω, ENNReal.ofReal (h ω) ≤
      ENNReal.ofReal c * (ENNReal.ofReal (f ω) + ENNReal.ofReal (g ω)) := by
    intro ω
    rw [← ENNReal.ofReal_add (hf0 ω) (hg0 ω), ← ENNReal.ofReal_mul hc]
    exact ENNReal.ofReal_le_ofReal (hh ω)
  calc ∫⁻ ω, ENNReal.ofReal (h ω) ∂Q
      ≤ ∫⁻ ω, ENNReal.ofReal c * (ENNReal.ofReal (f ω) + ENNReal.ofReal (g ω)) ∂Q :=
        lintegral_mono hpt
    _ = ENNReal.ofReal c * (∫⁻ ω, ENNReal.ofReal (f ω) ∂Q + ∫⁻ ω, ENNReal.ofReal (g ω) ∂Q) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left (f := fun ω => ENNReal.ofReal (f ω))
            (ENNReal.measurable_ofReal.comp hf)]
    _ ≤ ENNReal.ofReal c * (ENNReal.ofReal a + ENNReal.ofReal b) := by gcongr
    _ = ENNReal.ofReal (c * (a + b)) := by
        rw [← ENNReal.ofReal_add ha0 hb0, ← ENNReal.ofReal_mul hc]
namespace TeleData
variable {D : MD T 𝓕 Q} (X : TeleData D)
noncomputable def Kρ : ℝ :=
  16 * (6 + (X.Cb * X.σm) ^ 3) * Real.exp (X.Cb * X.σm ^ 2) + X.Cb + X.Cb ^ 2 * X.σm
lemma Kρ_nonneg : 0 ≤ X.Kρ := by
  unfold Kρ; have := X.Cb_nonneg; have := X.σm_nonneg; positivity
lemma vpT_eq (n : ℕ) : X.vp * T = 2 ^ n * X.σ n ^ 2 := by
  rw [X.σ_sq]; unfold hh; field_simp
lemma σsq_tendsto : Tendsto (fun n => X.σ n ^ 2) atTop (𝓝 0) := by
  have h : (fun n => X.σ n ^ 2) = fun n => X.vp * T * (1 / 2 : ℝ) ^ n := by
    funext n; rw [X.σ_sq]; unfold hh; rw [div_pow, one_pow]; ring
  rw [h]
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).const_mul (X.vp * T)
  simpa using this
lemma W_pos (t : Set.Icc (0 : ℝ) T) (ω : Ω) : 0 < X.W t ω := Real.exp_pos _
lemma μ_nonneg (n : ℕ) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ (1 / X.σ n + 1) * x :=
  mul_nonneg (add_nonneg (one_div_nonneg.2 (X.σ_pos n).le) zero_le_one) hx
lemma ρ_bd (n j : ℕ) (hj : j < 2 ^ n) (ω : Ω) :
    |X.W (D.grid n j) ω * X.ρ n j ω| ≤ (X.Kρ * X.σ n ^ 3) * X.W (D.grid n j) ω *
      Real.exp ((1 / X.σ n + 1) * |X.dI n j ω|) := by
  have hβ := X.Dl_sub_dI n j hj ω
  have hb := tele_rho_bound (X.σ n) X.σm X.Cb (X.dI n j ω) (X.Dl n j ω - X.dI n j ω)
    (X.σ_pos n) (X.σ_le n) X.Cb_nonneg hβ
  have e1 : X.dI n j ω + (X.Dl n j ω - X.dI n j ω) = X.Dl n j ω := by ring
  rw [e1] at hb
  have e : X.ρ n j ω = Real.exp (X.Dl n j ω) - 1 - X.Dl n j ω - X.dI n j ω ^ 2 / 2 := by
    simp only [ρ, E, Zm]; rw [X.Dl_eq n j ω]; ring
  have hW := X.W_pos (D.grid n j) ω
  rw [e, abs_mul, abs_of_pos hW]
  calc X.W (D.grid n j) ω * |Real.exp (X.Dl n j ω) - 1 - X.Dl n j ω - X.dI n j ω ^ 2 / 2|
      ≤ X.W (D.grid n j) ω * ((16 * (6 + (X.Cb * X.σm) ^ 3) * Real.exp (X.Cb * X.σm ^ 2) +
          X.Cb + X.Cb ^ 2 * X.σm) * X.σ n ^ 3 * Real.exp ((1 / X.σ n + 1) * |X.dI n j ω|)) :=
        mul_le_mul_of_nonneg_left hb hW.le
    _ = _ := by unfold Kρ; ring
lemma Zm_bd (n j : ℕ) (hj : j < 2 ^ n) (ω : Ω) :
    |X.W (D.grid n j) ω * X.Zm n j ω| ≤ (3 * X.σ n ^ 2) * X.W (D.grid n j) ω *
      Real.exp ((1 / X.σ n + 1) * |X.dI n j ω|) := by
  have hq : X.Qc n j ω ≤ X.σ n ^ 2 := by rw [X.σ_sq]; exact X.Qc_le n j hj ω
  have hb := tele_Zm_bound (X.σ n) (X.dI n j ω) (X.Qc n j ω) (X.σ_pos n) (X.Qc_nonneg n j ω) hq
  have hW := X.W_pos (D.grid n j) ω
  rw [abs_mul, abs_of_pos hW]
  calc X.W (D.grid n j) ω * |X.Zm n j ω|
      ≤ X.W (D.grid n j) ω * (3 * X.σ n ^ 2 * Real.exp ((1 / X.σ n + 1) * |X.dI n j ω|)) :=
        mul_le_mul_of_nonneg_left hb hW.le
    _ = _ := by ring
lemma E_bd (n j : ℕ) (hj : j < 2 ^ n) (ω : Ω) :
    |X.W (D.grid n j) ω * X.E n j ω| ≤ (X.Kρ * X.σ n ^ 3 + 3 * X.σ n ^ 2) *
      X.W (D.grid n j) ω * Real.exp ((1 / X.σ n + 1) * |X.dI n j ω|) := by
  have h1 := X.ρ_bd n j hj ω
  have h2 := X.Zm_bd n j hj ω
  have e : X.W (D.grid n j) ω * X.E n j ω = X.W (D.grid n j) ω * X.ρ n j ω +
      (1 / 2) * (X.W (D.grid n j) ω * X.Zm n j ω) := by simp only [ρ]; ring
  rw [e]
  have h3 := abs_add_le (X.W (D.grid n j) ω * X.ρ n j ω) ((1 / 2) * (X.W (D.grid n j) ω * X.Zm n j ω))
  rw [abs_mul (1 / 2 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h3
  have hW := X.W_pos (D.grid n j) ω
  have h4 : 0 ≤ 3 * X.σ n ^ 2 * X.W (D.grid n j) ω * Real.exp ((1 / X.σ n + 1) * |X.dI n j ω|) :=
    mul_nonneg (mul_nonneg (by positivity) hW.le) (Real.exp_pos _).le
  have e2 : (X.Kρ * X.σ n ^ 3 + 3 * X.σ n ^ 2) * X.W (D.grid n j) ω *
      Real.exp ((1 / X.σ n + 1) * |X.dI n j ω|) =
      X.Kρ * X.σ n ^ 3 * X.W (D.grid n j) ω * Real.exp ((1 / X.σ n + 1) * |X.dI n j ω|) +
      3 * X.σ n ^ 2 * X.W (D.grid n j) ω * Real.exp ((1 / X.σ n + 1) * |X.dI n j ω|) := by ring
  rw [e2]
  linarith
lemma L_bd (n j : ℕ) (hj : j < 2 ^ n) (ω : Ω) :
    |X.W (D.grid n j) ω * X.L n j ω| ≤ (X.σ n + X.CV) * X.W (D.grid n j) ω *
      Real.exp ((1 / X.σ n + 1) * |X.dI n j ω|) := by
  have hσ := X.σ_pos n
  have hW := X.W_pos (D.grid n j) ω
  have h1 := tele_pow_le_exp |X.dI n j ω| (X.σ n) (abs_nonneg _) hσ 1
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, one_mul] at h1
  have hμ : Real.exp (|X.dI n j ω| / X.σ n) ≤ Real.exp ((1 / X.σ n + 1) * |X.dI n j ω|) := by
    apply Real.exp_le_exp.2
    have : (1 / X.σ n + 1) * |X.dI n j ω| = |X.dI n j ω| / X.σ n + |X.dI n j ω| := by ring
    rw [this]; linarith [abs_nonneg (X.dI n j ω)]
  have he1 : 1 ≤ Real.exp ((1 / X.σ n + 1) * |X.dI n j ω|) :=
    Real.one_le_exp (X.μ_nonneg n _ (abs_nonneg _))
  have hCV := X.CV_nonneg
  have hK := X.K_abs n j hj ω
  have hcK : |X.c * X.K n j ω| ≤ X.CV := by
    rw [abs_mul]; unfold CV
    have := X.hh_le n
    have h0 : 0 ≤ |X.c| := abs_nonneg _
    calc |X.c| * |X.K n j ω| ≤ |X.c| * (|X.Cg| * X.hh n) := mul_le_mul_of_nonneg_left hK h0
      _ ≤ |X.c| * (|X.Cg| * T) := by gcongr
      _ = _ := by ring
  have hL : |X.L n j ω| ≤ |X.dI n j ω| + X.CV := by
    have := abs_sub (X.dI n j ω) (X.c * X.K n j ω)
    simp only [L]; linarith
  have key : |X.L n j ω| ≤ (X.σ n + X.CV) * Real.exp ((1 / X.σ n + 1) * |X.dI n j ω|) := by
    have a1 : X.σ n * Real.exp (|X.dI n j ω| / X.σ n) ≤
        X.σ n * Real.exp ((1 / X.σ n + 1) * |X.dI n j ω|) := mul_le_mul_of_nonneg_left hμ hσ.le
    have a2 : X.CV ≤ X.CV * Real.exp ((1 / X.σ n + 1) * |X.dI n j ω|) :=
      le_mul_of_one_le_right hCV he1
    have e : (X.σ n + X.CV) * Real.exp ((1 / X.σ n + 1) * |X.dI n j ω|) =
        X.σ n * Real.exp ((1 / X.σ n + 1) * |X.dI n j ω|) +
          X.CV * Real.exp ((1 / X.σ n + 1) * |X.dI n j ω|) := by ring
    rw [e]; linarith
  rw [abs_mul, abs_of_pos hW]
  calc X.W (D.grid n j) ω * |X.L n j ω|
      ≤ X.W (D.grid n j) ω * ((X.σ n + X.CV) * Real.exp ((1 / X.σ n + 1) * |X.dI n j ω|)) :=
        mul_le_mul_of_nonneg_left key hW.le
    _ = _ := by ring
lemma W_succ (n j : ℕ) (ω : Ω) : X.W (D.grid n (j + 1)) ω = X.W (D.grid n j) ω +
    X.W (D.grid n j) ω * X.L n j ω + X.W (D.grid n j) ω * X.E n j ω := by
  have h : X.W (D.grid n (j + 1)) ω = X.W (D.grid n j) ω * Real.exp (X.Dl n j ω) := by
    simp only [W, Dl]; rw [← Real.exp_add]; congr 1; ring
  rw [h]; simp only [E]; ring
noncomputable def aZ (n j : ℕ) (ω : Ω) : ℝ := X.W (D.grid n j) ω * X.Zm n j ω
noncomputable def SZ (n J : ℕ) (ω : Ω) : ℝ := ∑ j ∈ Finset.range J, X.aZ n j ω
lemma aZ_sm (n j : ℕ) : StronglyMeasurable[𝓕 (D.grid n (j + 1))] (X.aZ n j) :=
  ((X.W_sm (D.grid n j)).mono (𝓕.mono (tele_grid_mono D n (Nat.le_succ j)))).mul (X.Zm_sm n j)
lemma SZ_sm (n J : ℕ) : StronglyMeasurable[𝓕 (D.grid n J)] (X.SZ n J) := by
  induction J with
  | zero =>
    have : X.SZ n 0 = fun _ => 0 := by funext ω; simp [SZ]
    rw [this]; exact stronglyMeasurable_const
  | succ J ih =>
    have : X.SZ n (J + 1) = fun ω => X.SZ n J ω + X.aZ n J ω := by
      funext ω; simp [SZ, Finset.sum_range_succ]
    rw [this]
    exact (ih.mono (𝓕.mono (tele_grid_mono D n (Nat.le_succ J)))).add (X.aZ_sm n J)
lemma W_meas (t : Set.Icc (0 : ℝ) T) : Measurable (X.W t) := tele_msr (X.W_sm t)
end TeleData
namespace TeleData
variable {D : MD T 𝓕 Q} (X : TeleData D) [IsProbabilityMeasure Q]
lemma W_lint (p : ℕ) (t : Set.Icc (0 : ℝ) T) :
    ∫⁻ ω, ENNReal.ofReal (X.W t ω ^ p) ∂Q < ⊤ :=
  (X.W_pow_le p t).trans_lt ENNReal.ofReal_lt_top
lemma aZ_sq (n j : ℕ) (hj : j < 2 ^ n) :
    ∫⁻ ω, ENNReal.ofReal (X.aZ n j ω ^ 2) ∂Q ≤ ENNReal.ofReal (9 * X.σ n ^ 4 * X.Cm 1) := by
  have h := X.mom 1 n j hj (X.aZ n j) (3 * X.σ n ^ 2) (by positivity) (fun ω => X.Zm_bd n j hj ω)
  have e : (3 * X.σ n ^ 2) ^ (2 * 1) * X.Cm 1 = 9 * X.σ n ^ 4 * X.Cm 1 := by ring
  rw [e] at h
  simpa only [mul_one] using h
lemma SZ_sq (n J : ℕ) (hJ : J ≤ 2 ^ n) :
    Integrable (fun ω => X.SZ n J ω ^ 2) Q ∧
      ∫ ω, X.SZ n J ω ^ 2 ∂Q = ∑ j ∈ Finset.range J, ∫ ω, X.aZ n j ω ^ 2 ∂Q := by
  induction J with
  | zero =>
    have : (fun ω => X.SZ n 0 ω ^ 2) = fun _ => (0 : ℝ) := by funext ω; simp [SZ]
    rw [this]; simp
  | succ J ih =>
    have hJ' : J < 2 ^ n := hJ
    obtain ⟨i1, h1⟩ := ih hJ'.le
    have hSm : Measurable (X.SZ n J) := tele_msr (X.SZ_sm n J)
    have haZm : Measurable (X.aZ n J) := tele_msr (X.aZ_sm n J)
    have hS2 : ∫⁻ ω, ENNReal.ofReal (X.SZ n J ω ^ 2) ∂Q < ⊤ := i1.lintegral_lt_top
    have ha2 : ∫⁻ ω, ENNReal.ofReal (X.aZ n J ω ^ 2) ∂Q < ⊤ :=
      (X.aZ_sq n J hJ').trans_lt ENNReal.ofReal_lt_top
    have i3 : Integrable (fun ω => X.aZ n J ω ^ 2) Q :=
      tele_int_of_lint _ (haZm.pow_const 2).aestronglyMeasurable (fun ω => sq_nonneg _) ha2
    have i2 : Integrable (fun ω => X.SZ n J ω * X.aZ n J ω) Q :=
      tele_int_mul2 _ _ hSm.aestronglyMeasurable haZm.aestronglyMeasurable hS2 ha2
    have hcond := fun G hG => (SI_condiso D X.hφ X.B X.hB X.hI (D.grid n J) (D.grid n (J + 1))
      (tele_grid_mono D n (Nat.le_succ J)) G hG)
    have hZi : Integrable (X.Zm n J) Q := by
      have hQi : Integrable (X.Qc n J) Q := by
        refine (integrable_const (X.σ n ^ 2)).mono' (tele_msr (X.Qc_sm n J)).aestronglyMeasurable
          (ae_of_all _ fun ω => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (X.Qc_nonneg n J ω), X.σ_sq]
        exact X.Qc_le n J hJ' ω
      exact ((hcond Set.univ MeasurableSet.univ).1).sub hQi
    have horth : ∫ ω, X.SZ n J ω * X.aZ n J ω ∂Q = 0 := by
      have := tele_orth (D.grid n J) (fun ω => X.SZ n J ω * X.W (D.grid n J) ω) (X.Zm n J)
        ((X.SZ_sm n J).mul (X.W_sm _)) hZi
        (by simpa only [aZ, mul_assoc] using i2) (fun G hG => (hcond G hG).2.2)
      simpa only [aZ, mul_assoc] using this
    have e : (fun ω => X.SZ n (J + 1) ω ^ 2) = fun ω =>
        (X.SZ n J ω ^ 2 + 2 * (X.SZ n J ω * X.aZ n J ω)) + X.aZ n J ω ^ 2 := by
      funext ω; simp only [SZ, Finset.sum_range_succ]; ring
    rw [e]
    refine ⟨(i1.add (i2.const_mul 2)).add i3, ?_⟩
    rw [integral_add (f := fun ω => X.SZ n J ω ^ 2 + 2 * (X.SZ n J ω * X.aZ n J ω))
      (g := fun ω => X.aZ n J ω ^ 2) (i1.add (i2.const_mul 2)) i3,
      integral_add (f := fun ω => X.SZ n J ω ^ 2) (g := fun ω => 2 * (X.SZ n J ω * X.aZ n J ω))
        i1 (i2.const_mul 2),
      integral_const_mul, horth, h1, Finset.sum_range_succ]
    ring
lemma Xs_sq (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (X.Xs n ω ^ 2) ∂Q ≤
      ENNReal.ofReal (9 * X.Cm 1 * (X.vp * T) * X.σ n ^ 2) := by
  obtain ⟨hi, he⟩ := X.SZ_sq n (2 ^ n) le_rfl
  have hX : X.Xs n = X.SZ n (2 ^ n) := rfl
  rw [hX, ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ω => sq_nonneg _), he]
  apply ENNReal.ofReal_le_ofReal
  have hb : ∀ j ∈ Finset.range (2 ^ n), ∫ ω, X.aZ n j ω ^ 2 ∂Q ≤ 9 * X.σ n ^ 4 * X.Cm 1 := by
    intro j hj
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => sq_nonneg _)
      ((tele_msr (X.aZ_sm n j)).pow_const 2).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by have := X.Cm_pos 1; positivity)
      (X.aZ_sq n j (Finset.mem_range.1 hj))
  refine (Finset.sum_le_sum hb).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, X.vpT_eq n]
  push_cast; ring
lemma Xs_mom (p n : ℕ) (hp : 1 ≤ p) :
    ∫⁻ ω, ENNReal.ofReal (X.Xs n ω ^ (2 * p)) ∂Q ≤
      ENNReal.ofReal (3 ^ (2 * p) * X.Cm p * (X.vp * T) ^ (2 * p)) := by
  have h := tele_sum_mom (Q := Q) (2 ^ n) p hp (fun j ω => X.W (D.grid n j) ω * X.Zm n j ω)
    (fun j => tele_msr (X.aZ_sm n j)) ((3 * X.σ n ^ 2) ^ (2 * p) * X.Cm p)
    (by have := X.Cm_pos p; positivity)
    (fun j hj => X.mom p n j hj _ _ (by positivity) (fun ω => X.Zm_bd n j hj ω))
  refine h.trans (le_of_eq ?_)
  congr 1
  rw [X.vpT_eq n]; push_cast; ring
lemma Ys_mom (p n : ℕ) (hp : 1 ≤ p) :
    ∫⁻ ω, ENNReal.ofReal (X.Ys n ω ^ (2 * p)) ∂Q ≤
      ENNReal.ofReal (X.Kρ ^ (2 * p) * X.Cm p * (X.vp * T) ^ (2 * p) * (X.σ n ^ 2) ^ p) := by
  have hm : ∀ j, Measurable (fun ω => X.W (D.grid n j) ω * X.ρ n j ω) := fun j =>
    (X.W_meas _).mul ((tele_msr (X.E_sm n j)).sub ((tele_msr (X.Zm_sm n j)).const_mul _))
  have h := tele_sum_mom (Q := Q) (2 ^ n) p hp (fun j ω => X.W (D.grid n j) ω * X.ρ n j ω)
    hm ((X.Kρ * X.σ n ^ 3) ^ (2 * p) * X.Cm p)
    (by have := X.Cm_pos p; have := X.Kρ_nonneg; have := X.σ_pos n; positivity)
    (fun j hj => X.mom p n j hj _ _ (mul_nonneg X.Kρ_nonneg (pow_nonneg (X.σ_pos n).le 3))
      (fun ω => X.ρ_bd n j hj ω))
  refine h.trans (le_of_eq ?_)
  congr 1
  rw [X.vpT_eq n]; push_cast; ring
end TeleData
lemma tele_pow2 (a b : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    (a + b) ^ (2 * k) ≤ 2 ^ (2 * k) * (a ^ (2 * k) + b ^ (2 * k)) := by
  have h := tele_sum_pow 2 k hk (fun j => if j = 0 then a else b)
  norm_num [Finset.sum_range_succ] at h
  have h2 : (2 : ℝ) ^ (2 * k - 1) ≤ 2 ^ (2 * k) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : 0 ≤ a ^ (2 * k) + b ^ (2 * k) :=
    add_nonneg ((even_two_mul k).pow_nonneg _) ((even_two_mul k).pow_nonneg _)
  exact h.trans (mul_le_mul_of_nonneg_right h2 h3)
structure TeleY (Y : Ω → ℝ) where
  m1 : ℝ
  q : ℝ
  k : ℕ
  hpq : m1.HolderConjugate q
  hq2 : 2 ≤ q
  hqk : q ≤ 2 * k
  hk : 1 ≤ k
  hY0 : ∀ ω, 0 ≤ Y ω
  hYm : Measurable Y
  hYi : Integrable (fun ω => Y ω ^ m1) Q
lemma TeleY.yint [IsProbabilityMeasure Q] {Y : Ω → ℝ} (H : TeleY (Q := Q) Y) (Z : Ω → ℝ)
    (hZm : Measurable Z) (hZ : ∀ p : ℕ, ∫⁻ ω, ENNReal.ofReal (Z ω ^ (2 * p)) ∂Q < ⊤) :
    Integrable (fun ω => Y ω * Z ω) Q :=
  tele_young_int Y Z H.m1 H.q H.hpq H.k H.hq2 H.hqk H.hY0 H.hYm.aestronglyMeasurable H.hYi
    hZm.aestronglyMeasurable (by simpa only [mul_one] using hZ 1) (hZ H.k)
namespace TeleData
variable {D : MD T 𝓕 Q} (X : TeleData D) [IsProbabilityMeasure Q]
lemma WL_lint (n j : ℕ) (hj : j < 2 ^ n) (p : ℕ) :
    ∫⁻ ω, ENNReal.ofReal ((X.W (D.grid n j) ω * X.L n j ω) ^ (2 * p)) ∂Q < ⊤ :=
  (X.mom p n j hj _ (X.σ n + X.CV) (add_nonneg (X.σ_pos n).le X.CV_nonneg)
    (fun ω => X.L_bd n j hj ω)).trans_lt ENNReal.ofReal_lt_top
lemma WE_lint (n j : ℕ) (hj : j < 2 ^ n) (p : ℕ) :
    ∫⁻ ω, ENNReal.ofReal ((X.W (D.grid n j) ω * X.E n j ω) ^ (2 * p)) ∂Q < ⊤ :=
  (X.mom p n j hj _ _ (add_nonneg (mul_nonneg X.Kρ_nonneg (pow_nonneg (X.σ_pos n).le 3))
    (by positivity)) (fun ω => X.E_bd n j hj ω)).trans_lt ENNReal.ofReal_lt_top
lemma W_t0 : ∀ᵐ ω ∂Q, X.W D.t0 ω = 1 := by
  filter_upwards [SI_zero D X.hI] with ω hω
  have ht : ((D.t0 : Set.Icc (0 : ℝ) T) : ℝ) = 0 := rfl
  simp only [Pi.zero_apply] at hω
  simp [W, V, ht, hω, MD.qv]
lemma foc_lim (Y : Ω → ℝ) (hYm : Measurable Y)
    (hfoc : ∀ (n j : ℕ) (ℓ : Ω → ℝ), StronglyMeasurable[𝓕 (D.grid n j)] ℓ → ∀ L : ℝ,
      (∀ ω, 0 ≤ ℓ ω) → (∀ ω, ℓ ω ≤ L) → ∫ ω, Y ω * ℓ ω * X.L n j ω ∂Q ≤ 0)
    (n j : ℕ) (hint : Integrable (fun ω => Y ω * (X.W (D.grid n j) ω * X.L n j ω)) Q) :
    ∫ ω, Y ω * (X.W (D.grid n j) ω * X.L n j ω) ∂Q ≤ 0 := by
  have hWsm := X.W_sm (D.grid n j)
  have hWpos : ∀ ω, 0 < X.W (D.grid n j) ω := fun ω => X.W_pos _ ω
  have hlim : Tendsto (fun R : ℕ => ∫ ω, Y ω * min (X.W (D.grid n j) ω) (R : ℝ) * X.L n j ω ∂Q)
      atTop (𝓝 (∫ ω, Y ω * (X.W (D.grid n j) ω * X.L n j ω) ∂Q)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun ω => |Y ω * (X.W (D.grid n j) ω * X.L n j ω)|) (fun R => ?_) hint.abs
      (fun R => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
    · exact ((hYm.mul ((tele_msr hWsm).min measurable_const)).mul
        (tele_msr (X.L_sm n j))).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      have h1 : |Y ω * min (X.W (D.grid n j) ω) (R : ℝ) * X.L n j ω| =
          |Y ω| * min (X.W (D.grid n j) ω) (R : ℝ) * |X.L n j ω| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (le_min (hWpos ω).le (Nat.cast_nonneg R))]
      have h2 : |Y ω * (X.W (D.grid n j) ω * X.L n j ω)| =
          |Y ω| * X.W (D.grid n j) ω * |X.L n j ω| := by
        rw [abs_mul, abs_mul, abs_of_pos (hWpos ω), mul_assoc]
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg _)) (abs_nonneg _)
    · apply tendsto_atTop_of_eventually_const (i₀ := ⌈X.W (D.grid n j) ω⌉₊)
      intro R hR
      rw [min_eq_left ((Nat.le_ceil _).trans (Nat.cast_le.2 hR)), mul_assoc]
  exact le_of_tendsto' hlim fun R => hfoc n j (fun ω => min (X.W (D.grid n j) ω) (R : ℝ))
    ((hWsm.measurable.min measurable_const).stronglyMeasurable) R
    (fun ω => le_min (hWpos ω).le (Nat.cast_nonneg R)) (fun ω => min_le_right _ _)
lemma tele_ind (Y : Ω → ℝ) (H : TeleY (Q := Q) Y)
    (hfoc : ∀ (n j : ℕ) (ℓ : Ω → ℝ), StronglyMeasurable[𝓕 (D.grid n j)] ℓ → ∀ L : ℝ,
      (∀ ω, 0 ≤ ℓ ω) → (∀ ω, ℓ ω ≤ L) → ∫ ω, Y ω * ℓ ω * X.L n j ω ∂Q ≤ 0)
    (n J : ℕ) (hJ : J ≤ 2 ^ n) :
    ∫ ω, Y ω * X.W (D.grid n J) ω ∂Q ≤ ∫ ω, Y ω * X.W (D.grid n 0) ω ∂Q +
      ∑ j ∈ Finset.range J, ∫ ω, Y ω * (X.W (D.grid n j) ω * X.E n j ω) ∂Q := by
  induction J with
  | zero => simp
  | succ J ih =>
    have hJ' : J < 2 ^ n := hJ
    have iW := H.yint _ (X.W_meas (D.grid n J)) (fun p => X.W_lint (2 * p) _)
    have iL := H.yint _ ((X.W_meas _).mul (tele_msr (X.L_sm n J))) (X.WL_lint n J hJ')
    have iE := H.yint _ ((X.W_meas _).mul (tele_msr (X.E_sm n J))) (X.WE_lint n J hJ')
    have hL := X.foc_lim Y H.hYm hfoc n J iL
    have e : (fun ω => Y ω * X.W (D.grid n (J + 1)) ω) = fun ω =>
        (Y ω * X.W (D.grid n J) ω + Y ω * (X.W (D.grid n J) ω * X.L n J ω)) +
          Y ω * (X.W (D.grid n J) ω * X.E n J ω) := by
      funext ω; rw [X.W_succ n J ω]; ring
    rw [e, integral_add (f := fun ω => Y ω * X.W (D.grid n J) ω +
        Y ω * (X.W (D.grid n J) ω * X.L n J ω))
      (g := fun ω => Y ω * (X.W (D.grid n J) ω * X.E n J ω)) (iW.add iL) iE,
      integral_add (f := fun ω => Y ω * X.W (D.grid n J) ω)
        (g := fun ω => Y ω * (X.W (D.grid n J) ω * X.L n J ω)) iW iL, Finset.sum_range_succ]
    linarith [ih hJ'.le]
lemma ρ_meas (n j : ℕ) : Measurable (X.ρ n j) := by
  show Measurable fun ω => X.E n j ω - (1 / 2) * X.Zm n j ω
  exact (tele_msr (X.E_sm n j)).sub ((tele_msr (X.Zm_sm n j)).const_mul _)
lemma Ys_meas (n : ℕ) : Measurable (X.Ys n) :=
  Finset.measurable_sum _ fun j _ => (X.W_meas _).mul (X.ρ_meas n j)
lemma Xs_meas (n : ℕ) : Measurable (X.Xs n) :=
  Finset.measurable_sum _ fun j _ => tele_msr (X.aZ_sm n j)
lemma R_meas (n : ℕ) : Measurable (X.R n) :=
  Finset.measurable_sum _ fun j _ => (X.W_meas _).mul (tele_msr (X.E_sm n j))
theorem tele_core (Y : Ω → ℝ) (hYm : Measurable Y) (hY0 : ∀ ω, 0 ≤ Y ω) (m : ℝ) (hm : 1 < m)
    (hYlp : ∫⁻ ω, ENNReal.ofReal (Y ω) ^ m ∂Q < ⊤)
    (hfoc : ∀ (n j : ℕ) (ℓ : Ω → ℝ), StronglyMeasurable[𝓕 (D.grid n j)] ℓ → ∀ L : ℝ,
      (∀ ω, 0 ≤ ℓ ω) → (∀ ω, ℓ ω ≤ L) → ∫ ω, Y ω * ℓ ω * X.L n j ω ∂Q ≤ 0) :
    ∫⁻ ω, ENNReal.ofReal (Y ω * X.W D.tT ω) ∂Q ≤ ∫⁻ ω, ENNReal.ofReal (Y ω) ∂Q := by
  have hm1 : 1 < min m 2 := lt_min hm (by norm_num)
  have hm12 : min m 2 ≤ 2 := min_le_right _ _
  have hm1m : min m 2 ≤ m := min_le_left _ _
  have hpq : (min m 2).HolderConjugate (Real.conjExponent (min m 2)) :=
    Real.HolderConjugate.conjExponent hm1
  have hq2 : 2 ≤ Real.conjExponent (min m 2) := by
    rw [Real.conjExponent, le_div_iff₀ (by linarith)]; linarith
  have hqk' : Real.conjExponent (min m 2) ≤ ⌈Real.conjExponent (min m 2)⌉₊ := Nat.le_ceil _
  have hk : 1 ≤ ⌈Real.conjExponent (min m 2)⌉₊ := by
    have : (1 : ℝ) ≤ ⌈Real.conjExponent (min m 2)⌉₊ := by linarith
    exact_mod_cast this
  have hqk : Real.conjExponent (min m 2) ≤ 2 * (⌈Real.conjExponent (min m 2)⌉₊ : ℝ) := by
    have : (0 : ℝ) ≤ ⌈Real.conjExponent (min m 2)⌉₊ := Nat.cast_nonneg _
    linarith
  set q := Real.conjExponent (min m 2) with hqdef
  set k := ⌈q⌉₊ with hkdef
  set m1 := min m 2 with hm1def
  have hYmp : Integrable (fun ω => Y ω ^ m) Q := by
    refine tele_int_of_lint _ (hYm.pow_const m).aestronglyMeasurable
      (fun ω => Real.rpow_nonneg (hY0 ω) _) ?_
    have e : ∀ ω, ENNReal.ofReal (Y ω ^ m) = ENNReal.ofReal (Y ω) ^ m := fun ω =>
      (ENNReal.ofReal_rpow_of_nonneg (hY0 ω) (by linarith)).symm
    simp_rw [e]; exact hYlp
  have hYi : Integrable (fun ω => Y ω ^ m1) Q := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hYmp)
      (hYm.pow_const m1).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hY0 ω) _)]
    have h0 : 0 ≤ Y ω ^ m := Real.rpow_nonneg (hY0 ω) _
    simp only [Pi.add_apply]
    rcases le_total (Y ω) 1 with h | h
    · have := Real.rpow_le_one (hY0 ω) h (by linarith : (0 : ℝ) ≤ m1)
      linarith
    · have := Real.rpow_le_rpow_of_exponent_le h hm1m
      linarith
  let H : TeleY (Q := Q) Y := ⟨m1, q, k, hpq, hq2, hqk, hk, hY0, hYm, hYi⟩
  have hYint : Integrable Y Q := by
    have := H.yint (fun _ => 1) measurable_const (fun p => by simp)
    simpa using this
  have hYR : ∀ n, Integrable (fun ω => Y ω * X.R n ω) Q := by
    intro n
    refine (integrable_finsetSum (Finset.range (2 ^ n)) fun j hj =>
      H.yint _ ((X.W_meas _).mul (tele_msr (X.E_sm n j)))
        (X.WE_lint n j (Finset.mem_range.1 hj))).congr (ae_of_all _ fun ω => ?_)
    simp only [R, Finset.mul_sum, Pi.mul_apply]
  have hstep : ∀ n, ∫ ω, Y ω * X.W D.tT ω ∂Q ≤ ∫ ω, Y ω ∂Q + ∫ ω, Y ω * X.R n ω ∂Q := by
    intro n
    have h := X.tele_ind Y H hfoc n (2 ^ n) le_rfl
    rw [tele_grid_top] at h
    have h0 : ∫ ω, Y ω * X.W (D.grid n 0) ω ∂Q = ∫ ω, Y ω ∂Q := by
      rw [tele_grid_zero]
      refine integral_congr_ae ?_
      filter_upwards [X.W_t0] with ω hω
      rw [hω, mul_one]
    have hR : ∫ ω, Y ω * X.R n ω ∂Q = ∑ j ∈ Finset.range (2 ^ n),
        ∫ ω, Y ω * (X.W (D.grid n j) ω * X.E n j ω) ∂Q := by
      rw [← integral_finsetSum]
      · congr 1; funext ω; simp only [R, Finset.mul_sum, Pi.mul_apply]
      · intro j hj
        exact H.yint _ ((X.W_meas _).mul (tele_msr (X.E_sm n j)))
          (X.WE_lint n j (Finset.mem_range.1 hj))
    rw [h0, ← hR] at h
    exact h
  set u : ℕ → ℝ := fun n => 2 * (X.Kρ ^ (2 * 1) * X.Cm 1 * (X.vp * T) ^ (2 * 1) *
    (X.σ n ^ 2) ^ 1 + 9 * X.Cm 1 * (X.vp * T) * X.σ n ^ 2) with hudef
  set C2 : ℝ := 3 ^ (2 * (2 * k - 1)) * X.Cm (2 * k - 1) * (X.vp * T) ^ (2 * (2 * k - 1))
    with hC2def
  set v : ℕ → ℝ := fun n => 2 ^ (2 * k) * (X.Kρ ^ (2 * k) * X.Cm k * (X.vp * T) ^ (2 * k) *
    (X.σ n ^ 2) ^ k + (9 * X.Cm 1 * (X.vp * T) * X.σ n ^ 2) ^ (1 / (2 : ℝ)) *
      C2 ^ (1 / (2 : ℝ))) with hvdef
  have hvpT : 0 ≤ X.vp * T := by have := X.vp_pos; have := D.hT; positivity
  have hCm1 := X.Cm_pos 1
  have hCmk := X.Cm_pos k
  have hC20 : 0 ≤ C2 := by have := X.Cm_pos (2 * k - 1); positivity
  have hKρ := X.Kρ_nonneg
  have hA0 : ∀ n, 0 ≤ X.Kρ ^ (2 * 1) * X.Cm 1 * (X.vp * T) ^ (2 * 1) * (X.σ n ^ 2) ^ 1 := by
    intro n; positivity
  have hB0 : ∀ n, 0 ≤ 9 * X.Cm 1 * (X.vp * T) * X.σ n ^ 2 := by intro n; positivity
  have hu0 : ∀ n, 0 ≤ u n := fun n => by
    simp only [hudef]; have := hA0 n; have := hB0 n; positivity
  have hv0 : ∀ n, 0 ≤ v n := fun n => by
    simp only [hvdef]; have := hB0 n; positivity
  have hu : ∀ n, ∫⁻ ω, ENNReal.ofReal (X.R n ω ^ 2) ∂Q ≤ ENNReal.ofReal (u n) := by
    intro n
    refine tele_lint_comb (fun ω => X.Ys n ω ^ (2 * 1)) (fun ω => X.Xs n ω ^ 2)
      (fun ω => X.R n ω ^ 2) ((X.Ys_meas n).pow_const _) 2 (by norm_num)
      (fun ω => (even_two_mul 1).pow_nonneg _) (fun ω => sq_nonneg _) (fun ω => ?_) _ _
      (hA0 n) (hB0 n) (X.Ys_mom 1 n le_rfl) (X.Xs_sq n)
    rw [X.R_eq]
    norm_num
    nlinarith [sq_nonneg (X.Ys n ω - X.Xs n ω / 2), sq_nonneg (X.Xs n ω)]
  have hXk : ∀ n, ∫⁻ ω, ENNReal.ofReal (X.Xs n ω ^ (2 * k)) ∂Q ≤
      ENNReal.ofReal ((9 * X.Cm 1 * (X.vp * T) * X.σ n ^ 2) ^ (1 / (2 : ℝ)) *
        C2 ^ (1 / (2 : ℝ))) := by
    intro n
    refine (tele_cs (Q := Q) (X.Xs n) (X.Xs_meas n) k hk).trans ?_
    have h1 := ENNReal.rpow_le_rpow (X.Xs_sq n) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h2 := ENNReal.rpow_le_rpow (X.Xs_mom (2 * k - 1) n (by omega))
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    refine (mul_le_mul' h1 h2).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (hB0 n) (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (by have := X.Cm_pos (2 * k - 1); positivity) (by norm_num),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (hB0 n) _)]
  have hv : ∀ n, ∫⁻ ω, ENNReal.ofReal (X.R n ω ^ (2 * k)) ∂Q ≤ ENNReal.ofReal (v n) := by
    intro n
    refine tele_lint_comb (fun ω => X.Ys n ω ^ (2 * k)) (fun ω => X.Xs n ω ^ (2 * k))
      (fun ω => X.R n ω ^ (2 * k)) ((X.Ys_meas n).pow_const _) _ (by positivity)
      (fun ω => (even_two_mul k).pow_nonneg _) (fun ω => (even_two_mul k).pow_nonneg _)
      (fun ω => ?_) _ _ (by positivity) (by positivity) (X.Ys_mom k n hk) (hXk n)
    rw [X.R_eq]
    have h := tele_pow2 (X.Ys n ω) ((1 / 2) * X.Xs n ω) k hk
    have h3 : ((1 / 2) * X.Xs n ω) ^ (2 * k) ≤ X.Xs n ω ^ (2 * k) := by
      rw [mul_pow]
      have h4 : ((1 : ℝ) / 2) ^ (2 * k) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h5 := (even_two_mul k).pow_nonneg (X.Xs n ω)
      nlinarith
    have h6 : (0 : ℝ) ≤ 2 ^ (2 * k) := by positivity
    nlinarith
  set AY := (∫⁻ ω, ENNReal.ofReal (Y ω) ^ m1 ∂Q) ^ (1 / m1) with hAYdef
  have hAY : AY ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.2 (by linarith)) ?_
    have e : ∀ ω, ENNReal.ofReal (Y ω) ^ m1 = ENNReal.ofReal (Y ω ^ m1) := fun ω =>
      ENNReal.ofReal_rpow_of_nonneg (hY0 ω) (by linarith)
    simp_rw [e]
    exact hYi.lintegral_lt_top.ne
  have hq0 : 0 < q := by linarith
  have hHold : ∀ n, ∫ ω, Y ω * X.R n ω ∂Q ≤ AY.toReal * (u n + v n) ^ (1 / q) := by
    intro n
    have hint := hYR n
    have h1 : ∫ ω, Y ω * X.R n ω ∂Q ≤ ∫ ω, |Y ω * X.R n ω| ∂Q :=
      integral_mono hint hint.abs (fun ω => le_abs_self _)
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => abs_nonneg _)
      hint.abs.aestronglyMeasurable] at h1
    have hpt : ∀ ω, ENNReal.ofReal |Y ω * X.R n ω| =
        (fun ω => ENNReal.ofReal (Y ω)) ω * (fun ω => ENNReal.ofReal |X.R n ω|) ω := by
      intro ω
      simp only
      rw [abs_mul, abs_of_nonneg (hY0 ω), ENNReal.ofReal_mul (hY0 ω)]
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq Q hpq
      (f := fun ω => ENNReal.ofReal (Y ω)) (g := fun ω => ENNReal.ofReal |X.R n ω|)
      (ENNReal.measurable_ofReal.comp hYm).aemeasurable
      (ENNReal.measurable_ofReal.comp (X.R_meas n).abs).aemeasurable
    have hq : ∫⁻ ω, ENNReal.ofReal |X.R n ω| ^ q ∂Q ≤ ENNReal.ofReal (u n + v n) := by
      have e : ∀ ω, ENNReal.ofReal |X.R n ω| ^ q = ENNReal.ofReal (|X.R n ω| ^ q) := fun ω =>
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le
      simp_rw [e]
      have := tele_lint_comb (fun ω => X.R n ω ^ 2) (fun ω => X.R n ω ^ (2 * k))
        (fun ω => |X.R n ω| ^ q) ((X.R_meas n).pow_const 2) 1 zero_le_one
        (fun ω => sq_nonneg _) (fun ω => (even_two_mul k).pow_nonneg _)
        (fun ω => by rw [one_mul]; exact tele_rpow_le _ q k hq2 hqk) (u n) (v n)
        (hu0 n) (hv0 n) (hu n) (hv n)
      rwa [one_mul] at this
    have hb : ∫⁻ ω, ENNReal.ofReal |Y ω * X.R n ω| ∂Q ≤
        AY * ENNReal.ofReal ((u n + v n) ^ (1 / q)) := by
      calc ∫⁻ ω, ENNReal.ofReal |Y ω * X.R n ω| ∂Q
          = ∫⁻ ω, ((fun ω => ENNReal.ofReal (Y ω)) * (fun ω => ENNReal.ofReal |X.R n ω|)) ω ∂Q :=
            lintegral_congr fun ω => hpt ω
        _ ≤ _ := hH
        _ ≤ AY * ENNReal.ofReal (u n + v n) ^ (1 / q) := by
            gcongr
        _ = AY * ENNReal.ofReal ((u n + v n) ^ (1 / q)) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (add_nonneg (hu0 n) (hv0 n))
              (by positivity)]
    have hb' := ENNReal.toReal_mono (ENNReal.mul_ne_top hAY ENNReal.ofReal_ne_top) hb
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (Real.rpow_nonneg (add_nonneg (hu0 n) (hv0 n)) _)] at hb'
    linarith
  have hs := X.σsq_tendsto
  have hut : Tendsto u atTop (𝓝 0) := by
    have h := ((((hs.pow 1).const_mul (X.Kρ ^ (2 * 1) * X.Cm 1 * (X.vp * T) ^ (2 * 1))).add
      (hs.const_mul (9 * X.Cm 1 * (X.vp * T)))).const_mul 2)
    convert h using 2
    simp
  have hvt : Tendsto v atTop (𝓝 0) := by
    have h := (((hs.pow k).const_mul (X.Kρ ^ (2 * k) * X.Cm k * (X.vp * T) ^ (2 * k))).add
      (((hs.const_mul (9 * X.Cm 1 * (X.vp * T))).rpow_const
        (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2))).mul_const (C2 ^ (1 / (2 : ℝ))))).const_mul
      (2 ^ (2 * k))
    convert h using 2
    have : k ≠ 0 := by omega
    simp [zero_pow this, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  have hwt : Tendsto (fun n => ∫ ω, Y ω ∂Q + AY.toReal * (u n + v n) ^ (1 / q)) atTop
      (𝓝 (∫ ω, Y ω ∂Q)) := by
    have h := ((hut.add hvt).rpow_const (Or.inr (by positivity : (0 : ℝ) ≤ 1 / q))).const_mul
      AY.toReal |>.const_add (∫ ω, Y ω ∂Q)
    convert h using 2
    rw [add_zero, Real.zero_rpow (by positivity), mul_zero, add_zero]
  have hfin : ∫ ω, Y ω * X.W D.tT ω ∂Q ≤ ∫ ω, Y ω ∂Q :=
    ge_of_tendsto' hwt fun n => (hstep n).trans (by linarith [hHold n])
  have hYW : Integrable (fun ω => Y ω * X.W D.tT ω) Q :=
    H.yint _ (X.W_meas _) (fun p => X.W_lint (2 * p) _)
  rw [← ofReal_integral_eq_lintegral_ofReal hYW
      (ae_of_all _ fun ω => mul_nonneg (hY0 ω) (X.W_pos _ ω).le),
    ← ofReal_integral_eq_lintegral_ofReal hYint (ae_of_all _ fun ω => hY0 ω)]
  exact ENNReal.ofReal_le_ofReal hfin
end TeleData
end MD
end DRS
namespace DemandResponse.SecondBest
namespace DRX
variable {N d : ℕ}
theorem dw_le (P : Params N d) {ξ : PathSpace P.T → ℝ} (hξ : IsContract P ξ) {ν : Control P}
    {Q : Measure (PathSpace P.T)} [IsProbabilityMeasure Q] (hopt : IsOptimalResponse P ξ ν Q)
    {I : Set.Icc (0 : ℝ) P.T → PathSpace P.T → ℝ}
    (hI : (mdOf P ν Q hopt.1).IsSI (wP P ν) I) :
    ∫⁻ ω, ENNReal.ofReal (Dn P ξ ν ω * Real.exp (I (mdOf P ν Q hopt.1).tT ω
        - (1 / 2) * (mdOf P ν Q hopt.1).qv (wP P ν) 0 P.T ω
        - 2 * P.r * ∫ s in (0 : ℝ)..P.T, kcP P ν (clampT P s) ω)) ∂Q
      ≤ ∫⁻ ω, ENNReal.ofReal (Dn P ξ ν ω) ∂Q := by
  obtain ⟨C, _, hC⟩ := kcP_abs_le P
  obtain ⟨m, hm, hDlp⟩ := dn_lp P hξ hopt.1
  let X : DRS.MD.TeleData (mdOf P ν Q hopt.1) :=
    { φ := wP P ν, I := I, g := kcP P ν, hφ := wP_prog P ν, B := Wb P, hB := wP_abs_le P ν,
      hI := hI, hg := kcP_prog P ν, Cg := C, hgB := hC ν, c := 2 * P.r }
  exact X.tele_core (Dn P ξ ν) (measurable_Dn P hξ.1 ν) (fun ω => (Real.exp_pos _).le) m hm hDlp
    (fun n j ℓ hℓ L h0 h1 => (foc P hξ hopt hI n j ℓ hℓ L h0 h1).2)
end DRX
end DemandResponse.SecondBest


