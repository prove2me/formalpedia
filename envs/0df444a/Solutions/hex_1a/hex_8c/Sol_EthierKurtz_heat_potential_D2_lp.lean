-- Prove2me | solution 1 for EthierKurtz.heat_potential_D2_lp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:34:29.022681+00:00
-- url     : https://prove2.me/submissions/ec5f4937-ecff-4f5b-b99f-8a8760c276e1

import Mathlib
import Theorems.hex_7c.hex_a0.Thm_DbarRegularity_ae_enorm_integral_mul_tsum_le
import Theorems.hex_e9.hex_63.Thm_DbarRegularity_ae_integrable_mul_sub_of_memLp_two_of_integrable
import Theorems.hex_0d.hex_54.Thm_DbarRegularity_aestronglyMeasurable_integral_mul_sub
import Theorems.hex_f0.hex_1a.Thm_DbarRegularity_marcinkiewicz_interpolation
import Theorems.hex_aa.hex_b2.Thm_DbarRegularity_integrable_mul_sub_of_memLp_two
import Theorems.hex_d8.hex_7c.Thm_DbarRegularity_integral_integral_mul_sub_mul_comm
import Theorems.hex_ba.hex_da.Thm_DbarRegularity_eLpNorm_le_of_forall_enorm_integral_mul_le
import Theorems.hex_5b.hex_c2.Thm_DbarRegularity_convolution_l2_bound
import Theorems.hex_b4.hex_09.Thm_DbarRegularity_fourierTransformL2_ae_eq_fourier
section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology
open scoped ContDiff
namespace LevyU
section Avg
variable {α : Type} [MeasurableSpace α] (μ : Measure α)
variable {V F : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
noncomputable def avg (k : α → ℝ) (φ : α → V) (h : V → F) (z : V) : F :=
  ∫ p, k p • h (z + φ p) ∂μ
lemma bdd_of_cs {G : Type} [NormedAddCommGroup G] {g : V → G} (hg : Continuous g)
    (hs : HasCompactSupport g) : ∃ B, 0 ≤ B ∧ ∀ x, ‖g x‖ ≤ B := by
  obtain ⟨B, hB⟩ := hg.bounded_above_of_compact_support hs
  exact ⟨max B 0, le_max_right _ _, fun x => (hB x).trans (le_max_left _ _)⟩
lemma norm_avg_le {k : α → ℝ} (hk : Integrable k μ) (φ : α → V) {h : V → F} {B : ℝ}
    (hB : ∀ x, ‖h x‖ ≤ B) (z : V) : ‖avg μ k φ h z‖ ≤ (∫ p, |k p| ∂μ) * B := by
  unfold avg
  calc ‖∫ p, k p • h (z + φ p) ∂μ‖ ≤ ∫ p, |k p| * B ∂μ := by
        refine norm_integral_le_of_norm_le (hk.abs.mul_const B) (Eventually.of_forall fun p => ?_)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)
    _ = (∫ p, |k p| ∂μ) * B := integral_mul_const _ _
lemma hasFDerivAt_avg {k : α → ℝ} (hk : Integrable k μ) {φ : α → V} (hφ : AEStronglyMeasurable φ μ)
    {h : V → F} (hh : ContDiff ℝ 1 h) (hs : HasCompactSupport h) (z : V) :
    HasFDerivAt (avg μ k φ h) (avg μ k φ (fderiv ℝ h) z) z := by
  obtain ⟨B0, -, hB0⟩ := bdd_of_cs hh.continuous hs
  obtain ⟨B1, -, hB1⟩ := bdd_of_cs (hh.continuous_fderiv one_ne_zero) (hs.fderiv (𝕜 := ℝ))
  have hd : Differentiable ℝ h := hh.differentiable one_ne_zero
  have hmeas : ∀ w : V, AEStronglyMeasurable (fun p => k p • h (w + φ p)) μ := fun w =>
    hk.aestronglyMeasurable.smul
      (hh.continuous.comp_aestronglyMeasurable (aestronglyMeasurable_const.add hφ))
  unfold avg
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := fun w p => k p • fderiv ℝ h (w + φ p))
    (bound := fun p => |k p| * B1) Filter.univ_mem (Eventually.of_forall hmeas) ?_ ?_ ?_
    (hk.abs.mul_const B1) ?_
  · refine Integrable.mono' (hk.abs.mul_const B0) (hmeas z) (Eventually.of_forall fun p => ?_)
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hB0 _) (abs_nonneg _)
  · exact hk.aestronglyMeasurable.smul ((hh.continuous_fderiv one_ne_zero).comp_aestronglyMeasurable
      (aestronglyMeasurable_const.add hφ))
  · refine Eventually.of_forall fun p w _ => ?_
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hB1 _) (abs_nonneg _)
  · refine Eventually.of_forall fun p w _ => ?_
    have h1 : HasFDerivAt (fun w => h (w + φ p)) (fderiv ℝ h (w + φ p)) w := by
      have := (hd (w + φ p)).hasFDerivAt
      simpa [Function.comp_def] using this.comp w ((hasFDerivAt_id w).add_const (φ p))
    exact h1.const_smul (k p)
lemma fderiv_avg {k : α → ℝ} (hk : Integrable k μ) {φ : α → V} (hφ : AEStronglyMeasurable φ μ)
    {h : V → F} (hh : ContDiff ℝ 1 h) (hs : HasCompactSupport h) :
    fderiv ℝ (avg μ k φ h) = avg μ k φ (fderiv ℝ h) :=
  funext fun z => (hasFDerivAt_avg μ hk hφ hh hs z).fderiv
lemma contDiff_avg {k : α → ℝ} (hk : Integrable k μ) {φ : α → V} (hφ : AEStronglyMeasurable φ μ) :
    ∀ n : ℕ, ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (h : V → F), ContDiff ℝ ∞ h → HasCompactSupport h → ContDiff ℝ n (avg μ k φ h) := by
  intro n
  induction n with
  | zero =>
    intro F _ _ _ h hh hs
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun z =>
      (hasFDerivAt_avg μ hk hφ (hh.of_le (by exact_mod_cast le_top)) hs z).continuousAt)
  | succ n ih =>
    intro F _ _ _ h hh hs
    show ContDiff ℝ ((n : ℕ) + 1 : ℕ) _
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_hasFDerivAt]
    exact ⟨avg μ k φ (fderiv ℝ h), ih (fderiv ℝ h) (hh.fderiv_right (by exact_mod_cast le_top))
      (hs.fderiv (𝕜 := ℝ)), fun z => hasFDerivAt_avg μ hk hφ (hh.of_le (by exact_mod_cast le_top)) hs z⟩
lemma contDiff_avg_top {k : α → ℝ} (hk : Integrable k μ) {φ : α → V} (hφ : AEStronglyMeasurable φ μ)
    (h : V → F) (hh : ContDiff ℝ ∞ h) (hs : HasCompactSupport h) : ContDiff ℝ ∞ (avg μ k φ h) :=
  contDiff_infty.2 fun n => contDiff_avg μ hk hφ n h hh hs
end Avg
end LevyU
end
section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Real
open scoped RealInnerProductSpace
namespace LevyU.Gs
lemma pow_mul_exp_neg_le (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : x ^ m * exp (-x) ≤ m.factorial := by
  have h := Real.pow_div_factorial_le_exp _ hx m
  rw [div_le_iff₀ (by positivity)] at h
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos x)]
  linarith
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
lemma cexp_gauss_eq (b : ℝ) (v : V) : Complex.exp (-(b : ℂ) * (‖v‖ : ℂ) ^ 2) = ((exp (-b * ‖v‖ ^ 2) : ℝ) : ℂ) := by
  rw [Complex.ofReal_exp]; push_cast; ring_nf
lemma integrable_gauss {b : ℝ} (hb : 0 < b) : Integrable (fun v : V => exp (-b * ‖v‖ ^ 2)) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := V) (b := (b : ℂ)) (by simpa using hb) 0 0
  have h2 := h.norm
  refine h2.congr (Eventually.of_forall fun v => ?_)
  simp only [zero_mul, add_zero]
  rw [cexp_gauss_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
lemma integrable_sq_gauss {b : ℝ} (hb : 0 < b) : Integrable (fun v : V => ‖v‖ ^ 2 * exp (-b * ‖v‖ ^ 2)) := by
  refine Integrable.mono' ((integrable_gauss (V := V) (half_pos hb)).const_mul (2 / b))
    (by fun_prop) (Eventually.of_forall fun v => ?_)
  have hx := pow_mul_exp_neg_le 1 (show 0 ≤ b / 2 * ‖v‖ ^ 2 by positivity)
  simp only [pow_one, Nat.factorial_one, Nat.cast_one] at hx
  have he : exp (-b * ‖v‖ ^ 2) = exp (-(b / 2) * ‖v‖ ^ 2) * exp (-(b / 2 * ‖v‖ ^ 2)) := by
    rw [← exp_add]; ring_nf
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), he]
  have h1 : ‖v‖ ^ 2 * exp (-(b / 2 * ‖v‖ ^ 2)) ≤ 2 / b := by
    rw [le_div_iff₀ hb]; nlinarith
  have := exp_pos (-(b / 2) * ‖v‖ ^ 2)
  calc ‖v‖ ^ 2 * (exp (-(b / 2) * ‖v‖ ^ 2) * exp (-(b / 2 * ‖v‖ ^ 2)))
      = (‖v‖ ^ 2 * exp (-(b / 2 * ‖v‖ ^ 2))) * exp (-(b / 2) * ‖v‖ ^ 2) := by ring
    _ ≤ 2 / b * exp (-(b / 2) * ‖v‖ ^ 2) := by gcongr
lemma integrable_norm_gauss {b : ℝ} (hb : 0 < b) : Integrable (fun v : V => ‖v‖ * exp (-b * ‖v‖ ^ 2)) := by
  refine Integrable.mono' ((integrable_gauss (V := V) hb).add (integrable_sq_gauss (V := V) hb))
    (by fun_prop) (Eventually.of_forall fun v => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have := exp_pos (-b * ‖v‖ ^ 2)
  have h : ‖v‖ ≤ 1 + ‖v‖ ^ 2 := by nlinarith [sq_nonneg (‖v‖ - 1)]
  calc ‖v‖ * exp (-b * ‖v‖ ^ 2) ≤ (1 + ‖v‖ ^ 2) * exp (-b * ‖v‖ ^ 2) := by gcongr
    _ = _ := by simp only [Pi.add_apply]; ring
lemma hasFDerivAt_e (c : ℝ) (w : V) :
    HasFDerivAt (fun w : V => exp (-c * ‖w‖ ^ 2))
      (exp (-c * ‖w‖ ^ 2) • ((-c) • (2 • innerSL ℝ w))) w :=
  ((hasStrictFDerivAt_norm_sq w).hasFDerivAt.const_mul (-c)).exp
lemma integral_gauss_eq {d : ℕ} {c : ℝ} (hc : 0 < c) :
    ∫ v : EuclideanSpace ℝ (Fin d), exp (-c * ‖v‖ ^ 2) = (π / c) ^ ((d : ℝ) / 2) := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hc, finrank_euclideanSpace_fin]
end LevyU.Gs
end
section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Real
open scoped ContDiff RealInnerProductSpace
namespace LevyU
variable {d : ℕ}
noncomputable def gam (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 * π) ^ (-(d : ℝ) / 2) * exp (-(1 / 2) * ‖y‖ ^ 2)
lemma gam_pos (y : EuclideanSpace ℝ (Fin d)) : 0 < gam d y := by
  unfold gam; have := exp_pos (-(1 / 2) * ‖y‖ ^ 2); positivity
lemma integrable_gam : Integrable (gam d) :=
  (Gs.integrable_gauss (V := EuclideanSpace ℝ (Fin d)) (by norm_num : (0:ℝ) < 1 / 2)).const_mul _
lemma integral_gam : ∫ y, gam d y = 1 := by
  unfold gam
  rw [integral_const_mul, Gs.integral_gauss_eq (by norm_num : (0:ℝ) < 1 / 2),
    show π / (1 / 2) = 2 * π by ring, ← rpow_add (by positivity)]
  rw [show -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 by ring, rpow_zero]
noncomputable def mus (d : ℕ) : Measure (ℝ × EuclideanSpace ℝ (Fin d)) :=
  (volume.restrict (Set.Ioi (0 : ℝ))).prod volume
instance : SFinite (mus d) := by unfold mus; infer_instance
noncomputable def wt (d : ℕ) (lam : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  exp (-(lam * p.1)) * gam d p.2
noncomputable def shf (d : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ × EuclideanSpace ℝ (Fin d) :=
  (p.1, Real.sqrt p.1 • p.2)
lemma continuous_shf : Continuous (shf d) := by
  unfold shf; fun_prop
lemma integrableOn_exp_Ioi {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun s : ℝ => exp (-(lam * s))) (Set.Ioi 0) := by
  simpa [neg_mul] using exp_neg_integrableOn_Ioi 0 hlam
lemma integrable_wt {lam : ℝ} (hlam : 0 < lam) : Integrable (wt d lam) (mus d) :=
  Integrable.mul_prod (f := fun s : ℝ => exp (-(lam * s))) (g := gam d) (integrableOn_exp_Ioi hlam)
    integrable_gam
lemma integral_wt {lam : ℝ} (hlam : 0 < lam) : ∫ p, wt d lam p ∂(mus d) = 1 / lam := by
  unfold wt mus
  rw [integral_prod_mul (f := fun s : ℝ => exp (-(lam * s))) (g := gam d), integral_gam, mul_one]
  have := integral_exp_mul_Ioi (a := -lam) (by linarith) 0
  simp only [mul_zero, exp_zero] at this
  rw [show (fun s : ℝ => exp (-(lam * s))) = fun s => exp (-lam * s) by funext s; ring_nf, this]
  field_simp
lemma wt_nonneg (lam : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d)) : 0 ≤ wt d lam p :=
  mul_nonneg (exp_pos _).le (gam_pos _).le
noncomputable def pot {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (lam : ℝ) (h : ℝ × EuclideanSpace ℝ (Fin d) → F) : ℝ × EuclideanSpace ℝ (Fin d) → F :=
  avg (mus d) (wt d lam) (shf d) h
noncomputable def dir (v : ℝ × EuclideanSpace ℝ (Fin d)) (g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (w : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ g w v
lemma contDiff_dir (v : ℝ × EuclideanSpace ℝ (Fin d)) {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (dir v g) :=
  (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
lemma hasCompactSupport_dir (v : ℝ × EuclideanSpace ℝ (Fin d)) {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : HasCompactSupport g) : HasCompactSupport (dir v g) :=
  hg.fderiv_apply (𝕜 := ℝ) v
lemma contDiff_pot {lam : ℝ} (hlam : 0 < lam) {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) : ContDiff ℝ ∞ (pot lam g) :=
  contDiff_avg_top _ (integrable_wt hlam) continuous_shf.aestronglyMeasurable g hg hs
lemma dir_pot {lam : ℝ} (hlam : 0 < lam) (v : ℝ × EuclideanSpace ℝ (Fin d))
    {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) :
    dir v (pot lam g) = pot lam (dir v g) := by
  funext z
  unfold dir pot
  rw [fderiv_avg _ (integrable_wt hlam) continuous_shf.aestronglyMeasurable
    (hg.of_le (by exact_mod_cast le_top)) hs]
  unfold avg
  obtain ⟨B, -, hB⟩ := bdd_of_cs (hg.continuous_fderiv (by simp)) (hs.fderiv (𝕜 := ℝ))
  rw [ContinuousLinearMap.integral_apply]
  · rfl
  · refine Integrable.mono' ((integrable_wt hlam).abs.mul_const B)
      ((integrable_wt hlam).aestronglyMeasurable.smul ((hg.continuous_fderiv (by simp)).comp_aestronglyMeasurable
        (aestronglyMeasurable_const.add continuous_shf.aestronglyMeasurable))) (Eventually.of_forall fun p => ?_)
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)
lemma abs_pot_le {lam : ℝ} (hlam : 0 < lam) {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ}
    (hB : ∀ z, |g z| ≤ B) (z : ℝ × EuclideanSpace ℝ (Fin d)) : |pot lam g z| ≤ B / lam := by
  have h := norm_avg_le (mus d) (integrable_wt hlam) (shf d) (h := g) (B := B) (fun x => hB x) z
  have e : ∫ p, |wt d lam p| ∂(mus d) = 1 / lam := by
    rw [← integral_wt (d := d) hlam]; congr 1; funext p; exact abs_of_nonneg (wt_nonneg _ _)
  rw [e, Real.norm_eq_abs] at h
  unfold pot; linarith [show 1 / lam * B = B / lam by ring]
noncomputable def Fs (g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) (s : ℝ) : ℝ :=
  ∫ y, gam d y * g (z + (s, Real.sqrt s • y))
lemma pot_eq_Fs {lam : ℝ} (hlam : 0 < lam) {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hgc : Continuous g) {B : ℝ} (hB : ∀ z, |g z| ≤ B) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    pot lam g z = ∫ s in Set.Ioi 0, exp (-(lam * s)) * Fs g z s := by
  unfold pot avg mus
  have hint : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => wt d lam p • g (z + shf d p)) (mus d) := by
    refine Integrable.mono' ((integrable_wt hlam).abs.mul_const B)
      ((integrable_wt hlam).aestronglyMeasurable.smul (hgc.comp_aestronglyMeasurable
        (aestronglyMeasurable_const.add continuous_shf.aestronglyMeasurable))) (Eventually.of_forall fun p => ?_)
    rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)
  rw [integral_prod _ hint]
  refine setIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
  simp only [wt, shf, smul_eq_mul, Fs]
  rw [← integral_const_mul]; congr 1; funext y; ring
end LevyU
end
section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Real
open scoped ContDiff RealInnerProductSpace
namespace LevyU
variable {d : ℕ}
lemma gauss_ibp (G : EuclideanSpace ℝ (Fin d) → ℝ) (hG : ContDiff ℝ 1 G) {B0 B1 : ℝ}
    (hB0 : ∀ y, |G y| ≤ B0) (hB1 : ∀ y, ‖fderiv ℝ G y‖ ≤ B1) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ y, gam d y * (⟪y, v⟫ * G y) = ∫ y, gam d y * fderiv ℝ G y v := by
  set c : ℝ := (2 * π) ^ (-(d : ℝ) / 2) with hc
  have hD : ∀ y, HasFDerivAt (gam d) (c • (exp (-(1/2) * ‖y‖ ^ 2) • ((-(1/2 : ℝ)) • (2 • innerSL ℝ y)))) y :=
    fun y => by have := (Gs.hasFDerivAt_e (V := EuclideanSpace ℝ (Fin d)) (1/2) y).const_mul c; exact this
  have hDv : ∀ y, (c • (exp (-(1/2) * ‖y‖ ^ 2) • ((-(1/2 : ℝ)) • (2 • innerSL ℝ y)))) v = -(⟪y, v⟫ * gam d y) := by
    intro y
    simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, gam, ← hc]
    push_cast; ring
  have hGc : Continuous G := hG.continuous
  have hG'c : Continuous (fun y => fderiv ℝ G y v) := (hG.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hgamc : Continuous (gam d) := by unfold gam; fun_prop
  have i1 : Integrable (fun y => ‖y‖ * gam d y) := by
    have := (Gs.integrable_norm_gauss (V := EuclideanSpace ℝ (Fin d)) (by norm_num : (0:ℝ) < 1 / 2)).const_mul c
    refine this.congr (Eventually.of_forall fun y => ?_); simp [gam, hc]; ring
  have I := integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (B := ContinuousLinearMap.mul ℝ ℝ)
    (f := G) (f' := fderiv ℝ G) (g := gam d) (g' := fun y => c • (exp (-(1/2) * ‖y‖ ^ 2) • ((-(1/2 : ℝ)) • (2 • innerSL ℝ y))))
    (v := v) ?_ ?_ ?_ (fun y _ => ((hG.differentiable one_ne_zero) y).hasFDerivAt) (fun y _ => hD y)
  · simp only [ContinuousLinearMap.mul_apply', hDv] at I
    have e1 : ∫ y, gam d y * (⟪y, v⟫ * G y) = - ∫ y, G y * -(⟪y, v⟫ * gam d y) := by
      rw [← integral_neg]; congr 1; funext y; ring
    have e2 : ∫ y, gam d y * fderiv ℝ G y v = ∫ y, fderiv ℝ G y v * gam d y := by
      congr 1; funext y; ring
    rw [e1, e2, I, neg_neg]
  · simp only [ContinuousLinearMap.mul_apply']
    refine Integrable.mono' (integrable_gam.const_mul B1 |>.mul_const ‖v‖) (by fun_prop) (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gam_pos y)]
    have := (fderiv ℝ G y).le_opNorm v
    have h2 : |fderiv ℝ G y v| ≤ B1 * ‖v‖ := (Real.norm_eq_abs _ ▸ this).trans (by gcongr; exact hB1 y)
    nlinarith [gam_pos (d := d) y, abs_nonneg (fderiv ℝ G y v)]
  · simp only [ContinuousLinearMap.mul_apply', hDv]
    refine Integrable.mono' ((i1.mul_const B0).mul_const ‖v‖) (by fun_prop) (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_of_pos (gam_pos y)]
    have h1 := abs_real_inner_le_norm y v
    have h0 := hB0 y
    have := gam_pos (d := d) y
    have hB0' : 0 ≤ B0 := (abs_nonneg _).trans h0
    calc |G y| * (|⟪y, v⟫| * gam d y) ≤ B0 * (‖y‖ * ‖v‖ * gam d y) := by gcongr
      _ = ‖y‖ * gam d y * B0 * ‖v‖ := by ring
  · simp only [ContinuousLinearMap.mul_apply']
    refine Integrable.mono' (integrable_gam.const_mul B0) (by fun_prop) (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gam_pos y)]
    nlinarith [gam_pos (d := d) y, hB0 y]
end LevyU
namespace LevyU
variable {d : ℕ}
def eT (d : ℕ) : ℝ × EuclideanSpace ℝ (Fin d) := (1, 0)
noncomputable def eX (i : Fin d) : ℝ × EuclideanSpace ℝ (Fin d) := (0, EuclideanSpace.single i 1)
noncomputable def lapX (g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (w : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i, dir (eX i) (dir (eX i) g) w
lemma zero_y_eq (y : EuclideanSpace ℝ (Fin d)) :
    ((0 : ℝ), y) = ∑ i, ⟪y, EuclideanSpace.single i (1:ℝ)⟫ • eX i := by
  ext
  · simp [eX, Prod.fst_sum]
  · rename_i j
    simp [eX, EuclideanSpace.inner_single_right, Prod.snd_sum, Pi.single_apply]
lemma fderiv_zero_y (L : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    L ((0 : ℝ), y) = ∑ i, ⟪y, EuclideanSpace.single i (1:ℝ)⟫ * L (eX i) := by
  rw [zero_y_eq y, map_sum]; simp [smul_eq_mul]
lemma hasFDerivAt_aff (z : ℝ × EuclideanSpace ℝ (Fin d)) (s : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => z + (s, Real.sqrt s • y))
      (Real.sqrt s • ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) y := by
  have e : (fun y : EuclideanSpace ℝ (Fin d) => z + (s, Real.sqrt s • y)) =
      fun y => (z + (s, 0)) + (Real.sqrt s • ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) y := by
    funext y; ext <;> simp
  rw [e]
  exact (ContinuousLinearMap.hasFDerivAt _).const_add _
lemma continuous_Fs {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hgc : Continuous g) {B : ℝ}
    (hB : ∀ z, |g z| ≤ B) (z : ℝ × EuclideanSpace ℝ (Fin d)) : Continuous (Fs g z) := by
  unfold Fs
  refine continuous_of_dominated (bound := fun y => gam d y * B) (fun s => ?_) (fun s => ?_)
    (integrable_gam.mul_const B) ?_
  · exact ((by unfold gam; fun_prop : Continuous (gam d)).mul
      (hgc.comp (by fun_prop : Continuous (fun y : EuclideanSpace ℝ (Fin d) => z + (s, Real.sqrt s • y))))).aestronglyMeasurable
  · refine Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gam_pos y)]
    exact mul_le_mul_of_nonneg_left (hB _) (gam_pos y).le
  · refine Eventually.of_forall fun y => ?_
    exact continuous_const.mul (hgc.comp (by fun_prop))
lemma abs_Fs_le {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ} (hB : ∀ z, |g z| ≤ B)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) (s : ℝ) : |Fs g z s| ≤ B := by
  unfold Fs
  calc |∫ y, gam d y * g (z + (s, Real.sqrt s • y))| ≤ ∫ y, gam d y * B := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (integrable_gam.mul_const B) (Eventually.of_forall fun y => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gam_pos y)]
        exact mul_le_mul_of_nonneg_left (hB _) (gam_pos y).le
    _ = B := by rw [integral_mul_const, integral_gam, one_mul]
end LevyU
namespace LevyU
variable {d : ℕ}
lemma continuous_gam : Continuous (gam d) := by unfold gam; fun_prop
lemma integrable_gam_mul {G : EuclideanSpace ℝ (Fin d) → ℝ} (hc : Continuous G) {B : ℝ}
    (hB : ∀ y, |G y| ≤ B) : Integrable (fun y => gam d y * G y) := by
  refine Integrable.mono' (integrable_gam.mul_const B) (continuous_gam.mul hc).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gam_pos y)]
  exact mul_le_mul_of_nonneg_left (hB _) (gam_pos y).le
lemma integrable_norm_gam : Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ * gam d y) := by
  have := (Gs.integrable_norm_gauss (V := EuclideanSpace ℝ (Fin d)) (by norm_num : (0:ℝ) < 1 / 2)).const_mul
    ((2 * π) ^ (-(d : ℝ) / 2))
  refine this.congr (Eventually.of_forall fun y => ?_); simp only [gam]; ring
lemma integrable_gam_mul_inner {G : EuclideanSpace ℝ (Fin d) → ℝ} (hc : Continuous G) {B : ℝ}
    (hB : ∀ y, |G y| ≤ B) (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y => gam d y * (⟪y, v⟫ * G y)) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  refine Integrable.mono' ((integrable_norm_gam.mul_const ‖v‖).mul_const B)
    (continuous_gam.mul ((continuous_id.inner continuous_const).mul hc)).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (gam_pos y)]
  have h1 := abs_real_inner_le_norm y v
  have := gam_pos (d := d) y
  calc gam d y * (|⟪y, v⟫| * |G y|) ≤ gam d y * (‖y‖ * ‖v‖ * B) := by gcongr; exact hB y
    _ = ‖y‖ * gam d y * ‖v‖ * B := by ring
lemma bdd_dir {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g)
    (v : ℝ × EuclideanSpace ℝ (Fin d)) : ∃ B, ∀ w, |dir v g w| ≤ B := by
  obtain ⟨B, -, hB⟩ := bdd_of_cs (contDiff_dir v hg).continuous (hasCompactSupport_dir v hs)
  exact ⟨B, fun w => (Real.norm_eq_abs _).symm.le.trans (hB w)⟩
lemma bdd_g {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) :
    ∃ B, ∀ w, |g w| ≤ B := by
  obtain ⟨B, -, hB⟩ := bdd_of_cs hg.continuous hs
  exact ⟨B, fun w => (Real.norm_eq_abs _).symm.le.trans (hB w)⟩
lemma hasDerivAt_Fs {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs0 : 0 < s) :
    HasDerivAt (Fs g z) (Fs (dir (eT d) g) z s + (1 / 2) * Fs (lapX g) z s) s := by
  obtain ⟨B0, -, hB0⟩ := bdd_of_cs hg.continuous hs
  obtain ⟨B1, hB1n, hB1⟩ := bdd_of_cs (hg.continuous_fderiv (by simp)) (hs.fderiv (𝕜 := ℝ))
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hgc : Continuous g := hg.continuous
  have hg'c : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
  set K0 : ℝ := 1 / (2 * Real.sqrt (s / 2)) with hK0
  have hK0p : 0 < K0 := by have := Real.sqrt_pos.2 (half_pos hs0); positivity
  have hpath : ∀ (y : EuclideanSpace ℝ (Fin d)) (s' : ℝ), 0 < s' →
      HasDerivAt (fun s' : ℝ => z + (s', Real.sqrt s' • y)) ((1 : ℝ), (1 / (2 * Real.sqrt s')) • y) s' := by
    intro y s' hs'
    have h1 := (hasDerivAt_id s').prodMk ((Real.hasDerivAt_sqrt hs'.ne').smul_const y)
    simpa using h1.const_add z
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (F := fun s' y => gam d y * g (z + (s', Real.sqrt s' • y)))
    (F' := fun s' y => gam d y * fderiv ℝ g (z + (s', Real.sqrt s' • y)) ((1 : ℝ), (1 / (2 * Real.sqrt s')) • y))
    (bound := fun y => gam d y * (B1 * (1 + K0 * ‖y‖))) (x₀ := s) (s := Set.Ioi (s / 2))
    (Ioi_mem_nhds (half_lt_self hs0))
    (Eventually.of_forall fun s' => (continuous_gam.mul (hgc.comp (by fun_prop))).aestronglyMeasurable)
    (integrable_gam_mul (hgc.comp (by fun_prop)) (fun y => (Real.norm_eq_abs _).symm.le.trans (hB0 _)))
    ((continuous_gam.mul ((hg'c.comp (by fun_prop)).clm_apply (by fun_prop))).aestronglyMeasurable)
    (Eventually.of_forall fun y s' hs' => ?_)
    ((integrable_gam.mul_const B1).add ((integrable_norm_gam.mul_const (B1 * K0))) |>.congr
      (Eventually.of_forall fun y => by simp only [Pi.add_apply]; ring))
    (Eventually.of_forall fun y s' hs' => ?_)
  rotate_left
  ·
    have hs'0 : 0 < s' := (half_pos hs0).trans hs'
    have hK : 1 / (2 * Real.sqrt s') ≤ K0 := by
      rw [hK0]; gcongr; exact le_of_lt hs'
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gam_pos y)]
    refine mul_le_mul_of_nonneg_left ?_ (gam_pos y).le
    refine (le_of_eq (Real.norm_eq_abs _).symm).trans (((fderiv ℝ g _).le_opNorm _).trans ?_)
    refine mul_le_mul (hB1 _) ?_ (norm_nonneg _) hB1n
    rw [Prod.norm_def]
    refine max_le (by simp; linarith [mul_nonneg hK0p.le (norm_nonneg y)]) ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    nlinarith [norm_nonneg y]
  ·
    have hs'0 : 0 < s' := (half_pos hs0).trans hs'
    exact ((hgd _).hasFDerivAt.comp_hasDerivAt s' (hpath y s' hs'0)).const_mul (gam d y)
  obtain ⟨-, hD⟩ := key
  refine hD.congr_deriv ?_
  set K : ℝ := 1 / (2 * Real.sqrt s) with hK
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.2 hs0
  have hKs : K * Real.sqrt s = 1 / 2 := by rw [hK]; field_simp
  have split : ∀ y : EuclideanSpace ℝ (Fin d),
      gam d y * fderiv ℝ g (z + (s, Real.sqrt s • y)) ((1 : ℝ), K • y) =
        gam d y * dir (eT d) g (z + (s, Real.sqrt s • y)) +
          K * ∑ i, gam d y * (⟪y, EuclideanSpace.single i (1:ℝ)⟫ *
            dir (eX i) g (z + (s, Real.sqrt s • y))) := by
    intro y
    have e : ((1 : ℝ), K • y) = eT d + K • ((0 : ℝ), y) := by ext <;> simp [eT]
    rw [e, map_add, map_smul, fderiv_zero_y, smul_eq_mul, Finset.mul_sum, Finset.mul_sum, mul_add]
    simp only [dir]
    congr 1
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨Bt, hBt⟩ := bdd_dir hg hs (eT d)
  have hGi : ∀ i : Fin d, ∀ y : EuclideanSpace ℝ (Fin d),
      HasFDerivAt (fun y => dir (eX i) g (z + (s, Real.sqrt s • y)))
        ((fderiv ℝ (dir (eX i) g) (z + (s, Real.sqrt s • y))).comp
          (Real.sqrt s • ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) y := by
    intro i y
    exact (((contDiff_dir (eX i) hg).differentiable (by simp)) _).hasFDerivAt.comp y (hasFDerivAt_aff z s y)
  have ibp : ∀ i : Fin d, ∫ y, gam d y * (⟪y, EuclideanSpace.single i (1:ℝ)⟫ *
        dir (eX i) g (z + (s, Real.sqrt s • y))) =
      Real.sqrt s * Fs (dir (eX i) (dir (eX i) g)) z s := by
    intro i
    obtain ⟨Bi, hBi⟩ := bdd_dir hg hs (eX i)
    obtain ⟨Bi', -, hBi'⟩ := bdd_of_cs ((contDiff_dir (eX i) hg).continuous_fderiv (by simp))
      ((hasCompactSupport_dir (eX i) hs).fderiv (𝕜 := ℝ))
    have hC1 : ContDiff ℝ 1 (fun y => dir (eX i) g (z + (s, Real.sqrt s • y))) :=
      ((contDiff_dir (eX i) hg).of_le (by exact_mod_cast le_top)).comp (by fun_prop)
    rw [gauss_ibp _ hC1 (B0 := Bi) (B1 := Bi' * ‖Real.sqrt s • ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))‖)
      (fun y => hBi _) (fun y => by
        rw [(hGi i y).fderiv]
        exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (hBi' _) (norm_nonneg _))))]
    unfold Fs
    rw [← integral_const_mul]
    congr 1; funext y
    rw [(hGi i y).fderiv]
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.coe_smul',
      Pi.smul_apply, ContinuousLinearMap.inr_apply, map_smul, smul_eq_mul, dir, eX]
    ring
  calc ∫ y, gam d y * fderiv ℝ g (z + (s, Real.sqrt s • y)) ((1 : ℝ), (1 / (2 * Real.sqrt s)) • y)
      = ∫ y, (gam d y * dir (eT d) g (z + (s, Real.sqrt s • y)) +
          K * ∑ i, gam d y * (⟪y, EuclideanSpace.single i (1:ℝ)⟫ *
            dir (eX i) g (z + (s, Real.sqrt s • y)))) := by
        congr 1; funext y; exact split y
    _ = Fs (dir (eT d) g) z s + K * ∑ i, ∫ y, gam d y * (⟪y, EuclideanSpace.single i (1:ℝ)⟫ *
            dir (eX i) g (z + (s, Real.sqrt s • y))) := by
        rw [integral_add, integral_const_mul, integral_finsetSum]
        · rfl
        · intro i _
          obtain ⟨Bi, hBi⟩ := bdd_dir hg hs (eX i)
          exact integrable_gam_mul_inner ((contDiff_dir (eX i) hg).continuous.comp (by fun_prop))
            (fun y => hBi _) _
        · exact integrable_gam_mul ((contDiff_dir (eT d) hg).continuous.comp (by fun_prop)) (fun y => hBt _)
        · refine (integrable_finsetSum _ fun i _ => ?_).const_mul K
          obtain ⟨Bi, hBi⟩ := bdd_dir hg hs (eX i)
          exact integrable_gam_mul_inner ((contDiff_dir (eX i) hg).continuous.comp (by fun_prop))
            (fun y => hBi _) _
    _ = Fs (dir (eT d) g) z s + (1 / 2) * Fs (lapX g) z s := by
        simp_rw [ibp]
        congr 1
        unfold Fs lapX
        rw [← Finset.mul_sum, ← mul_assoc, hKs]
        congr 1
        rw [← integral_finsetSum]
        · congr 1; funext y; rw [Finset.mul_sum]
        · intro i _
          obtain ⟨B, -, hB⟩ := bdd_of_cs (contDiff_dir (eX i) (contDiff_dir (eX i) hg)).continuous
            (hasCompactSupport_dir (eX i) (hasCompactSupport_dir (eX i) hs))
          exact integrable_gam_mul (((contDiff_dir (eX i) (contDiff_dir (eX i) hg)).continuous).comp (by fun_prop))
            (fun y => (Real.norm_eq_abs _).symm.le.trans (hB _))
end LevyU
namespace LevyU
variable {d : ℕ}
lemma contDiff_lapX {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (lapX g) := by
  unfold lapX
  exact ContDiff.sum fun i _ => contDiff_dir (eX i) (contDiff_dir (eX i) hg)
lemma hasCompactSupport_lapX {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hs : HasCompactSupport g) :
    HasCompactSupport (lapX g) := by
  unfold lapX
  have : (fun w => ∑ i, dir (eX i) (dir (eX i) g) w) = ∑ i, dir (eX i) (dir (eX i) g) := by
    funext w; simp
  rw [this]
  exact Finset.sum_induction _ HasCompactSupport (fun a b ha hb => ha.add hb) HasCompactSupport.zero
    (fun i _ => hasCompactSupport_dir (eX i) (hasCompactSupport_dir (eX i) hs))
lemma integrableOn_expFs {lam : ℝ} (hlam : 0 < lam) {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hgc : Continuous g) {B : ℝ} (hB : ∀ z, |g z| ≤ B) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun s => exp (-(lam * s)) * Fs g z s) (Set.Ioi 0) := by
  refine Integrable.mono' ((integrableOn_exp_Ioi hlam).mul_const B)
    ((by fun_prop : Continuous (fun s : ℝ => exp (-(lam * s)))).mul (continuous_Fs hgc hB z)).aestronglyMeasurable
    (Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_left (abs_Fs_le hB z s) (exp_pos _).le
theorem pot_pde {lam : ℝ} (hlam : 0 < lam) {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    pot lam (dir (eT d) g) z + (1 / 2) * pot lam (lapX g) z - lam * pot lam g z = -g z := by
  obtain ⟨B, hB⟩ := bdd_g hg hs
  obtain ⟨Bt, hBt⟩ := bdd_dir hg hs (eT d)
  obtain ⟨Bl, hBl⟩ := bdd_g (contDiff_lapX hg) (hasCompactSupport_lapX hs)
  have hc := hg.continuous
  have hct := (contDiff_dir (eT d) hg).continuous
  have hcl := (contDiff_lapX hg).continuous
  rw [pot_eq_Fs hlam hct hBt, pot_eq_Fs hlam hcl hBl, pot_eq_Fs hlam hc hB]
  have i1 := integrableOn_expFs hlam hct hBt z
  have i2 := integrableOn_expFs hlam hcl hBl z
  have i3 := integrableOn_expFs hlam hc hB z
  have hderiv : ∀ s ∈ Set.Ioi (0:ℝ), HasDerivAt (fun s => exp (-(lam * s)) * Fs g z s)
      (exp (-(lam * s)) * Fs (dir (eT d) g) z s + (1 / 2) * (exp (-(lam * s)) * Fs (lapX g) z s) -
        lam * (exp (-(lam * s)) * Fs g z s)) s := by
    intro s hs0
    have he : HasDerivAt (fun s : ℝ => exp (-(lam * s))) (exp (-(lam * s)) * (-lam)) s := by
      have := ((hasDerivAt_id s).const_mul lam).neg.exp
      simpa using this
    refine (he.mul (hasDerivAt_Fs hg hs z hs0)).congr_deriv ?_
    ring
  have hint : IntegrableOn (fun s => exp (-(lam * s)) * Fs (dir (eT d) g) z s +
      (1 / 2) * (exp (-(lam * s)) * Fs (lapX g) z s) - lam * (exp (-(lam * s)) * Fs g z s)) (Set.Ioi 0) :=
    (i1.add (i2.const_mul _)).sub (i3.const_mul _)
  have hcont : ContinuousWithinAt (fun s => exp (-(lam * s)) * Fs g z s) (Set.Ici 0) 0 :=
    ((by fun_prop : Continuous (fun s : ℝ => exp (-(lam * s)))).mul (continuous_Fs hc hB z)).continuousWithinAt
  have hlim : Tendsto (fun s => exp (-(lam * s)) * Fs g z s) atTop (𝓝 0) := by
    have h0 : Tendsto (fun s : ℝ => exp (-(lam * s)) * B) atTop (𝓝 0) := by
      have : Tendsto (fun s : ℝ => exp (-(lam * s))) atTop (𝓝 0) := by
        have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hlam)
        simpa [Function.comp_def] using this
      simpa using this.mul_const B
    refine squeeze_zero_norm (fun s => ?_) h0
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_left (abs_Fs_le hB z s) (exp_pos _).le
  have hF := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hlim
  have hF0 : Fs g z 0 = g z := by
    unfold Fs
    simp only [Real.sqrt_zero, zero_smul, Prod.mk_zero_zero, add_zero]
    rw [integral_mul_const, integral_gam, one_mul]
  have j1 : IntegrableOn (fun s => exp (-(lam * s)) * Fs (dir (eT d) g) z s +
      (1 / 2) * (exp (-(lam * s)) * Fs (lapX g) z s)) (Set.Ioi 0) := i1.add (i2.const_mul _)
  have j2 : IntegrableOn (fun s => lam * (exp (-(lam * s)) * Fs g z s)) (Set.Ioi 0) := i3.const_mul _
  have j3 : IntegrableOn (fun s => (1 / 2) * (exp (-(lam * s)) * Fs (lapX g) z s)) (Set.Ioi 0) :=
    i2.const_mul _
  rw [integral_sub j1 j2, integral_add i1 j3, integral_const_mul, integral_const_mul] at hF
  rw [hF, hF0]; simp
end LevyU
end
section
set_option linter.unusedSectionVars false
open Filter Topology Real
namespace ParabolicCZ
lemma pow_mul_exp_neg_le (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : x ^ m * exp (-x) ≤ m.factorial := by
  have h := Real.pow_div_factorial_le_exp _ hx m
  rw [div_le_iff₀ (by positivity)] at h
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos x)]
  linarith
lemma one_add_pow_three_mul_exp_le {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) ^ 3 * exp (-x / 2) ≤ 4000 * exp (-x / 4) := by
  have h1 : (1 + x) ^ 3 ≤ 8 * (1 + x ^ 3) := by nlinarith [sq_nonneg (x - 1), sq_nonneg x, mul_nonneg hx (sq_nonneg (x-1))]
  have h2 : (x / 4) ^ 3 * exp (-(x / 4)) ≤ 6 := by
    have := pow_mul_exp_neg_le 3 (show 0 ≤ x / 4 by positivity); simpa [Nat.factorial] using this
  have he : exp (-x / 2) = exp (-x / 4) * exp (-(x / 4)) := by rw [← exp_add]; ring_nf
  have hpos := exp_pos (-x / 4)
  have hpos2 := exp_pos (-(x / 4))
  have hle : exp (-(x / 4)) ≤ 1 := exp_le_one_iff.2 (by linarith)
  rw [he]
  have h3 : x ^ 3 * exp (-(x / 4)) ≤ 384 := by nlinarith
  calc (1 + x) ^ 3 * (exp (-x / 4) * exp (-(x / 4)))
      ≤ 8 * (1 + x ^ 3) * (exp (-x / 4) * exp (-(x / 4))) := by gcongr
    _ = 8 * exp (-x / 4) * (exp (-(x / 4)) + x ^ 3 * exp (-(x / 4))) := by ring
    _ ≤ 8 * exp (-x / 4) * (1 + 384) := by gcongr
    _ ≤ 4000 * exp (-x / 4) := by nlinarith
lemma rpow_neg_mul_exp_le (a : ℝ) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ s q : ℝ, 0 < s → 0 ≤ q →
      s ^ (-a) * exp (-q / (4 * s)) ≤ C * (max s q) ^ (-a) := by
  set m := ⌈a⌉₊
  refine ⟨(m.factorial : ℝ) * 4 ^ m + 1, by positivity, fun s q hs hq => ?_⟩
  rcases le_or_gt q s with hqs | hqs
  · rw [max_eq_left hqs]
    have : exp (-q / (4 * s)) ≤ 1 := exp_le_one_iff.2 (by
      have : 0 ≤ q / (4 * s) := by positivity
      rw [neg_div]; linarith)
    have hp : 0 < s ^ (-a) := rpow_pos_of_pos hs _
    have h0 : (0:ℝ) ≤ m.factorial * 4 ^ m := by positivity
    calc s ^ (-a) * exp (-q / (4 * s)) ≤ s ^ (-a) * 1 := by gcongr
      _ ≤ ((m.factorial : ℝ) * 4 ^ m + 1) * s ^ (-a) := by nlinarith
  · rw [max_eq_right hqs.le]
    have hq0 : 0 < q := hs.trans hqs
    set x := q / (4 * s) with hx
    have hx0 : 0 < x := by positivity
    have h1 : x ^ m * exp (-x) ≤ m.factorial := pow_mul_exp_neg_le m hx0.le
    have hexp : exp (-q / (4 * s)) ≤ m.factorial * (4 * s / q) ^ m := by
      rw [neg_div, ← hx]
      have : (4 * s / q) = x⁻¹ := by rw [hx, inv_div]
      rw [this, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      linarith [mul_comm (x ^ m) (exp (-x))]
    have hsq : 0 < s / q := by positivity
    have hsq1 : s / q ≤ 1 := (div_le_one hq0).2 hqs.le
    have hma : (s / q) ^ (m : ℝ) ≤ (s / q) ^ a :=
      rpow_le_rpow_of_exponent_ge hsq hsq1 (Nat.le_ceil a)
    have key : s ^ (-a) * (s / q) ^ a = q ^ (-a) := by
      rw [div_rpow hs.le hq0.le, rpow_neg hs.le, rpow_neg hq0.le]
      field_simp
    calc s ^ (-a) * exp (-q / (4 * s)) ≤ s ^ (-a) * (m.factorial * (4 * s / q) ^ m) := by
          gcongr
      _ = (m.factorial * 4 ^ m) * (s ^ (-a) * (s / q) ^ (m : ℝ)) := by
          rw [rpow_natCast, mul_div_assoc, mul_pow]; ring
      _ ≤ (m.factorial * 4 ^ m) * (s ^ (-a) * (s / q) ^ a) := by gcongr
      _ = (m.factorial * 4 ^ m) * q ^ (-a) := by rw [key]
      _ ≤ ((m.factorial : ℝ) * 4 ^ m + 1) * q ^ (-a) := by
          gcongr; linarith
lemma envelope_le (a : ℝ) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ s q : ℝ, 0 < s → 0 ≤ q →
      s ^ (-a) * ((1 + q / s) ^ 3 * exp (-(q / s) / 2)) ≤ C * (max s q) ^ (-a) := by
  obtain ⟨C, hC, h⟩ := rpow_neg_mul_exp_le a ha
  refine ⟨4000 * C, by positivity, fun s q hs hq => ?_⟩
  have h1 := one_add_pow_three_mul_exp_le (show 0 ≤ q / s by positivity)
  have h2 := h s q hs hq
  have e : -(q / s) / 4 = -q / (4 * s) := by field_simp
  rw [e] at h1
  have hp : 0 ≤ s ^ (-a) := (rpow_pos_of_pos hs _).le
  calc s ^ (-a) * ((1 + q / s) ^ 3 * exp (-(q / s) / 2)) ≤ s ^ (-a) * (4000 * exp (-q / (4 * s))) := by
        gcongr
    _ = 4000 * (s ^ (-a) * exp (-q / (4 * s))) := by ring
    _ ≤ 4000 * (C * (max s q) ^ (-a)) := by gcongr
    _ = 4000 * C * (max s q) ^ (-a) := by ring
end ParabolicCZ
end
section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Real FourierTransform
open scoped RealInnerProductSpace
namespace ParabolicCZ
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
lemma hasFDerivAt_fourier_apply (h : V → ℂ) (hh : Integrable h) (hvh : Integrable (fun v => ‖v‖ * ‖h v‖))
    (w : V) : ∃ D : V →L[ℝ] ℂ, HasFDerivAt (𝓕 h) D w ∧
      ∀ u, D u = 𝓕 (fun v => (-(2 * π * Complex.I) * (⟪v, u⟫ : ℂ)) * h v) w := by
  refine ⟨_, Real.hasFDerivAt_fourier hh hvh w, fun u => ?_⟩
  have hint : Integrable (fun v => VectorFourier.fourierSMulRight (innerSL ℝ) h v) := by
    refine Integrable.mono' (hvh.const_mul (2 * π)) hh.aestronglyMeasurable.fourierSMulRight ?_
    refine Eventually.of_forall (fun v => ?_)
    rw [VectorFourier.norm_fourierSMulRight, innerSL_apply_norm]; ring_nf; rfl
  rw [Real.fourier_continuousLinearMap_apply hint]
  refine congrArg (fun g : V → ℂ => 𝓕 g w) ?_
  funext v
  simp [VectorFourier.fourierSMulRight_apply, smul_eq_mul]
  rw [show ((innerSL ℝ) v) u = ⟪v, u⟫ from rfl]
  ring
lemma cexp_gauss_eq (b : ℝ) (v : V) : Complex.exp (-(b : ℂ) * (‖v‖ : ℂ) ^ 2) = ((exp (-b * ‖v‖ ^ 2) : ℝ) : ℂ) := by
  rw [Complex.ofReal_exp]; push_cast; ring_nf
lemma integrable_gauss {b : ℝ} (hb : 0 < b) : Integrable (fun v : V => exp (-b * ‖v‖ ^ 2)) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := V) (b := (b : ℂ)) (by simpa using hb) 0 0
  have h2 := h.norm
  refine h2.congr (Eventually.of_forall fun v => ?_)
  simp only [zero_mul, add_zero]
  rw [cexp_gauss_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
lemma integrable_sq_gauss {b : ℝ} (hb : 0 < b) : Integrable (fun v : V => ‖v‖ ^ 2 * exp (-b * ‖v‖ ^ 2)) := by
  refine Integrable.mono' ((integrable_gauss (V := V) (half_pos hb)).const_mul (2 / b))
    (by fun_prop) (Eventually.of_forall fun v => ?_)
  have hx := pow_mul_exp_neg_le 1 (show 0 ≤ b / 2 * ‖v‖ ^ 2 by positivity)
  simp only [pow_one, Nat.factorial_one, Nat.cast_one] at hx
  have he : exp (-b * ‖v‖ ^ 2) = exp (-(b / 2) * ‖v‖ ^ 2) * exp (-(b / 2 * ‖v‖ ^ 2)) := by
    rw [← exp_add]; ring_nf
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), he]
  have h1 : ‖v‖ ^ 2 * exp (-(b / 2 * ‖v‖ ^ 2)) ≤ 2 / b := by
    rw [le_div_iff₀ hb]; nlinarith
  have := exp_pos (-(b / 2) * ‖v‖ ^ 2)
  calc ‖v‖ ^ 2 * (exp (-(b / 2) * ‖v‖ ^ 2) * exp (-(b / 2 * ‖v‖ ^ 2)))
      = (‖v‖ ^ 2 * exp (-(b / 2 * ‖v‖ ^ 2))) * exp (-(b / 2) * ‖v‖ ^ 2) := by ring
    _ ≤ 2 / b * exp (-(b / 2) * ‖v‖ ^ 2) := by gcongr
lemma integrable_norm_gauss {b : ℝ} (hb : 0 < b) : Integrable (fun v : V => ‖v‖ * exp (-b * ‖v‖ ^ 2)) := by
  refine Integrable.mono' ((integrable_gauss (V := V) hb).add (integrable_sq_gauss (V := V) hb))
    (by fun_prop) (Eventually.of_forall fun v => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have := exp_pos (-b * ‖v‖ ^ 2)
  have h : ‖v‖ ≤ 1 + ‖v‖ ^ 2 := by nlinarith [sq_nonneg (‖v‖ - 1)]
  calc ‖v‖ * exp (-b * ‖v‖ ^ 2) ≤ (1 + ‖v‖ ^ 2) * exp (-b * ‖v‖ ^ 2) := by gcongr
    _ = _ := by simp only [Pi.add_apply]; ring
noncomputable def gaussC (b : ℝ) (v : V) : ℂ := Complex.exp (-(b : ℂ) * (‖v‖ : ℂ) ^ 2)
lemma norm_gaussC (b : ℝ) (v : V) : ‖gaussC b v‖ = exp (-b * ‖v‖ ^ 2) := by
  rw [gaussC, cexp_gauss_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
noncomputable def mom1 (b : ℝ) (u : V) (v : V) : ℂ := (-(2 * π * Complex.I) * (⟪v, u⟫ : ℂ)) * gaussC b v
noncomputable def mom2 (b : ℝ) (u u' : V) (v : V) : ℂ :=
  (-(2 * π * Complex.I) * (⟪v, u'⟫ : ℂ)) * mom1 b u v
lemma norm_mom1_le (b : ℝ) (u v : V) : ‖mom1 b u v‖ ≤ 2 * π * ‖u‖ * (‖v‖ * exp (-b * ‖v‖ ^ 2)) := by
  rw [mom1, norm_mul, norm_mul, norm_neg, norm_gaussC, Complex.norm_real, Real.norm_eq_abs]
  have h1 : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by
    rw [norm_mul, Complex.norm_I, mul_one, norm_mul]; simp [abs_of_pos pi_pos]
  rw [h1]
  have h2 : |⟪v, u⟫| ≤ ‖v‖ * ‖u‖ := abs_real_inner_le_norm v u
  have := exp_pos (-b * ‖v‖ ^ 2)
  calc 2 * π * |⟪v, u⟫| * exp (-b * ‖v‖ ^ 2) ≤ 2 * π * (‖v‖ * ‖u‖) * exp (-b * ‖v‖ ^ 2) := by gcongr
    _ = _ := by ring
lemma norm_mom2_le (b : ℝ) (u u' v : V) :
    ‖mom2 b u u' v‖ ≤ 4 * π ^ 2 * ‖u‖ * ‖u'‖ * (‖v‖ ^ 2 * exp (-b * ‖v‖ ^ 2)) := by
  rw [mom2, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  have h1 : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by
    rw [norm_mul, Complex.norm_I, mul_one, norm_mul]; simp [abs_of_pos pi_pos]
  rw [h1]
  have h2 : |⟪v, u'⟫| ≤ ‖v‖ * ‖u'‖ := abs_real_inner_le_norm v u'
  have h3 := norm_mom1_le b u v
  have := exp_pos (-b * ‖v‖ ^ 2)
  calc 2 * π * |⟪v, u'⟫| * ‖mom1 b u v‖ ≤ 2 * π * (‖v‖ * ‖u'‖) * (2 * π * ‖u‖ * (‖v‖ * exp (-b * ‖v‖ ^ 2))) := by
        gcongr
    _ = _ := by ring
lemma continuous_gaussC (b : ℝ) : Continuous (gaussC (V := V) b) := by
  unfold gaussC; fun_prop
lemma continuous_mom1 (b : ℝ) (u : V) : Continuous (mom1 b u) := by
  unfold mom1; have := continuous_gaussC (V := V) b; fun_prop
lemma continuous_mom2 (b : ℝ) (u u' : V) : Continuous (mom2 b u u') := by
  unfold mom2; have := continuous_mom1 (V := V) b u; fun_prop
lemma integrable_gaussC {b : ℝ} (hb : 0 < b) : Integrable (gaussC (V := V) b) := by
  refine Integrable.mono' (integrable_gauss (V := V) hb) (continuous_gaussC b).aestronglyMeasurable
    (Eventually.of_forall fun v => (norm_gaussC b v).le)
lemma integrable_norm_mul_gaussC {b : ℝ} (hb : 0 < b) : Integrable (fun v : V => ‖v‖ * ‖gaussC b v‖) := by
  simp_rw [norm_gaussC]; exact integrable_norm_gauss hb
lemma integrable_mom1 {b : ℝ} (hb : 0 < b) (u : V) : Integrable (mom1 b u) :=
  Integrable.mono' ((integrable_norm_gauss (V := V) hb).const_mul (2 * π * ‖u‖))
    (continuous_mom1 b u).aestronglyMeasurable (Eventually.of_forall fun v => norm_mom1_le b u v)
lemma integrable_norm_mul_mom1 {b : ℝ} (hb : 0 < b) (u : V) : Integrable (fun v => ‖v‖ * ‖mom1 b u v‖) := by
  refine Integrable.mono' ((integrable_sq_gauss (V := V) hb).const_mul (2 * π * ‖u‖))
    (by have := continuous_mom1 (V := V) b u; fun_prop) (Eventually.of_forall fun v => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have := norm_mom1_le b u v
  calc ‖v‖ * ‖mom1 b u v‖ ≤ ‖v‖ * (2 * π * ‖u‖ * (‖v‖ * exp (-b * ‖v‖ ^ 2))) := by gcongr
    _ = _ := by ring
lemma integrable_mom2 {b : ℝ} (hb : 0 < b) (u u' : V) : Integrable (mom2 b u u') :=
  Integrable.mono' ((integrable_sq_gauss (V := V) hb).const_mul (4 * π ^ 2 * ‖u‖ * ‖u'‖))
    (continuous_mom2 b u u').aestronglyMeasurable (Eventually.of_forall fun v => norm_mom2_le b u u' v)
noncomputable def amp (b : ℝ) : ℂ := ((π : ℂ) / b) ^ ((Module.finrank ℝ V : ℂ) / 2)
lemma fourier_gaussC {b : ℝ} (hb : 0 < b) (w : V) :
    𝓕 (gaussC (V := V) b) w = amp (V := V) b * ((exp (-(π ^ 2 / b) * ‖w‖ ^ 2) : ℝ) : ℂ) := by
  have := fourier_gaussian_innerProductSpace (V := V) (b := (b : ℂ)) (by simpa using hb) w
  unfold gaussC amp
  convert this using 2
  rw [Complex.ofReal_exp]; push_cast; ring_nf
lemma hasFDerivAt_e (c : ℝ) (w : V) :
    HasFDerivAt (fun w : V => exp (-c * ‖w‖ ^ 2))
      (exp (-c * ‖w‖ ^ 2) • ((-c) • (2 • innerSL ℝ w))) w :=
  ((hasStrictFDerivAt_norm_sq w).hasFDerivAt.const_mul (-c)).exp
lemma fourier_mom1 {b : ℝ} (hb : 0 < b) (u w : V) :
    𝓕 (mom1 b u) w = amp (V := V) b *
      ((exp (-(π ^ 2 / b) * ‖w‖ ^ 2) * (-(π ^ 2 / b) * (2 * ⟪w, u⟫)) : ℝ) : ℂ) := by
  obtain ⟨D, hD, hDu⟩ := hasFDerivAt_fourier_apply (gaussC (V := V) b) (integrable_gaussC hb)
    (integrable_norm_mul_gaussC hb) w
  have hF : 𝓕 (gaussC (V := V) b) = fun w => amp (V := V) b * ((exp (-(π ^ 2 / b) * ‖w‖ ^ 2) : ℝ) : ℂ) :=
    funext (fourier_gaussC hb)
  have hD' := ((Complex.ofRealCLM.hasFDerivAt.comp w (hasFDerivAt_e (V := V) (π ^ 2 / b) w)).const_mul
    (amp (V := V) b))
  have hD'' : HasFDerivAt (𝓕 (gaussC (V := V) b))
      (amp (V := V) b • Complex.ofRealCLM.comp
        (exp (-(π ^ 2 / b) * ‖w‖ ^ 2) • (-(π ^ 2 / b)) • (2 • innerSL ℝ w))) w := by
    rw [hF]; exact hD'
  have hDD := hD.unique hD''
  have := hDu u
  rw [hDD] at this
  have e : (fun v => (-(2 * π * Complex.I) * (⟪v, u⟫ : ℂ)) * gaussC b v) = mom1 b u := rfl
  rw [e] at this
  rw [← this]
  simp [real_inner_comm]
lemma fourier_mom2 {b : ℝ} (hb : 0 < b) (u u' w : V) :
    𝓕 (mom2 b u u') w = amp (V := V) b *
      ((exp (-(π ^ 2 / b) * ‖w‖ ^ 2) *
        ((-(π ^ 2 / b) * (2 * ⟪w, u'⟫)) * (-(π ^ 2 / b) * (2 * ⟪w, u⟫)) +
          (-(π ^ 2 / b) * (2 * ⟪u', u⟫))) : ℝ) : ℂ) := by
  set c := π ^ 2 / b
  obtain ⟨D, hD, hDu⟩ := hasFDerivAt_fourier_apply (mom1 (V := V) b u) (integrable_mom1 hb u)
    (integrable_norm_mul_mom1 hb u) w
  have hF : 𝓕 (mom1 (V := V) b u) =
      fun w => amp (V := V) b * ((exp (-c * ‖w‖ ^ 2) * (-c * (2 * ⟪w, u⟫)) : ℝ) : ℂ) :=
    funext (fourier_mom1 hb u)
  have hi : HasFDerivAt (fun w : V => -c * (2 * ⟪w, u⟫)) ((-c) • (2 • (innerSL ℝ u))) w := by
    have : (fun w : V => -c * (2 * ⟪w, u⟫)) = fun w => (-c) * (2 * (innerSL ℝ u) w) := by
      funext w; simp [real_inner_comm]
    rw [this]
    exact (((innerSL ℝ u).hasFDerivAt).const_mul 2).const_mul (-c) |>.congr_fderiv (by
      ext v; simp)
  have hg := (hasFDerivAt_e (V := V) c w).mul hi
  have hD' := (Complex.ofRealCLM.hasFDerivAt.comp w hg).const_mul (amp (V := V) b)
  have hD'' := hD'.congr_of_eventuallyEq (f₁ := 𝓕 (mom1 (V := V) b u))
    (Eventually.of_forall fun y => congrFun hF y)
  have hDD := hD.unique hD''
  have := hDu u'
  rw [hDD] at this
  have e : (fun v => (-(2 * π * Complex.I) * (⟪v, u'⟫ : ℂ)) * mom1 b u v) = mom2 b u u' := rfl
  rw [e] at this
  rw [← this]
  simp [real_inner_comm]
  ring
lemma integrable_fourier_integrand (h : V → ℂ) (hh : Integrable h) (w : V) :
    Integrable (fun v => Complex.exp ((↑(-2 * π * ⟪v, w⟫) * Complex.I)) * h v) := by
  refine Integrable.mono' hh.norm ?_ (Eventually.of_forall fun v => ?_)
  · exact (by fun_prop : Continuous fun v : V => Complex.exp ((↑(-2 * π * ⟪v, w⟫) * Complex.I))).aestronglyMeasurable.mul
      hh.aestronglyMeasurable
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
lemma fourier_lin (f g : V → ℂ) (hf : Integrable f) (hg : Integrable g) (α β : ℂ) (w : V) :
    𝓕 (fun v => α * f v + β * g v) w = α * 𝓕 f w + β * 𝓕 g w := by
  simp only [Real.fourier_eq', smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add]
  · congr 1; funext v; ring
  · exact (integrable_fourier_integrand f hf w).const_mul α
  · exact (integrable_fourier_integrand g hg w).const_mul β
end ParabolicCZ
end
section
set_option linter.unusedSectionVars false
open Filter Topology Real
namespace ParabolicCZ
variable {d : ℕ} (a b : Fin d)
noncomputable def kd : ℝ := if a = b then 1 else 0
lemma abs_kd_le : |kd a b| ≤ 1 := by unfold kd; split_ifs <;> simp
noncomputable def G (s : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  s ^ (-(d : ℝ) / 2) * exp (-(‖ξ‖ ^ 2) / (2 * s)) * (ξ a * ξ b / s ^ 2 - kd a b / s)
lemma abs_apply_le_norm (ξ : EuclideanSpace ℝ (Fin d)) (i : Fin d) : |ξ i| ≤ ‖ξ‖ := by
  have := PiLp.norm_apply_le ξ i; simpa using this
lemma abs_mul_apply_le (ξ η : EuclideanSpace ℝ (Fin d)) (i j : Fin d) : |ξ i * η j| ≤ ‖ξ‖ * ‖η‖ := by
  rw [abs_mul]; exact mul_le_mul (abs_apply_le_norm ξ i) (abs_apply_le_norm η j) (abs_nonneg _) (norm_nonneg _)
noncomputable def env (m s q : ℝ) : ℝ := s ^ (-m) * ((1 + q / s) ^ 3 * exp (-(q / s) / 2))
lemma env_nonneg (m s q : ℝ) (hs : 0 < s) (hq : 0 ≤ q) : 0 ≤ env m s q := by
  unfold env; have := rpow_pos_of_pos hs (-m); positivity
lemma exp_eq_env (s q : ℝ) (hs : 0 < s) : exp (-q / (2 * s)) = exp (-(q / s) / 2) := by
  congr 1; field_simp
lemma rpow_split (s m : ℝ) (hs : 0 < s) (k : ℝ) : s ^ (-(m + k)) = s ^ (-m) * s ^ (-k) := by
  rw [neg_add, rpow_add hs]
lemma abs_G_le (s : ℝ) (hs : 0 < s) (ξ : EuclideanSpace ℝ (Fin d)) :
    |G a b s ξ| ≤ env ((d : ℝ) / 2 + 1) s (‖ξ‖ ^ 2) := by
  set q := ‖ξ‖ ^ 2
  set x := q / s
  have hx : 0 ≤ x := by positivity
  have hP : |ξ a * ξ b / s ^ 2 - kd a b / s| ≤ s ^ (-(1:ℝ)) * (1 + x) := by
    have h1 : |ξ a * ξ b| ≤ q := by have := abs_mul_apply_le ξ ξ a b; simpa [q, sq] using this
    have h2 := abs_kd_le a b
    rw [rpow_neg_one]
    calc |ξ a * ξ b / s ^ 2 - kd a b / s| ≤ |ξ a * ξ b| / s ^ 2 + |kd a b| / s := by
          refine (abs_sub _ _).trans ?_
          rw [abs_div, abs_div, abs_of_pos (by positivity : (0:ℝ) < s ^ 2), abs_of_pos hs]
      _ ≤ q / s ^ 2 + 1 / s := by gcongr
      _ = s⁻¹ * (1 + x) := by simp only [x]; field_simp; ring
  have hE := exp_pos (-(x) / 2)
  have h3 : (1 + x) ≤ (1 + x) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  unfold G env
  rw [abs_mul, abs_mul, abs_of_pos (rpow_pos_of_pos hs _), abs_of_pos (exp_pos _), exp_eq_env _ _ hs,
    show -((d : ℝ) / 2 + 1) = -(d : ℝ) / 2 + -1 by ring, rpow_add hs]
  have hp1 := rpow_pos_of_pos hs (-(d:ℝ)/2)
  have hp2 := rpow_pos_of_pos hs (-1:ℝ)
  calc s ^ (-(d:ℝ) / 2) * exp (-x / 2) * |ξ a * ξ b / s ^ 2 - kd a b / s|
      ≤ s ^ (-(d:ℝ) / 2) * exp (-x / 2) * (s ^ (-(1:ℝ)) * (1 + x)) := by gcongr
    _ ≤ s ^ (-(d:ℝ) / 2) * exp (-x / 2) * (s ^ (-(1:ℝ)) * (1 + x) ^ 3) := by gcongr
    _ = s ^ (-(d:ℝ) / 2) * s ^ (-1:ℝ) * ((1 + x) ^ 3 * exp (-x / 2)) := by ring
noncomputable def Gsp (s : ℝ) (ξ η : EuclideanSpace ℝ (Fin d)) (θ : ℝ) : ℝ :=
  s ^ (-(d : ℝ) / 2) * exp (-(‖ξ - θ • η‖ ^ 2) / (2 * s)) *
    ((inner ℝ (ξ - θ • η) η / s) * ((ξ - θ • η) a * (ξ - θ • η) b / s ^ 2 - kd a b / s) +
      (-(η a * (ξ - θ • η) b + (ξ - θ • η) a * η b)) / s ^ 2)
lemma hasDerivAt_G_seg (s : ℝ) (ξ η : EuclideanSpace ℝ (Fin d)) (θ : ℝ) :
    HasDerivAt (fun θ => G a b s (ξ - θ • η)) (Gsp a b s ξ η θ) θ := by
  have hu : HasDerivAt (fun θ : ℝ => ξ - θ • η) (-η) θ := by
    simpa using ((hasDerivAt_id θ).smul_const η).const_sub ξ
  have hn : HasDerivAt (fun θ : ℝ => ‖ξ - θ • η‖ ^ 2) (2 * inner ℝ (ξ - θ • η) (-η)) θ := hu.norm_sq
  have hE : HasDerivAt (fun θ : ℝ => exp (-(‖ξ - θ • η‖ ^ 2) / (2 * s)))
      (exp (-(‖ξ - θ • η‖ ^ 2) / (2 * s)) * (-(2 * inner ℝ (ξ - θ • η) (-η)) / (2 * s))) θ :=
    (hn.neg.div_const (2 * s)).exp
  have hc : ∀ i, HasDerivAt (fun θ : ℝ => (ξ - θ • η) i) (-(η i)) θ := by
    intro i
    have : (fun θ : ℝ => (ξ - θ • η) i) = fun θ => ξ i - θ * η i := by
      funext θ; simp
    rw [this]
    simpa using ((hasDerivAt_id θ).mul_const (η i)).const_sub (ξ i)
  have hP : HasDerivAt (fun θ : ℝ => (ξ - θ • η) a * (ξ - θ • η) b / s ^ 2 - kd a b / s)
      ((-(η a) * (ξ - θ • η) b + (ξ - θ • η) a * (-(η b))) / s ^ 2) θ :=
    (((hc a).mul (hc b)).div_const (s ^ 2)).sub_const _
  have h2 := (hE.const_mul (s ^ (-(d : ℝ) / 2))).mul hP
  refine h2.congr_deriv ?_
  unfold Gsp
  rw [inner_neg_right]; ring
lemma abs_Gsp_le (s : ℝ) (hs : 0 < s) (ξ η : EuclideanSpace ℝ (Fin d)) (θ : ℝ) :
    |Gsp a b s ξ η θ| ≤ 3 * ‖η‖ * env ((d : ℝ) / 2 + 3 / 2) s (‖ξ - θ • η‖ ^ 2) := by
  set u := ξ - θ • η
  set q := ‖u‖ ^ 2
  set x := q / s
  have hx : 0 ≤ x := by positivity
  have hP : |u a * u b / s ^ 2 - kd a b / s| ≤ s⁻¹ * (1 + x) := by
    have h1 : |u a * u b| ≤ q := by have := abs_mul_apply_le u u a b; simpa [q, sq] using this
    have h2 := abs_kd_le a b
    calc |u a * u b / s ^ 2 - kd a b / s| ≤ |u a * u b| / s ^ 2 + |kd a b| / s := by
          refine (abs_sub _ _).trans ?_
          rw [abs_div, abs_div, abs_of_pos (by positivity : (0:ℝ) < s ^ 2), abs_of_pos hs]
      _ ≤ q / s ^ 2 + 1 / s := by gcongr
      _ = s⁻¹ * (1 + x) := by simp only [x]; field_simp; ring
  have hI : |inner ℝ u η| ≤ ‖u‖ * ‖η‖ := abs_real_inner_le_norm u η
  have hQ : |η a * u b + u a * η b| ≤ 2 * (‖u‖ * ‖η‖) := by
    have h1 := abs_mul_apply_le η u a b
    have h2 := abs_mul_apply_le u η a b
    calc |η a * u b + u a * η b| ≤ |η a * u b| + |u a * η b| := abs_add_le _ _
      _ ≤ ‖η‖ * ‖u‖ + ‖u‖ * ‖η‖ := add_le_add h1 h2
      _ = 2 * (‖u‖ * ‖η‖) := by ring
  have hsq : ‖u‖ * s ^ (-(1:ℝ)/2) ≤ 1 + x := by
    have hy : (‖u‖ * s ^ (-(1:ℝ)/2)) ^ 2 = x := by
      rw [mul_pow, ← rpow_natCast (s ^ (-(1:ℝ)/2)), ← rpow_mul hs.le]
      norm_num
      rw [rpow_neg_one]; simp only [x, q]; field_simp
    nlinarith [sq_nonneg (‖u‖ * s ^ (-(1:ℝ)/2) - 1)]
  have hu0 : 0 ≤ ‖u‖ * s ^ (-(1:ℝ)/2) := by have := rpow_pos_of_pos hs (-(1:ℝ)/2); positivity
  have hE := exp_pos (-(x) / 2)
  have hpd := rpow_pos_of_pos hs (-(d:ℝ)/2)
  have hp32 := rpow_pos_of_pos hs (-(3:ℝ)/2)
  have e2 : s⁻¹ * s⁻¹ = s ^ (-(3:ℝ)/2) * s ^ (-(1:ℝ)/2) := by
    rw [← rpow_add hs, ← rpow_neg_one, ← rpow_add hs]; norm_num
  have key : |Gsp a b s ξ η θ| ≤ s ^ (-(d:ℝ)/2) * exp (-x / 2) *
      (‖η‖ * (s ^ (-(3:ℝ)/2) * (‖u‖ * s ^ (-(1:ℝ)/2))) * (3 + x)) := by
    unfold Gsp
    rw [abs_mul, abs_mul, abs_of_pos hpd, abs_of_pos (exp_pos _), exp_eq_env _ _ hs]
    gcongr
    calc |inner ℝ u η / s * (u a * u b / s ^ 2 - kd a b / s) + -(η a * u b + u a * η b) / s ^ 2|
        ≤ |inner ℝ u η| / s * |u a * u b / s ^ 2 - kd a b / s| + |η a * u b + u a * η b| / s ^ 2 := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_div, abs_div, abs_neg, abs_of_pos hs, abs_of_pos (by positivity : (0:ℝ) < s ^ 2)]
      _ ≤ (‖u‖ * ‖η‖) / s * (s⁻¹ * (1 + x)) + 2 * (‖u‖ * ‖η‖) / s ^ 2 := by gcongr
      _ = ‖η‖ * ‖u‖ * (s⁻¹ * s⁻¹) * (3 + x) := by field_simp; ring
      _ = ‖η‖ * (s ^ (-(3:ℝ)/2) * (‖u‖ * s ^ (-(1:ℝ)/2))) * (3 + x) := by rw [e2]; ring
  refine key.trans ?_
  unfold env
  rw [show -((d : ℝ) / 2 + 3 / 2) = -(d : ℝ) / 2 + -(3:ℝ) / 2 by ring, rpow_add hs]
  have h3 : (1 + x) * (3 + x) ≤ 3 * (1 + x) ^ 3 := by nlinarith [sq_nonneg x, mul_nonneg hx (sq_nonneg x)]
  have hη := norm_nonneg η
  calc s ^ (-(d:ℝ)/2) * exp (-x / 2) * (‖η‖ * (s ^ (-(3:ℝ)/2) * (‖u‖ * s ^ (-(1:ℝ)/2))) * (3 + x))
      ≤ s ^ (-(d:ℝ)/2) * exp (-x / 2) * (‖η‖ * (s ^ (-(3:ℝ)/2) * (1 + x)) * (3 + x)) := by gcongr
    _ = s ^ (-(d:ℝ)/2) * s ^ (-(3:ℝ)/2) * ‖η‖ * exp (-x / 2) * ((1 + x) * (3 + x)) := by ring
    _ ≤ s ^ (-(d:ℝ)/2) * s ^ (-(3:ℝ)/2) * ‖η‖ * exp (-x / 2) * (3 * (1 + x) ^ 3) := by gcongr
    _ = 3 * ‖η‖ * (s ^ (-(d:ℝ)/2) * s ^ (-(3:ℝ)/2) * ((1 + x) ^ 3 * exp (-x / 2))) := by ring
noncomputable def Gt (s : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  s ^ (-(d : ℝ) / 2) * exp (-(‖ξ‖ ^ 2) / (2 * s)) *
    ((-(d : ℝ) / 2) * s⁻¹ * (ξ a * ξ b / s ^ 2 - kd a b / s) +
      ‖ξ‖ ^ 2 / (2 * s ^ 2) * (ξ a * ξ b / s ^ 2 - kd a b / s) +
      (-2 * (ξ a * ξ b) / s ^ 3 + kd a b / s ^ 2))
lemma hasDerivAt_G_time (s : ℝ) (hs : 0 < s) (ξ : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s => G a b s ξ) (Gt a b s ξ) s := by
  have hs0 : s ≠ 0 := hs.ne'
  have h1 : HasDerivAt (fun s : ℝ => s ^ (-(d : ℝ) / 2)) ((-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2 - 1)) s :=
    Real.hasDerivAt_rpow_const (Or.inl hs0)
  have hinv : HasDerivAt (fun s : ℝ => s⁻¹) (-(s ^ 2)⁻¹) s := hasDerivAt_inv hs0
  have h2 : HasDerivAt (fun s : ℝ => exp (-(‖ξ‖ ^ 2) / (2 * s))) (exp (-(‖ξ‖ ^ 2) / (2 * s)) * ((-(‖ξ‖ ^ 2) / 2) * (-(s ^ 2)⁻¹))) s := by
    have := (hinv.const_mul (-(‖ξ‖ ^ 2) / 2)).exp
    have e : (fun s : ℝ => exp (-(‖ξ‖ ^ 2) / (2 * s))) = fun s => exp ((-(‖ξ‖ ^ 2) / 2) * s⁻¹) := by
      funext s; congr 1; ring
    rw [e]; convert this using 2; ring
  have h3 : HasDerivAt (fun s : ℝ => ξ a * ξ b / s ^ 2 - kd a b / s)
      ((ξ a * ξ b) * (2 * s⁻¹ * (-(s ^ 2)⁻¹)) - kd a b * (-(s ^ 2)⁻¹)) s := by
    have := ((hinv.pow 2).const_mul (ξ a * ξ b)).sub (hinv.const_mul (kd a b))
    have e : (fun s : ℝ => ξ a * ξ b / s ^ 2 - kd a b / s) = fun s => ξ a * ξ b * s⁻¹ ^ 2 - kd a b * s⁻¹ := by
      funext s; ring
    rw [e]; refine this.congr_deriv ?_; norm_num <;> ring
  have h := (h1.mul h2).mul h3
  refine h.congr_deriv ?_
  unfold Gt
  simp only [Pi.mul_apply]
  rw [rpow_sub_one hs0]
  field_simp
  ring
lemma abs_Gt_le (s : ℝ) (hs : 0 < s) (ξ : EuclideanSpace ℝ (Fin d)) :
    |Gt a b s ξ| ≤ ((d : ℝ) / 2 + 3) * env ((d : ℝ) / 2 + 2) s (‖ξ‖ ^ 2) := by
  set q := ‖ξ‖ ^ 2
  set x := q / s
  have hx : 0 ≤ x := by positivity
  have hq : q = x * s := by simp only [x]; field_simp
  have h1 : |ξ a * ξ b| ≤ q := by have := abs_mul_apply_le ξ ξ a b; simpa [q, sq] using this
  have h2 := abs_kd_le a b
  have hP : |ξ a * ξ b / s ^ 2 - kd a b / s| ≤ s⁻¹ * (1 + x) := by
    calc |ξ a * ξ b / s ^ 2 - kd a b / s| ≤ |ξ a * ξ b| / s ^ 2 + |kd a b| / s := by
          refine (abs_sub _ _).trans ?_
          rw [abs_div, abs_div, abs_of_pos (by positivity : (0:ℝ) < s ^ 2), abs_of_pos hs]
      _ ≤ q / s ^ 2 + 1 / s := by gcongr
      _ = s⁻¹ * (1 + x) := by simp only [x]; field_simp; ring
  have hd : (0:ℝ) ≤ d := Nat.cast_nonneg d
  have hpd := rpow_pos_of_pos hs (-(d:ℝ)/2)
  have hsi : 0 < s⁻¹ := inv_pos.2 hs
  have key : |(-(d : ℝ) / 2) * s⁻¹ * (ξ a * ξ b / s ^ 2 - kd a b / s) +
      q / (2 * s ^ 2) * (ξ a * ξ b / s ^ 2 - kd a b / s) + (-2 * (ξ a * ξ b) / s ^ 3 + kd a b / s ^ 2)|
      ≤ (s⁻¹ * s⁻¹) * (((d : ℝ) / 2 + 3) * (1 + x) ^ 3) := by
    have e1 : |(-(d : ℝ) / 2) * s⁻¹ * (ξ a * ξ b / s ^ 2 - kd a b / s)| ≤ (d / 2) * s⁻¹ * (s⁻¹ * (1 + x)) := by
      rw [abs_mul, abs_mul, abs_of_pos hsi, abs_div, abs_neg, abs_of_nonneg hd]; norm_num
      gcongr
    have e2 : |q / (2 * s ^ 2) * (ξ a * ξ b / s ^ 2 - kd a b / s)| ≤ q / (2 * s ^ 2) * (s⁻¹ * (1 + x)) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ q / (2 * s ^ 2))]; gcongr
    have e3 : |-2 * (ξ a * ξ b) / s ^ 3 + kd a b / s ^ 2| ≤ 2 * q / s ^ 3 + 1 / s ^ 2 := by
      refine (abs_add_le _ _).trans ?_
      have h1'' : |-2 * (ξ a * ξ b)| ≤ 2 * q := by rw [abs_mul, abs_neg, abs_two]; linarith
      rw [abs_div, abs_div, abs_of_pos (by positivity : (0:ℝ) < s ^ 3),
        abs_of_pos (by positivity : (0:ℝ) < s ^ 2)]
      gcongr
    have hb : (d : ℝ) / 2 * (1 + x) + x * (1 + x) / 2 + (2 * x + 1) ≤ ((d : ℝ) / 2 + 3) * (1 + x) ^ 3 := by
      have : (1 + x) ≤ (1 + x) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
      have : x * (1 + x) ≤ (1 + x) ^ 3 := by nlinarith [mul_nonneg hx (sq_nonneg x), sq_nonneg x]
      nlinarith
    have eq : (d / 2) * s⁻¹ * (s⁻¹ * (1 + x)) + q / (2 * s ^ 2) * (s⁻¹ * (1 + x)) + (2 * q / s ^ 3 + 1 / s ^ 2)
        = (s⁻¹ * s⁻¹) * ((d : ℝ) / 2 * (1 + x) + x * (1 + x) / 2 + (2 * x + 1)) := by
      rw [hq]; field_simp
    calc _ ≤ _ := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add e1 e2)) e3)
      _ = _ := eq
      _ ≤ _ := by gcongr
  unfold Gt env
  rw [abs_mul, abs_mul, abs_of_pos hpd, abs_of_pos (exp_pos _), exp_eq_env _ _ hs]
  have hE := exp_pos (-(q / s) / 2)
  have e2 : s⁻¹ * s⁻¹ = s ^ (-(2:ℝ)) := by
    rw [rpow_neg hs.le, rpow_two, sq, mul_inv]
  rw [show -((d : ℝ) / 2 + 2) = -(d : ℝ) / 2 + -2 by ring, rpow_add hs]
  calc s ^ (-(d:ℝ)/2) * exp (-(q / s) / 2) * |_| ≤ s ^ (-(d:ℝ)/2) * exp (-(q / s) / 2) *
        ((s⁻¹ * s⁻¹) * (((d : ℝ) / 2 + 3) * (1 + x) ^ 3)) := by gcongr
    _ = _ := by rw [e2]; ring
end ParabolicCZ
end
section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Real FourierTransform
open scoped RealInnerProductSpace
namespace ParabolicCZ
variable {d : ℕ} (a b : Fin d)
lemma inner_single_eq (ξ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ⟪ξ, EuclideanSpace.single i (1 : ℝ)⟫ = ξ i := by
  simp [EuclideanSpace.inner_single_right]
lemma inner_single_single : ⟪EuclideanSpace.single b (1 : ℝ), EuclideanSpace.single a (1 : ℝ)⟫ = kd a b := by
  rw [inner_single_eq]; unfold kd; by_cases h : a = b <;> simp [h, EuclideanSpace.single_apply, eq_comm]
lemma G_eq_mom (s : ℝ) (hs : 0 < s) :
    (fun ξ : EuclideanSpace ℝ (Fin d) => (G a b s ξ : ℂ)) =
      fun ξ => ((s ^ (-(d : ℝ) / 2) / (-4 * π ^ 2 * s ^ 2) : ℝ) : ℂ) *
          mom2 (1 / (2 * s)) (EuclideanSpace.single a (1 : ℝ)) (EuclideanSpace.single b 1) ξ +
        ((-(s ^ (-(d : ℝ) / 2)) * kd a b / s : ℝ) : ℂ) * gaussC (1 / (2 * s)) ξ := by
  funext ξ
  unfold G mom2 mom1
  rw [gaussC, cexp_gauss_eq, inner_single_eq, inner_single_eq]
  have he : exp (-(1 / (2 * s)) * ‖ξ‖ ^ 2) = exp (-‖ξ‖ ^ 2 / (2 * s)) := by congr 1; field_simp
  rw [he]
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring
lemma fourier_G {s : ℝ} (hs : 0 < s) (w : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun ξ : EuclideanSpace ℝ (Fin d) => (G a b s ξ : ℂ)) w =
      ((-4 * π ^ 2 * (w a * w b) * s ^ (-(d : ℝ) / 2) * exp (-(2 * π ^ 2 * s) * ‖w‖ ^ 2) : ℝ) : ℂ) *
        amp (V := EuclideanSpace ℝ (Fin d)) (1 / (2 * s)) := by
  have hb0 : (0:ℝ) < 1 / (2 * s) := by positivity
  rw [G_eq_mom a b s hs, fourier_lin _ _ (integrable_mom2 hb0 _ _) (integrable_gaussC hb0),
    fourier_mom2 hb0, fourier_gaussC hb0, inner_single_eq, inner_single_eq, inner_single_single]
  have hc : π ^ 2 / (1 / (2 * s)) = 2 * π ^ 2 * s := by field_simp
  rw [hc]
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  push_cast
  field_simp
  ring
lemma norm_amp {s : ℝ} (hs : 0 < s) :
    ‖amp (V := EuclideanSpace ℝ (Fin d)) (1 / (2 * s))‖ = (2 * π * s) ^ ((d : ℝ) / 2) := by
  unfold amp
  rw [finrank_euclideanSpace_fin]
  have e1 : (π : ℂ) / ((1 / (2 * s) : ℝ) : ℂ) = ((2 * π * s : ℝ) : ℂ) := by
    have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    push_cast; field_simp
  rw [e1, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
  congr 1
  simp
lemma norm_fourier_G_le {s : ℝ} (hs : 0 < s) (w : EuclideanSpace ℝ (Fin d)) :
    ‖𝓕 (fun ξ : EuclideanSpace ℝ (Fin d) => (G a b s ξ : ℂ)) w‖ ≤
      4 * π ^ 2 * (2 * π) ^ ((d : ℝ) / 2) * (‖w‖ ^ 2 * exp (-(2 * π ^ 2 * s) * ‖w‖ ^ 2)) := by
  rw [fourier_G a b hs, norm_mul, norm_amp hs, Complex.norm_real, Real.norm_eq_abs]
  have h1 : |w a * w b| ≤ ‖w‖ * ‖w‖ := abs_mul_apply_le w w a b
  have hsp := rpow_pos_of_pos hs (-(d : ℝ) / 2)
  have he := exp_pos (-(2 * π ^ 2 * s) * ‖w‖ ^ 2)
  have e2 : s ^ (-(d : ℝ) / 2) * (2 * π * s) ^ ((d : ℝ) / 2) = (2 * π) ^ ((d : ℝ) / 2) := by
    rw [mul_rpow (by positivity) hs.le, neg_div, rpow_neg hs.le]
    have := rpow_pos_of_pos hs ((d : ℝ) / 2)
    field_simp
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos hsp, abs_of_pos he,
    show |(-4 : ℝ) * π ^ 2| = 4 * π ^ 2 by rw [abs_of_neg (by nlinarith [pi_pos])]; ring]
  calc 4 * π ^ 2 * |w a * w b| * s ^ (-(d : ℝ) / 2) * exp (-(2 * π ^ 2 * s) * ‖w‖ ^ 2) * (2 * π * s) ^ ((d : ℝ) / 2)
      = 4 * π ^ 2 * |w a * w b| * exp (-(2 * π ^ 2 * s) * ‖w‖ ^ 2) *
          (s ^ (-(d : ℝ) / 2) * (2 * π * s) ^ ((d : ℝ) / 2)) := by ring
    _ ≤ 4 * π ^ 2 * (‖w‖ * ‖w‖) * exp (-(2 * π ^ 2 * s) * ‖w‖ ^ 2) *
          (s ^ (-(d : ℝ) / 2) * (2 * π * s) ^ ((d : ℝ) / 2)) := by gcongr
    _ = _ := by rw [e2]; ring
end ParabolicCZ
end
section
set_option linter.unusedSectionVars false
open Filter Topology Real
namespace ParabolicCZ
lemma exists_deriv_smoothTransition_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |deriv smoothTransition x| ≤ C ∧ (1 < x → deriv smoothTransition x = 0) := by
  have hc : Continuous (deriv smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  have h0 : ∀ x, x < 0 → deriv smoothTransition x = 0 := by
    intro x hx
    have : smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hx] with y hy using Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
    rw [this.deriv_eq]; simp
  have h1 : ∀ x, 1 < x → deriv smoothTransition x = 0 := by
    intro x hx
    have : smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds hx] with y hy using Real.smoothTransition.one_of_one_le (le_of_lt hy)
    rw [this.deriv_eq]; simp
  refine ⟨max C 0, le_max_right _ _, fun x => ⟨?_, h1 x⟩⟩
  rcases lt_or_ge x 0 with hx | hx
  · rw [h0 x hx]; simp
  rcases le_or_gt x 1 with hx1 | hx1
  · exact (by simpa using hC x ⟨hx, hx1⟩ : |deriv smoothTransition x| ≤ C).trans (le_max_left _ _)
  · rw [h1 x hx1]; simp
variable {d : ℕ} (a b : Fin d)
noncomputable def psi (ε lam : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) (s : ℝ) : ℝ :=
  smoothTransition (s / ε - 1) * exp (-(lam * s)) * G a b s ξ
lemma psi_eq_zero {ε : ℝ} (hε : 0 < ε) (lam : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs : s ≤ ε) :
    psi a b ε lam ξ s = 0 := by
  have : smoothTransition (s / ε - 1) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by rw [sub_nonpos, div_le_one hε]; exact hs)
  unfold psi; simp [this]
lemma env_succ (m s q : ℝ) (hs : 0 < s) : s * env (m + 1) s q = env m s q := by
  unfold env; rw [show -(m + 1) = -m + -1 by ring, rpow_add hs, rpow_neg_one]; field_simp
lemma abs_psi_le {ε lam : ℝ} (hlam : 0 ≤ lam) (ξ : EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs : 0 < s) :
    |psi a b ε lam ξ s| ≤ env ((d : ℝ) / 2 + 1) s (‖ξ‖ ^ 2) := by
  unfold psi
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _), abs_of_pos (exp_pos _)]
  have h1 := Real.smoothTransition.le_one (s / ε - 1)
  have h2 : exp (-(lam * s)) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
  have h3 := abs_G_le a b s hs ξ
  calc smoothTransition (s / ε - 1) * exp (-(lam * s)) * |G a b s ξ| ≤ 1 * 1 * |G a b s ξ| := by
        gcongr
    _ ≤ _ := by simpa using h3
lemma deriv_psi : ∃ A : ℝ, 0 ≤ A ∧ ∀ ε : ℝ, 0 < ε → ∀ lam : ℝ, 0 ≤ lam →
    ∀ ξ : EuclideanSpace ℝ (Fin d), ∀ s : ℝ, ∃ D : ℝ, HasDerivAt (psi a b ε lam ξ) D s ∧
      (s ≤ 0 → D = 0) ∧ (0 < s → |D| ≤ A * env ((d : ℝ) / 2 + 2) s (‖ξ‖ ^ 2)) := by
  obtain ⟨Cχ, hCχ, hχ⟩ := exists_deriv_smoothTransition_bound
  refine ⟨2 * Cχ + 1 + ((d : ℝ) / 2 + 3), by positivity, fun ε hε lam hlam ξ s => ?_⟩
  rcases le_or_gt s 0 with hs | hs
  · refine ⟨0, ?_, fun _ => rfl, fun h => absurd h (not_lt.2 hs)⟩
    have : psi a b ε lam ξ =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds (show s < ε by linarith)] with y hy using psi_eq_zero a b hε lam ξ hy.le
    exact (hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq this
  set q := ‖ξ‖ ^ 2
  have hχd : HasDerivAt (fun s => smoothTransition (s / ε - 1)) (deriv smoothTransition (s / ε - 1) * (1 / ε)) s := by
    have h1 : HasDerivAt (fun s : ℝ => s / ε - 1) (1 / ε) s := by
      simpa using ((hasDerivAt_id s).div_const ε).sub_const 1
    have h2 : HasDerivAt smoothTransition (deriv smoothTransition (s / ε - 1)) (s / ε - 1) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
    exact h2.comp s h1
  have hed : HasDerivAt (fun s => exp (-(lam * s))) (exp (-(lam * s)) * (-lam)) s := by
    have := ((hasDerivAt_id s).const_mul lam).neg.exp
    simpa using this
  have hG := hasDerivAt_G_time a b s hs ξ
  have hall := (hχd.mul hed).mul hG
  refine ⟨_, hall, fun h => absurd hs (not_lt.2 h), fun _ => ?_⟩
  set χv := smoothTransition (s / ε - 1)
  set χd := deriv smoothTransition (s / ε - 1)
  set E := exp (-(lam * s))
  have hχ0 : 0 ≤ χv := Real.smoothTransition.nonneg _
  have hχ1 : χv ≤ 1 := Real.smoothTransition.le_one _
  have hE0 : 0 < E := exp_pos _
  have hE1 : E ≤ 1 := exp_le_one_iff.2 (by nlinarith)
  have hGb : |G a b s ξ| ≤ s * env ((d : ℝ) / 2 + 2) s q := by
    have e := env_succ ((d : ℝ) / 2 + 1) s q hs
    rw [show (d : ℝ) / 2 + 1 + 1 = d / 2 + 2 by ring] at e
    rw [e]; exact abs_G_le a b s hs ξ
  have hGt := abs_Gt_le a b s hs ξ
  have henv : 0 ≤ env ((d : ℝ) / 2 + 2) s q := env_nonneg _ _ _ hs (by positivity)
  have hT1 : |χd * (1 / ε)| * s ≤ 2 * Cχ := by
    rcases le_or_gt (s / ε - 1) 1 with h | h
    · have hs2 : s ≤ 2 * ε := by rw [sub_le_iff_le_add, div_le_iff₀ hε] at h; linarith
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / ε)]
      have := (hχ (s / ε - 1)).1
      calc |χd| * (1 / ε) * s = |χd| * (s / ε) := by ring
        _ ≤ Cχ * 2 := by
          gcongr
          · exact (div_le_iff₀ hε).2 (by linarith)
        _ = 2 * Cχ := by ring
    · rw [show χd = 0 from (hχ _).2 h]; simp; positivity
  have hT2 : lam * E * s ≤ 1 := by
    have := pow_mul_exp_neg_le 1 (show 0 ≤ lam * s by positivity)
    simp at this; simp only [E]; nlinarith
  show |(χd * (1 / ε) * E + χv * (E * -lam)) * G a b s ξ + (χv * E) * Gt a b s ξ| ≤ _
  have hX : |χd * (1 / ε) * E + χv * (E * -lam)| ≤ |χd * (1 / ε)| + lam * E := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos hE0]; nlinarith [abs_nonneg (χd * (1 / ε))]
    · rw [abs_mul, abs_mul, abs_neg, abs_of_pos hE0, abs_of_nonneg hχ0, abs_of_nonneg hlam]
      nlinarith [mul_nonneg hlam hE0.le]
  have hY : |χv * E| ≤ 1 := by rw [abs_mul, abs_of_pos hE0, abs_of_nonneg hχ0]; nlinarith
  have hZ1 : |χd * (1 / ε) + 0| = |χd * (1 / ε)| := by simp
  calc |(χd * (1 / ε) * E + χv * (E * -lam)) * G a b s ξ + (χv * E) * Gt a b s ξ|
      ≤ |χd * (1 / ε) * E + χv * (E * -lam)| * |G a b s ξ| + |χv * E| * |Gt a b s ξ| := by
        refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    _ ≤ (|χd * (1 / ε)| + lam * E) * (s * env ((d : ℝ) / 2 + 2) s q) +
          1 * (((d : ℝ) / 2 + 3) * env ((d : ℝ) / 2 + 2) s q) := by
        gcongr
    _ = (|χd * (1 / ε)| * s + lam * E * s) * env ((d : ℝ) / 2 + 2) s q +
          ((d : ℝ) / 2 + 3) * env ((d : ℝ) / 2 + 2) s q := by ring
    _ ≤ (2 * Cχ + 1) * env ((d : ℝ) / 2 + 2) s q + ((d : ℝ) / 2 + 3) * env ((d : ℝ) / 2 + 2) s q := by
        gcongr
    _ = _ := by ring
lemma psi_space_diff {ε lam : ℝ} (hlam : 0 ≤ lam) {s : ℝ} (hs : 0 < s) (ξ η : EuclideanSpace ℝ (Fin d))
    (B : ℝ) (hB : ∀ θ ∈ Set.Icc (0:ℝ) 1, env ((d : ℝ) / 2 + 3 / 2) s (‖ξ - θ • η‖ ^ 2) ≤ B) :
    |psi a b ε lam (ξ - η) s - psi a b ε lam ξ s| ≤ 3 * ‖η‖ * B := by
  set c := smoothTransition (s / ε - 1) * exp (-(lam * s))
  have hc0 : 0 ≤ c := mul_nonneg (Real.smoothTransition.nonneg _) (exp_pos _).le
  have hc1 : c ≤ 1 := by
    have h1 := Real.smoothTransition.le_one (s / ε - 1)
    have h2 : exp (-(lam * s)) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
    exact mul_le_one₀ h1 (exp_pos _).le h2
  have hf : ∀ θ ∈ Set.Icc (0:ℝ) 1, HasDerivWithinAt (fun θ => c * G a b s (ξ - θ • η))
      (c * Gsp a b s ξ η θ) (Set.Icc 0 1) θ :=
    fun θ _ => ((hasDerivAt_G_seg a b s ξ η θ).const_mul c).hasDerivWithinAt
  have hbd : ∀ θ ∈ Set.Icc (0:ℝ) 1, ‖c * Gsp a b s ξ η θ‖ ≤ 3 * ‖η‖ * B := by
    intro θ hθ
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc0]
    have h1 := abs_Gsp_le a b s hs ξ η θ
    have h2 := hB θ hθ
    have h3 : 0 ≤ env ((d : ℝ) / 2 + 3 / 2) s (‖ξ - θ • η‖ ^ 2) := env_nonneg _ _ _ hs (by positivity)
    calc c * |Gsp a b s ξ η θ| ≤ 1 * (3 * ‖η‖ * env ((d : ℝ) / 2 + 3 / 2) s (‖ξ - θ • η‖ ^ 2)) := by
          gcongr
      _ ≤ 3 * ‖η‖ * B := by rw [one_mul]; gcongr
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf hbd (convex_Icc 0 1)
    (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
  simp only [one_smul, zero_smul, sub_zero, Real.norm_eq_abs] at this
  unfold psi
  simpa [c, mul_assoc] using this
lemma psi_time_diff : ∃ A : ℝ, 0 ≤ A ∧ ∀ ε : ℝ, 0 < ε → ∀ lam : ℝ, 0 ≤ lam →
    ∀ ξ : EuclideanSpace ℝ (Fin d), ∀ s₁ s₂ B : ℝ, 0 ≤ B →
      (∀ u ∈ Set.uIcc s₁ s₂, 0 < u → env ((d : ℝ) / 2 + 2) u (‖ξ‖ ^ 2) ≤ B) →
      |psi a b ε lam ξ s₂ - psi a b ε lam ξ s₁| ≤ A * B * |s₂ - s₁| := by
  obtain ⟨A, hA, hD⟩ := deriv_psi a b (d := d)
  refine ⟨A, hA, fun ε hε lam hlam ξ s₁ s₂ B hB hu => ?_⟩
  choose D hD1 hD2 hD3 using hD ε hε lam hlam ξ
  have hf : ∀ u ∈ Set.uIcc s₁ s₂, HasDerivWithinAt (psi a b ε lam ξ) (D u) (Set.uIcc s₁ s₂) u :=
    fun u _ => (hD1 u).hasDerivWithinAt
  have hbd : ∀ u ∈ Set.uIcc s₁ s₂, ‖D u‖ ≤ A * B := by
    intro u hu'
    rw [Real.norm_eq_abs]
    rcases le_or_gt u 0 with h | h
    · rw [hD2 u h]; simp; positivity
    · exact (hD3 u h).trans (by gcongr; exact hu u hu' h)
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf hbd (convex_uIcc s₁ s₂)
    Set.left_mem_uIcc Set.right_mem_uIcc
  simpa [Real.norm_eq_abs] using this
end ParabolicCZ
end
section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace ParabolicCZ
variable {n : ℕ} (w : Fin n → ℕ) (L : ℝ)
noncomputable def wd (k : ℕ) (i : Fin n) : ℝ := L ^ w i / 2 ^ (w i * k)
lemma wd_pos (hL : 0 < L) (k : ℕ) (i : Fin n) : 0 < wd w L k i := by unfold wd; positivity
lemma wd_succ (k : ℕ) (i : Fin n) : wd w L k i = wd w L (k + 1) i * ((2 ^ w i : ℕ) : ℝ) := by
  unfold wd; push_cast; rw [mul_add, pow_add, mul_one]; field_simp
noncomputable def idx (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) : Fin n → ℤ :=
  fun i => ⌊x i / wd w L k i⌋
def cell (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | idx w L k y = idx w L k x}
def cellZ (k : ℕ) (z : Fin n → ℤ) : Set (EuclideanSpace ℝ (Fin n)) := {y | idx w L k y = z}
lemma cell_eq (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) : cell w L k x = cellZ w L k (idx w L k x) := rfl
lemma mem_cell_self (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) : x ∈ cell w L k x := rfl
lemma cell_eq_of_mem {k : ℕ} {x y : EuclideanSpace ℝ (Fin n)} (h : y ∈ cell w L k x) :
    cell w L k y = cell w L k x := by
  ext u; simp only [cell, mem_setOf_eq] at h ⊢; rw [h]
lemma idx_succ (hL : 0 < L) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    idx w L k x i = idx w L (k + 1) x i / ((2 ^ w i : ℕ) : ℤ) := by
  unfold idx
  rw [wd_succ w L k i, ← div_div, ← Int.floor_div_natCast]
lemma idx_eq_of_le (hL : 0 < L) {m k : ℕ} (hmk : m ≤ k) {x y : EuclideanSpace ℝ (Fin n)}
    (h : idx w L k y = idx w L k x) : idx w L m y = idx w L m x := by
  induction k, hmk using Nat.le_induction with
  | base => exact h
  | succ k hk ih =>
    apply ih
    funext i
    rw [idx_succ w L hL k y i, idx_succ w L hL k x i, h]
lemma cell_subset_of_le (hL : 0 < L) {m k : ℕ} (hmk : m ≤ k) (x : EuclideanSpace ℝ (Fin n)) :
    cell w L k x ⊆ cell w L m x := fun _ hy => idx_eq_of_le w L hL hmk hy
lemma cellZ_eq_preimage (hL : 0 < L) (k : ℕ) (z : Fin n → ℤ) :
    cellZ w L k z = (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ)) ⁻¹'
      pi univ (fun i => Ico ((z i : ℝ) * wd w L k i) (((z i : ℝ) + 1) * wd w L k i)) := by
  ext y
  simp only [cellZ, idx, mem_setOf_eq, mem_preimage, Set.mem_pi, mem_univ, true_implies, mem_Ico,
    funext_iff, Int.floor_eq_iff]
  refine forall_congr' fun i => ?_
  have hw := wd_pos w L hL k i
  rw [le_div_iff₀ hw, div_lt_iff₀ hw]
lemma measurableSet_cellZ (hL : 0 < L) (k : ℕ) (z : Fin n → ℤ) : MeasurableSet (cellZ w L k z) := by
  rw [cellZ_eq_preimage w L hL]
  exact (MeasurableSet.univ_pi fun i => measurableSet_Ico).preimage (PiLp.continuous_ofLp 2 _).measurable
lemma measurableSet_cell (hL : 0 < L) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    MeasurableSet (cell w L k x) := measurableSet_cellZ w L hL k _
lemma volume_cellZ (hL : 0 < L) (k : ℕ) (z : Fin n → ℤ) :
    volume (cellZ w L k z) = ∏ i, ENNReal.ofReal (wd w L k i) := by
  rw [cellZ_eq_preimage w L hL, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    (MeasurableSet.univ_pi fun i => measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
  congr 1; funext i; congr 1; ring
lemma volume_cell (hL : 0 < L) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    volume (cell w L k x) = ∏ i, ENNReal.ofReal (wd w L k i) := volume_cellZ w L hL k _
lemma volume_cell_ne_zero (hL : 0 < L) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    volume (cell w L k x) ≠ 0 := by
  rw [volume_cell w L hL, Finset.prod_ne_zero_iff]
  intro i _; exact (ENNReal.ofReal_pos.2 (wd_pos w L hL k i)).ne'
lemma volume_cell_ne_top (hL : 0 < L) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    volume (cell w L k x) ≠ ⊤ := by
  rw [volume_cell w L hL]; exact ENNReal.prod_ne_top fun i _ => ENNReal.ofReal_ne_top
lemma abs_sub_lt_of_mem_cell (hL : 0 < L) {k : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (h : y ∈ cell w L k x) (i : Fin n) : |y i - x i| < wd w L k i := by
  have hy : y ∈ cellZ w L k (idx w L k x) := h
  have hx : x ∈ cellZ w L k (idx w L k x) := rfl
  rw [cellZ_eq_preimage w L hL] at hy hx
  have a := hy i (mem_univ _); have b := hx i (mem_univ _)
  simp only [mem_Ico] at a b
  rw [abs_lt]; constructor <;> nlinarith [a.1, a.2, b.1, b.2]
lemma measurableSet_of_cells (hL : 0 < L) (k : ℕ) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : ∀ x ∈ S, cell w L k x ⊆ S) : MeasurableSet S := by
  have : S = ⋃ z : {z : Fin n → ℤ // (cellZ w L k z ∩ S).Nonempty}, cellZ w L k z.1 := by
    ext y; constructor
    · intro hy; exact mem_iUnion.2 ⟨⟨idx w L k y, ⟨y, rfl, hy⟩⟩, rfl⟩
    · intro hy
      obtain ⟨⟨z, u, hu, huS⟩, hyz⟩ := mem_iUnion.1 hy
      have : y ∈ cell w L k u := by
        show idx w L k y = idx w L k u; rw [hyz]; exact hu.symm
      exact hS u huS this
  rw [this]
  exact MeasurableSet.iUnion fun z => measurableSet_cellZ w L hL k z.1
noncomputable def avgL (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  (∫⁻ y in cell w L k x, g y) / volume (cell w L k x)
lemma avgL_eq_of_mem {g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {k : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (h : y ∈ cell w L k x) : avgL w L g k y = avgL w L g k x := by
  unfold avgL; rw [cell_eq_of_mem w L h]
noncomputable def maxL (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ⨆ k, avgL w L g k x
lemma setLIntegral_avgL (hL : 0 < L) (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (k : ℕ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : ∀ x ∈ S, cell w L k x ⊆ S) :
    ∫⁻ y in S, avgL w L g k y = ∫⁻ y in S, g y := by
  have hU : S = ⋃ z : Fin n → ℤ, S ∩ cellZ w L k z := by
    ext y; simp only [mem_iUnion, mem_inter_iff]
    exact ⟨fun h => ⟨idx w L k y, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
  have hSm := measurableSet_of_cells w L hL k hS
  have hdisj : Pairwise (Function.onFun Disjoint fun z : Fin n → ℤ => S ∩ cellZ w L k z) := by
    intro a b hab
    refine Set.disjoint_left.2 fun y h1 h2 => hab ?_
    exact h1.2.symm.trans h2.2
  have hm : ∀ z, MeasurableSet (S ∩ cellZ w L k z) := fun z => hSm.inter (measurableSet_cellZ w L hL k z)
  rw [hU, lintegral_iUnion hm hdisj, lintegral_iUnion hm hdisj]
  congr 1; funext z
  by_cases hne : (S ∩ cellZ w L k z).Nonempty
  · obtain ⟨u, huS, huz⟩ := hne
    have hcz : cellZ w L k z = cell w L k u := by rw [cell_eq, huz]
    have hsub : S ∩ cellZ w L k z = cell w L k u := by
      rw [hcz]; exact inter_eq_right.2 (hS u huS)
    rw [hsub]
    rw [setLIntegral_congr_fun (measurableSet_cell w L hL k u)
      (fun y hy => avgL_eq_of_mem w L hy), setLIntegral_const, avgL,
      ENNReal.div_mul_cancel (volume_cell_ne_zero w L hL k u) (volume_cell_ne_top w L hL k u)]
  · rw [not_nonempty_iff_eq_empty.1 hne]; simp
theorem maxL_weak (hL : 0 < L) (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (α : ℝ≥0∞) :
    α * volume {x | α < maxL w L g x} ≤ ∫⁻ x, g x := by
  classical
  set S : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
    fun k => {x | α < avgL w L g k x ∧ ∀ m < k, avgL w L g m x ≤ α} with hSdef
  have hScell : ∀ k, ∀ x ∈ S k, cell w L k x ⊆ S k := by
    intro k x hx y hy
    have he : ∀ m ≤ k, avgL w L g m y = avgL w L g m x := fun m hm =>
      avgL_eq_of_mem w L (cell_subset_of_le w L hL hm x hy)
    refine ⟨by rw [he k le_rfl]; exact hx.1, fun m hm => by rw [he m hm.le]; exact hx.2 m hm⟩
  have hSm : ∀ k, MeasurableSet (S k) := fun k => measurableSet_of_cells w L hL k (hScell k)
  have hdisj : Pairwise (Function.onFun Disjoint S) := by
    intro a b hab
    refine Set.disjoint_left.2 fun y h1 h2 => ?_
    rcases lt_or_gt_of_ne hab with h | h
    · exact absurd (h2.2 a h) (not_le.2 h1.1)
    · exact absurd (h1.2 b h) (not_le.2 h2.1)
  have hU : {x | α < maxL w L g x} = ⋃ k, S k := by
    ext x; simp only [mem_setOf_eq, mem_iUnion, maxL, lt_iSup_iff]
    constructor
    · intro hex
      refine ⟨Nat.find hex, Nat.find_spec hex, fun m hm => not_lt.1 (Nat.find_min hex hm)⟩
    · rintro ⟨k, hk, _⟩; exact ⟨k, hk⟩
  rw [hU, measure_iUnion hdisj hSm, ENNReal.tsum_mul_left.symm]
  calc ∑' k, α * volume (S k) ≤ ∑' k, ∫⁻ y in S k, g y := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        rw [← setLIntegral_avgL w L hL g k (hScell k), ← setLIntegral_const]
        rw [← lintegral_indicator (hSm k), ← lintegral_indicator (hSm k)]
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ S k
        · rw [indicator_of_mem hy, indicator_of_mem hy]; exact hy.1.le
        · rw [indicator_of_notMem hy, indicator_of_notMem hy]
    _ = ∫⁻ y in ⋃ k, S k, g y := (lintegral_iUnion hSm hdisj g).symm
    _ ≤ ∫⁻ y, g y := setLIntegral_le_lintegral _ _
end ParabolicCZ
end
section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace ParabolicCZ
variable {n : ℕ} (w : Fin n → ℕ) (L : ℝ)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
lemma enorm_setAverage_le {α : Type*} [MeasurableSpace α] {μ : Measure α} (u : α → E) (s : Set α) :
    ‖⨍ y in s, u y ∂μ‖ₑ ≤ (∫⁻ y in s, ‖u y‖ₑ ∂μ) / μ s := by
  rw [setAverage_eq']
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [lintegral_smul_measure, div_eq_mul_inv, mul_comm, smul_eq_mul]
lemma setAverage_sub' {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → E} {s : Set α}
    (hf : IntegrableOn f s μ) (hg : IntegrableOn g s μ) :
    ⨍ y in s, f y ∂μ - ⨍ y in s, g y ∂μ = ⨍ y in s, (f y - g y) ∂μ := by
  rw [setAverage_eq, setAverage_eq, setAverage_eq, integral_sub hf hg, smul_sub]
lemma wd_tendsto (hL : 0 < L) (hw : ∀ i, 0 < w i) (i : Fin n) :
    Tendsto (fun k => wd w L k i) atTop (𝓝 0) := by
  unfold wd
  have h2 : (1 : ℝ) < 2 ^ w i := one_lt_pow₀ (by norm_num) (hw i).ne'
  have : Tendsto (fun k : ℕ => ((2 : ℝ) ^ w i) ^ k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt h2
  refine ((tendsto_const_nhds (x := L ^ w i)).div_atTop this).congr fun k => ?_
  rw [← pow_mul]
lemma dist_le_sum_wd (hL : 0 < L) {k : ℕ} {x y : EuclideanSpace ℝ (Fin n)} (h : y ∈ cell w L k x) :
    dist y x ≤ ∑ i, wd w L k i := by
  rw [EuclideanSpace.dist_eq]
  have hs : ∀ i, dist (y i) (x i) ≤ wd w L k i := fun i => by
    rw [Real.dist_eq]; exact (abs_sub_lt_of_mem_cell w L hL h i).le
  have h0 : 0 ≤ ∑ i, wd w L k i := Finset.sum_nonneg fun i _ => (wd_pos w L hL k i).le
  rw [Real.sqrt_le_left h0]
  calc ∑ i, dist (y i) (x i) ^ 2 ≤ ∑ i, dist (y i) (x i) * ∑ j, wd w L k j := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_left ((hs i).trans
          (Finset.single_le_sum (fun j _ => (wd_pos w L hL k j).le) (Finset.mem_univ i)))
          dist_nonneg
    _ = (∑ i, dist (y i) (x i)) * ∑ j, wd w L k j := by rw [Finset.sum_mul]
    _ ≤ (∑ j, wd w L k j) * ∑ j, wd w L k j :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ => hs i) h0
    _ = _ := by ring
lemma tendsto_avg_of_uniformContinuous (hL : 0 < L) (hw : ∀ i, 0 < w i)
    {g : EuclideanSpace ℝ (Fin n) → E} (hg : UniformContinuous g)
    (hgi : LocallyIntegrable g volume) (x : EuclideanSpace ℝ (Fin n)) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∀ᶠ k in atTop, ‖(⨍ y in cell w L k x, g y) - g x‖ₑ ≤ ε := by
  obtain ⟨ε', hε'0, hε'⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ENNReal.ofReal ε' ≤ ε := by
    rcases eq_or_ne ε ⊤ with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε h, by rw [ENNReal.ofReal_toReal h]⟩
  obtain ⟨δ, hδ, hgδ⟩ := Metric.uniformContinuous_iff.1 hg ε' hε'0
  have hsum : Tendsto (fun k => ∑ i, wd w L k i) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum Finset.univ fun i _ => wd_tendsto w L hL hw i
  filter_upwards [hsum (Iio_mem_nhds hδ)] with k hk
  have hC0 := volume_cell_ne_zero w L hL k x
  have hCt := volume_cell_ne_top w L hL k x
  have hint : IntegrableOn g (cell w L k x) volume :=
    (hgi.integrableOn_isCompact (isCompact_closedBall x (∑ i, wd w L k i))).mono_set
      fun y hy => Metric.mem_closedBall.2 (dist_le_sum_wd w L hL hy)
  rw [← setAverage_const hC0 hCt (g x), setAverage_sub' (g := fun _ => g x) hint (integrableOn_const hCt)]
  refine (enorm_setAverage_le _ _).trans ?_
  rw [ENNReal.div_le_iff hC0 hCt]
  calc ∫⁻ y in cell w L k x, ‖g y - g x‖ₑ ≤ ∫⁻ _y in cell w L k x, ENNReal.ofReal ε' := by
        refine setLIntegral_mono_ae' (measurableSet_cell w L hL k x) (ae_of_all _ fun y hy => ?_)
        rw [← ofReal_norm_eq_enorm, ← dist_eq_norm]
        exact ENNReal.ofReal_le_ofReal
          (hgδ ((dist_le_sum_wd w L hL hy).trans_lt hk)).le
    _ ≤ ε * volume (cell w L k x) := by
        rw [setLIntegral_const]; gcongr
lemma enorm_avg_sub_le_avgL (hL : 0 < L) {f g : EuclideanSpace ℝ (Fin n) → E}
    (hf : Integrable f volume) (hg : Integrable g volume) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖(⨍ y in cell w L k x, f y) - ⨍ y in cell w L k x, g y‖ₑ ≤
      avgL w L (fun y => ‖f y - g y‖ₑ) k x := by
  rw [setAverage_sub' hf.integrableOn hg.integrableOn]
  exact enorm_setAverage_le _ _
theorem ae_tendsto_avg (hL : 0 < L) (hw : ∀ i, 0 < w i) {f : EuclideanSpace ℝ (Fin n) → E}
    (hf : Integrable f volume) :
    ∀ᵐ x, Tendsto (fun k => ⨍ y in cell w L k x, f y) atTop (𝓝 (f x)) := by
  have key : ∀ ε : ℝ≥0∞, ε ≠ 0 → ε ≠ ⊤ → volume {x | ¬ ∀ᶠ k in atTop,
      ‖(⨍ y in cell w L k x, f y) - f x‖ₑ ≤ 3 * ε} = 0 := by
    intro ε hε hεt
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_) bot_le
    have hη' : ((η : ℝ≥0∞) * ε / 2) ≠ 0 := by
      apply ENNReal.div_ne_zero.2 ⟨mul_ne_zero (by exact_mod_cast hη.ne') hε, ENNReal.ofNat_ne_top⟩
    obtain ⟨g, hgc, hgl, hgcont, hgi⟩ := hf.exists_hasCompactSupport_lintegral_sub_le hη'
    set h : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun y => ‖f y - g y‖ₑ with hh
    have hsub : {x | ¬ ∀ᶠ k in atTop, ‖(⨍ y in cell w L k x, f y) - f x‖ₑ ≤ 3 * ε} ⊆
        {x | ε < maxL w L h x} ∪ {x | ε ≤ h x} := by
      intro x hx
      by_contra hc
      simp only [mem_union, mem_setOf_eq, not_or, not_lt, not_le] at hc
      apply hx
      filter_upwards [tendsto_avg_of_uniformContinuous w L hL hw
        (hgc.uniformContinuous_of_continuous hgcont) hgi.locallyIntegrable x hε] with k hk
      have e1 := enorm_avg_sub_le_avgL w L hL hf hgi k x
      have e2 : avgL w L h k x ≤ ε := (le_iSup (fun k => avgL w L h k x) k).trans hc.1
      calc ‖(⨍ y in cell w L k x, f y) - f x‖ₑ
          ≤ ‖(⨍ y in cell w L k x, f y) - ⨍ y in cell w L k x, g y‖ₑ +
            ‖(⨍ y in cell w L k x, g y) - g x‖ₑ + ‖g x - f x‖ₑ := by
            have t1 : ∀ a b c : E, ‖a - c‖ₑ ≤ ‖a - b‖ₑ + ‖b - c‖ₑ := fun a b c => by
              rw [show a - c = (a - b) + (b - c) by abel]; exact enorm_add_le _ _
            exact (t1 _ (g x) _).trans (add_le_add (t1 _ _ _) le_rfl)
        _ ≤ ε + ε + ε := by
            refine add_le_add (add_le_add (e1.trans e2) hk) ?_
            rw [enorm_sub_rev]; exact hc.2.le
        _ = 3 * ε := by ring
    have hA : volume {x | ε < maxL w L h x} ≤ (∫⁻ y, h y) / ε := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl hε) (Or.inl hεt), mul_comm]
      exact maxL_weak w L hL h ε
    have hB : volume {x | ε ≤ h x} ≤ (∫⁻ y, h y) / ε := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl hε) (Or.inl hεt), mul_comm]
      exact mul_meas_ge_le_lintegral₀ ((hf.sub hgi).aestronglyMeasurable.enorm) ε
    calc volume {x | ¬ ∀ᶠ k in atTop, ‖(⨍ y in cell w L k x, f y) - f x‖ₑ ≤ 3 * ε}
        ≤ volume {x | ε < maxL w L h x} + volume {x | ε ≤ h x} :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ (∫⁻ y, h y) / ε + (∫⁻ y, h y) / ε := add_le_add hA hB
      _ ≤ ((η : ℝ≥0∞) * ε / 2) / ε + ((η : ℝ≥0∞) * ε / 2) / ε := by gcongr
      _ = 0 + η := by
          rw [zero_add, ← ENNReal.add_div, ENNReal.add_halves, ENNReal.mul_div_cancel_right hε hεt]
  have hall : ∀ᵐ x, ∀ m : ℕ, ∀ᶠ k in atTop,
      ‖(⨍ y in cell w L k x, f y) - f x‖ₑ ≤ 3 * ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by
    rw [ae_all_iff]
    intro m
    have := key (ENNReal.ofReal (1 / ((m : ℝ) + 1))) (by simp; positivity) ENNReal.ofReal_ne_top
    rw [ae_iff]; simpa using this
  filter_upwards [hall] with x hx
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨m, hm⟩ := exists_nat_gt (3 / δ)
  filter_upwards [hx m] with k hk
  rw [dist_eq_norm]
  have h3 : (3 : ℝ≥0∞) * ENNReal.ofReal (1 / ((m : ℝ) + 1)) = ENNReal.ofReal (3 / ((m : ℝ) + 1)) := by
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num)]; ring_nf
  rw [h3, ← ofReal_norm_eq_enorm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hk
  refine hk.trans_lt ?_
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ hδ] at hm
  nlinarith
end ParabolicCZ
end
section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace ParabolicCZ
variable {n : ℕ} (w : Fin n → ℕ)
def obox (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, |x i - c i| < r ^ w i}
def cbox (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, |x i - c i| ≤ r ^ w i}
lemma obox_eq_preimage (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    obox w c r = (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ)) ⁻¹'
      pi univ (fun i => Ioo (c i - r ^ w i) (c i + r ^ w i)) := by
  ext x
  simp only [obox, mem_setOf_eq, mem_preimage, Set.mem_pi, mem_univ, true_implies, mem_Ioo, abs_lt]
  refine forall_congr' fun i => ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> (try simp only [PiLp.ofLp_apply] at *) <;> linarith
lemma measurableSet_obox (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) : MeasurableSet (obox w c r) := by
  rw [obox_eq_preimage]
  exact (MeasurableSet.univ_pi fun i => measurableSet_Ioo).preimage (PiLp.continuous_ofLp 2 _).measurable
lemma volume_obox (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    volume (obox w c r) = ∏ i, ENNReal.ofReal (2 * r ^ w i) := by
  rw [obox_eq_preimage, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    (MeasurableSet.univ_pi fun i => measurableSet_Ioo).nullMeasurableSet, Real.volume_pi_Ioo]
  congr 1; funext i; congr 1; ring
lemma measurableSet_cbox (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) : MeasurableSet (cbox w c r) := by
  have : cbox w c r = ⋂ i, {x : EuclideanSpace ℝ (Fin n) | |x i - c i| ≤ r ^ w i} := by
    ext x; simp [cbox]
  rw [this]
  exact MeasurableSet.iInter fun i => measurableSet_le
    (((PiLp.continuous_apply 2 _ i).sub continuous_const).abs).measurable measurable_const
lemma wd_eq_pow (L : ℝ) (k : ℕ) (i : Fin n) : wd w L k i = (L / 2 ^ k) ^ w i := by
  unfold wd; rw [div_pow, ← pow_mul, mul_comm k]
lemma mem_cbox_of_mem_cellZ (L : ℝ) (hL : 0 < L) {k : ℕ} {z : Fin n → ℤ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ cellZ w L k z) :
    x ∈ cbox w (WithLp.toLp 2 fun i => (z i : ℝ) * wd w L k i) (L / 2 ^ k) := by
  rw [cellZ_eq_preimage w L hL] at hx
  intro i
  have a := hx i (mem_univ _)
  simp only [mem_Ico] at a
  simp only [PiLp.toLp_apply]
  rw [← wd_eq_pow, abs_le]
  constructor <;> nlinarith [a.1, a.2, wd_pos w L hL k i]
lemma volume_obox_two_mul (L : ℝ) (hL : 0 < L) (k : ℕ) (c : EuclideanSpace ℝ (Fin n)) (z : Fin n → ℤ) :
    volume (obox w c (2 * (L / 2 ^ k))) = (2 ^ n * 2 ^ (∑ i, w i) : ℝ≥0∞) * volume (cellZ w L k z) := by
  rw [volume_obox, volume_cellZ w L hL]
  have : ∀ i, ENNReal.ofReal (2 * (2 * (L / 2 ^ k)) ^ w i) =
      (2 * 2 ^ w i) * ENNReal.ofReal (wd w L k i) := by
    intro i
    rw [wd_eq_pow, mul_pow, ← mul_assoc, ENNReal.ofReal_mul (by positivity)]
    congr 1; norm_cast
  simp_rw [this, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
end ParabolicCZ
end
section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace ParabolicCZ
variable {n : ℕ} (w : Fin n → ℕ)
lemma volume_obox_zero {t : ℝ} (ht : 0 ≤ t) :
    volume (obox w (0 : EuclideanSpace ℝ (Fin n)) t) = ENNReal.ofReal (2 ^ n * t ^ (∑ i, w i)) := by
  rw [volume_obox, ← ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity),
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
lemma exists_mem_obox (hw : ∀ i, 0 < w i) (z : EuclideanSpace ℝ (Fin n)) :
    ∃ t : ℝ, 1 ≤ t ∧ z ∈ obox w 0 t := by
  refine ⟨1 + ∑ i, |z i|, by have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => abs_nonneg (z i)); linarith, fun i => ?_⟩
  simp only [PiLp.zero_apply, sub_zero]
  have h1 : |z i| ≤ ∑ j, |z j| := Finset.single_le_sum (fun j _ => abs_nonneg (z j)) (Finset.mem_univ i)
  have h2 : 1 + ∑ j, |z j| ≤ (1 + ∑ j, |z j|) ^ w i :=
    le_self_pow₀ (by have := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => abs_nonneg (z j)); linarith)
      (hw i).ne'
  linarith
theorem hormander_of_shell (hw : ∀ i, 0 < w i) (K : EuclideanSpace ℝ (Fin n) → ℂ) (A : ℝ) (hA : 0 ≤ A)
    (hpt : ∀ r : ℝ, 0 < r → ∀ y ∈ cbox w 0 r, ∀ s : ℝ, 2 * r ≤ s → ∀ z ∈ obox w 0 (2 * s),
      z ∉ obox w 0 s → ‖K (z - y) - K z‖ ≤ A * r / s ^ (∑ i, w i + 1)) :
    ∀ y r, 0 < r → y ∈ cbox w 0 r →
      ∫⁻ z in (obox w 0 (2 * r))ᶜ, ‖K (z - y) - K z‖ₑ ≤ ENNReal.ofReal (A * 2 ^ n * 2 ^ (∑ i, w i)) := by
  intro y r hr hy
  set Q := ∑ i, w i with hQ
  set sh : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
    fun j => obox w 0 (2 * (2 ^ (j + 1) * r)) \ obox w 0 (2 ^ (j + 1) * r) with hsh
  have hcover : (obox w 0 (2 * r))ᶜ ⊆ ⋃ j, sh j := by
    intro z hz
    obtain ⟨t, ht1, hzt⟩ := exists_mem_obox w hw z
    have hex : ∃ j : ℕ, z ∈ obox w 0 (2 * (2 ^ (j + 1) * r)) := by
      obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (t / r) (by norm_num : (1 : ℝ) < 2)
      refine ⟨j, fun i => ?_⟩
      have := hzt i
      have hle : t ≤ 2 * (2 ^ (j + 1) * r) := by
        rw [div_lt_iff₀ hr] at hj
        have : (2 : ℝ) ^ j ≤ 2 ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)
        nlinarith
      exact this.trans_le (pow_le_pow_left₀ (by linarith) hle _)
    classical
    obtain ⟨j0, hj0, hmin⟩ : ∃ j0, z ∈ obox w 0 (2 * (2 ^ (j0 + 1) * r)) ∧
        ∀ m < j0, z ∉ obox w 0 (2 * (2 ^ (m + 1) * r)) :=
      ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
    refine mem_iUnion.2 ⟨j0, hj0, fun hzin => ?_⟩
    rcases Nat.eq_zero_or_pos j0 with h0 | hpos
    · apply hz
      rw [h0] at hzin
      simpa [pow_one, mul_comm] using hzin
    · apply hmin (j0 - 1) (by omega)
      have e : (2:ℝ) * (2 ^ (j0 - 1 + 1) * r) = 2 ^ (j0 + 1) * r := by
        rw [Nat.sub_add_cancel hpos, pow_succ]; ring
      rw [e]; exact hzin
  have hshell : ∀ j, ∫⁻ z in sh j, ‖K (z - y) - K z‖ₑ ≤
      ENNReal.ofReal (A * 2 ^ n * 2 ^ Q * (1 / 2) ^ (j + 1)) := by
    intro j
    set s := 2 ^ (j + 1) * r with hs
    have hs0 : 0 < s := by positivity
    have h2r : 2 * r ≤ s := by
      rw [hs]; have : (2 : ℝ) ≤ 2 ^ (j + 1) := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    calc ∫⁻ z in sh j, ‖K (z - y) - K z‖ₑ ≤ ∫⁻ _z in sh j, ENNReal.ofReal (A * r / s ^ (Q + 1)) := by
          refine setLIntegral_mono_ae' ((measurableSet_obox w _ _).diff (measurableSet_obox w _ _))
            (ae_of_all _ fun z hz => ?_)
          rw [← ofReal_norm_eq_enorm]
          exact ENNReal.ofReal_le_ofReal (hpt r hr y hy s h2r z hz.1 hz.2)
      _ ≤ ENNReal.ofReal (A * r / s ^ (Q + 1)) * volume (obox w (0 : EuclideanSpace ℝ (Fin n)) (2 * s)) := by
          rw [setLIntegral_const]; gcongr; exact diff_subset
      _ = ENNReal.ofReal (A * r / s ^ (Q + 1) * (2 ^ n * (2 * s) ^ Q)) := by
          rw [volume_obox_zero w (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (A * 2 ^ n * 2 ^ Q * (1 / 2) ^ (j + 1)) := by
          congr 1
          rw [hs]
          field_simp
          have h5 : (2 : ℝ) ^ (j + 1) * (1 / 2) ^ (j + 1) = 1 := by rw [← mul_pow]; norm_num
          rw [mul_pow (r * 2 ^ (j + 1)) 2 Q, pow_succ]
          linear_combination (-(A * r * (r * 2 ^ (j + 1)) ^ Q * 2 ^ Q)) * h5
  calc ∫⁻ z in (obox w 0 (2 * r))ᶜ, ‖K (z - y) - K z‖ₑ ≤ ∫⁻ z in ⋃ j, sh j, ‖K (z - y) - K z‖ₑ :=
        lintegral_mono_set hcover
    _ ≤ ∑' j, ∫⁻ z in sh j, ‖K (z - y) - K z‖ₑ := lintegral_iUnion_le _ _
    _ ≤ ∑' j, ENNReal.ofReal (A * 2 ^ n * 2 ^ Q * (1 / 2) ^ (j + 1)) := ENNReal.tsum_le_tsum hshell
    _ = ENNReal.ofReal (A * 2 ^ n * 2 ^ Q) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)]
        · congr 1
          have : ∑' x : ℕ, ((1:ℝ)/2)^(x+1) = 1 := by
            simp_rw [pow_succ]; rw [tsum_mul_right, tsum_geometric_two]; norm_num
          rw [tsum_mul_left, this, mul_one]
        · exact ((summable_geometric_two).mul_right (1/2)).mul_left (A * 2 ^ n * 2 ^ Q) |>.congr
            fun j => by rw [pow_succ]
end ParabolicCZ
end
section
set_option linter.unusedSectionVars false
open Filter Topology Real
namespace ParabolicCZ
lemma env_shell (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s q σ : ℝ, 0 < s → 0 ≤ q → 0 < σ →
    σ ^ 2 / 4 ≤ max s q → env ((N : ℝ) / 2) s q ≤ C / σ ^ N := by
  obtain ⟨C0, hC0, h⟩ := envelope_le ((N : ℝ) / 2) (by positivity)
  refine ⟨C0 * 2 ^ N, by positivity, fun s q σ hs hq hσ hm => ?_⟩
  have h1 : env ((N : ℝ) / 2) s q ≤ C0 * (max s q) ^ (-((N : ℝ) / 2)) := h s q hs hq
  have h2 : (max s q) ^ (-((N : ℝ) / 2)) ≤ ((σ / 2) ^ 2) ^ (-((N : ℝ) / 2)) :=
    rpow_le_rpow_of_nonpos (by positivity) (by rw [show (σ / 2) ^ 2 = σ ^ 2 / 4 by ring]; exact hm) (by
      have : (0:ℝ) ≤ N / 2 := by positivity
      linarith)
  have h3 : ((σ / 2) ^ 2) ^ (-((N : ℝ) / 2)) = 2 ^ N / σ ^ N := by
    rw [← rpow_natCast_mul (by positivity), show ((2:ℕ):ℝ) * (-((N:ℝ) / 2)) = -(N:ℝ) by push_cast; ring,
      rpow_neg (by positivity), rpow_natCast, div_pow]
    field_simp
  calc env ((N : ℝ) / 2) s q ≤ C0 * (max s q) ^ (-((N : ℝ) / 2)) := h1
    _ ≤ C0 * (2 ^ N / σ ^ N) := by rw [← h3]; gcongr
    _ = C0 * 2 ^ N / σ ^ N := by ring
variable (d : ℕ)
def wt : Fin (d + 1) → ℕ := Fin.cons 2 (fun _ => 1)
lemma wt_pos : ∀ i, 0 < wt d i := by
  intro i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [wt]
lemma sum_wt : ∑ i, wt d i = d + 2 := by
  rw [Fin.sum_univ_succ]; simp [wt]; ring
noncomputable def sp (z : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => z i.succ)
@[simp] lemma sp_apply (z : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin d) : sp d z i = z i.succ := rfl
lemma sp_sub (z y : EuclideanSpace ℝ (Fin (d + 1))) : sp d (z - y) = sp d z - sp d y := by
  ext i; simp
variable {d} (a b : Fin d)
noncomputable def kH (ε lam : ℝ) (z : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  psi a b ε lam (sp d z) (-(z 0))
lemma norm_sp_le {r : ℝ} (hr : 0 ≤ r) (y : EuclideanSpace ℝ (Fin (d + 1))) (hy : ∀ i : Fin d, |y i.succ| ≤ r) :
    ‖sp d y‖ ≤ (d + 1) * r := by
  have h2 : ‖sp d y‖ ^ 2 ≤ ((d + 1) * r) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i, ‖sp d y i‖ ^ 2 ≤ ∑ _i : Fin d, r ^ 2 := by
          gcongr with i
          rw [Real.norm_eq_abs, sp_apply]
          exact hy i
      _ = d * r ^ 2 := by simp
      _ ≤ ((d + 1) * r) ^ 2 := by
          have : (d : ℝ) ≤ (d + 1) ^ 2 := by nlinarith
          nlinarith [sq_nonneg r]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2
theorem kH_shell : ∃ A : ℝ, 0 ≤ A ∧ ∀ ε : ℝ, 0 < ε → ∀ lam : ℝ, 0 ≤ lam →
    ∀ r : ℝ, 0 < r → ∀ y ∈ cbox (wt d) 0 r, ∀ σ : ℝ, 2 * r ≤ σ → ∀ z ∈ obox (wt d) 0 (2 * σ),
      z ∉ obox (wt d) 0 σ →
        ‖((kH a b ε lam (z - y) : ℝ) : ℂ) - ((kH a b ε lam z : ℝ) : ℂ)‖ ≤
          A * r / σ ^ (∑ i, wt d i + 1) := by
  obtain ⟨Cs, hCs, hS⟩ := env_shell (d + 3)
  obtain ⟨Ct, hCt, hT⟩ := env_shell (d + 4)
  obtain ⟨At, hAt, hTd⟩ := psi_time_diff a b (d := d)
  refine ⟨3 * (d + 1) * Cs + At * Ct, by positivity, fun ε hε lam hlam r hr y hy σ hσr z _ hzn => ?_⟩
  have hσ : 0 < σ := by linarith
  set τ := z 0 with hτdef
  set ξ := sp d z with hξdef
  set y0 := y 0 with hy0def
  set η := sp d y with hηdef
  have hy0 : |y0| ≤ r ^ 2 := by
    have := hy 0; simpa [wt] using this
  have hyi : ∀ i : Fin d, |y i.succ| ≤ r := by
    intro i; have := hy i.succ; simpa [wt] using this
  have hy0' := abs_le.1 hy0
  have hη : ‖η‖ ≤ (d + 1) * r := norm_sp_le hr.le y hyi
  have hz : ∃ i, σ ^ (wt d i) ≤ |z i| := by
    by_contra hc; push_neg at hc
    exact hzn (fun i => by simpa using hc i)
  have hr2 : r ^ 2 ≤ σ ^ 2 / 4 := by nlinarith
  have G : (0 < -τ + y0 → ∀ θ ∈ Set.Icc (0:ℝ) 1, σ ^ 2 / 4 ≤ max (-τ + y0) (‖ξ - θ • η‖ ^ 2)) ∧
      (∀ u ∈ Set.uIcc (-τ) (-τ + y0), 0 < u → σ ^ 2 / 4 ≤ max u (‖ξ‖ ^ 2)) := by
    obtain ⟨i, hi⟩ := hz
    induction i using Fin.cases with
    | zero =>
      simp only [wt, Fin.cons_zero] at hi
      rcases le_abs'.1 hi with h | h
      · refine ⟨fun _ θ _ => le_max_of_le_left (by linarith), fun u hu _ => le_max_of_le_left ?_⟩
        rcases Set.mem_uIcc.1 hu with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
      · refine ⟨fun h0 => absurd h0 (by linarith), fun u hu h0 => absurd h0 ?_⟩
        rcases Set.mem_uIcc.1 hu with ⟨_, h1⟩ | ⟨_, h1⟩ <;> linarith
    | succ j =>
      simp only [wt, Fin.cons_succ, pow_one] at hi
      have hξj : σ ≤ |ξ j| := by simpa [hξdef] using hi
      refine ⟨fun _ θ hθ => le_max_of_le_right ?_, fun u _ _ => le_max_of_le_right ?_⟩
      · have h1 := abs_apply_le_norm (ξ - θ • η) j
        have h2 : |(ξ - θ • η) j| ≥ σ / 2 := by
          have e : (ξ - θ • η) j = ξ j - θ * η j := by simp
          rw [e]
          have h3 : |θ * η j| ≤ r := by
            rw [abs_mul, abs_of_nonneg hθ.1]
            have := hyi j
            have : |η j| ≤ r := by simpa [hηdef] using this
            nlinarith [hθ.2, abs_nonneg (η j)]
          have := abs_sub_abs_le_abs_sub (ξ j) (θ * η j)
          linarith
        nlinarith
      · have h1 := abs_apply_le_norm ξ j
        nlinarith
  have hsplit : kH a b ε lam (z - y) - kH a b ε lam z =
      (psi a b ε lam (ξ - η) (-τ + y0) - psi a b ε lam ξ (-τ + y0)) +
        (psi a b ε lam ξ (-τ + y0) - psi a b ε lam ξ (-τ)) := by
    unfold kH
    rw [sp_sub]
    have : -((z - y) 0) = -τ + y0 := by simp [hτdef, hy0def]; ring
    rw [this]; ring
  have hsp : |psi a b ε lam (ξ - η) (-τ + y0) - psi a b ε lam ξ (-τ + y0)| ≤
      3 * ‖η‖ * (Cs / σ ^ (d + 3)) := by
    rcases le_or_gt (-τ + y0) ε with h | h
    · rw [psi_eq_zero a b hε, psi_eq_zero a b hε] <;> try exact h
      simp; positivity
    · have hs' : 0 < -τ + y0 := hε.trans h
      refine psi_space_diff a b hlam hs' ξ η _ (fun θ hθ => ?_)
      have := hS (-τ + y0) _ σ hs' (by positivity) hσ (G.1 hs' θ hθ)
      rwa [show ((d + 3 : ℕ) : ℝ) / 2 = (d : ℝ) / 2 + 3 / 2 by push_cast; ring] at this
  have htm : |psi a b ε lam ξ (-τ + y0) - psi a b ε lam ξ (-τ)| ≤
      At * (Ct / σ ^ (d + 4)) * |(-τ + y0) - (-τ)| := by
    refine hTd ε hε lam hlam ξ (-τ) (-τ + y0) _ (by positivity) (fun u hu hu0 => ?_)
    have := hT u _ σ hu0 (by positivity) hσ (G.2 u hu hu0)
    rwa [show ((d + 4 : ℕ) : ℝ) / 2 = (d : ℝ) / 2 + 2 by push_cast; ring] at this
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hsplit, sum_wt,
    show d + 2 + 1 = d + 3 by ring]
  have hP : 0 < σ ^ (d + 3) := by positivity
  have e4 : σ ^ (d + 4) = σ * σ ^ (d + 3) := by ring
  have hdy : |(-τ + y0) - (-τ)| ≤ r ^ 2 := by rw [show (-τ + y0) - (-τ) = y0 by ring]; exact hy0
  have k1 : 3 * ‖η‖ * (Cs / σ ^ (d + 3)) ≤ 3 * ((d + 1) * r) * (Cs / σ ^ (d + 3)) := by gcongr
  have k2 : At * (Ct / σ ^ (d + 4)) * |(-τ + y0) - (-τ)| ≤ At * Ct * r / σ ^ (d + 3) := by
    calc At * (Ct / σ ^ (d + 4)) * |(-τ + y0) - (-τ)| ≤ At * (Ct / σ ^ (d + 4)) * r ^ 2 := by gcongr
      _ = At * Ct * r * (r / σ) / σ ^ (d + 3) := by rw [e4]; field_simp
      _ ≤ At * Ct * r * 1 / σ ^ (d + 3) := by
          gcongr; rw [div_le_one hσ]; linarith
      _ = At * Ct * r / σ ^ (d + 3) := by ring
  calc |(psi a b ε lam (ξ - η) (-τ + y0) - psi a b ε lam ξ (-τ + y0)) +
        (psi a b ε lam ξ (-τ + y0) - psi a b ε lam ξ (-τ))|
      ≤ 3 * ‖η‖ * (Cs / σ ^ (d + 3)) + At * (Ct / σ ^ (d + 4)) * |(-τ + y0) - (-τ)| :=
        (abs_add_le _ _).trans (add_le_add hsp htm)
    _ ≤ 3 * ((d + 1) * r) * (Cs / σ ^ (d + 3)) + At * Ct * r / σ ^ (d + 3) := add_le_add k1 k2
    _ = (3 * (d + 1) * Cs + At * Ct) * r / σ ^ (d + 3) := by ring
end ParabolicCZ
end
section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Real FourierTransform
open scoped RealInnerProductSpace
namespace ParabolicCZ
variable {d : ℕ} (a b : Fin d)
lemma integral_gauss_eq {c : ℝ} (hc : 0 < c) :
    ∫ v : EuclideanSpace ℝ (Fin d), exp (-c * ‖v‖ ^ 2) = (π / c) ^ ((d : ℝ) / 2) := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hc, finrank_euclideanSpace_fin]
lemma integral_sq_gauss_le {c : ℝ} (hc : 0 < c) :
    ∫ v : EuclideanSpace ℝ (Fin d), ‖v‖ ^ 2 * exp (-c * ‖v‖ ^ 2) ≤ 2 / c * (2 * π / c) ^ ((d : ℝ) / 2) := by
  have h2 : ∫ v : EuclideanSpace ℝ (Fin d), 2 / c * exp (-(c / 2) * ‖v‖ ^ 2) =
      2 / c * (2 * π / c) ^ ((d : ℝ) / 2) := by
    rw [integral_const_mul, integral_gauss_eq (half_pos hc)]; congr 2; field_simp
  rw [← h2]
  refine integral_mono (integrable_sq_gauss hc) ((integrable_gauss (half_pos hc)).const_mul _) (fun v => ?_)
  have hx := pow_mul_exp_neg_le 1 (show 0 ≤ c / 2 * ‖v‖ ^ 2 by positivity)
  simp only [pow_one, Nat.factorial_one, Nat.cast_one] at hx
  have he : exp (-c * ‖v‖ ^ 2) = exp (-(c / 2) * ‖v‖ ^ 2) * exp (-(c / 2 * ‖v‖ ^ 2)) := by
    rw [← exp_add]; ring_nf
  simp only
  rw [he]
  have h1 : ‖v‖ ^ 2 * exp (-(c / 2 * ‖v‖ ^ 2)) ≤ 2 / c := by
    rw [le_div_iff₀ hc]; nlinarith
  have := exp_pos (-(c / 2) * ‖v‖ ^ 2)
  calc ‖v‖ ^ 2 * (exp (-(c / 2) * ‖v‖ ^ 2) * exp (-(c / 2 * ‖v‖ ^ 2)))
      = (‖v‖ ^ 2 * exp (-(c / 2 * ‖v‖ ^ 2))) * exp (-(c / 2) * ‖v‖ ^ 2) := by ring
    _ ≤ 2 / c * exp (-(c / 2) * ‖v‖ ^ 2) := by gcongr
lemma abs_G_le_maj (s : ℝ) (hs : 0 < s) (ξ : EuclideanSpace ℝ (Fin d)) :
    |G a b s ξ| ≤ s ^ (-(d : ℝ) / 2) * (1 / s ^ 2 * (‖ξ‖ ^ 2 * exp (-(1 / (2 * s)) * ‖ξ‖ ^ 2)) +
      1 / s * exp (-(1 / (2 * s)) * ‖ξ‖ ^ 2)) := by
  unfold G
  have he : exp (-(‖ξ‖ ^ 2) / (2 * s)) = exp (-(1 / (2 * s)) * ‖ξ‖ ^ 2) := by congr 1; field_simp
  rw [he, abs_mul, abs_mul, abs_of_pos (rpow_pos_of_pos hs _), abs_of_pos (exp_pos _)]
  have h1 : |ξ a * ξ b| ≤ ‖ξ‖ ^ 2 := by have := abs_mul_apply_le ξ ξ a b; nlinarith
  have h2 := abs_kd_le a b
  have hP : |ξ a * ξ b / s ^ 2 - kd a b / s| ≤ ‖ξ‖ ^ 2 / s ^ 2 + 1 / s := by
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_div, abs_of_pos (by positivity : (0:ℝ) < s ^ 2), abs_of_pos hs]
    gcongr
  have := rpow_pos_of_pos hs (-(d : ℝ) / 2)
  have := exp_pos (-(1 / (2 * s)) * ‖ξ‖ ^ 2)
  calc s ^ (-(d : ℝ) / 2) * exp (-(1 / (2 * s)) * ‖ξ‖ ^ 2) * |ξ a * ξ b / s ^ 2 - kd a b / s|
      ≤ s ^ (-(d : ℝ) / 2) * exp (-(1 / (2 * s)) * ‖ξ‖ ^ 2) * (‖ξ‖ ^ 2 / s ^ 2 + 1 / s) := by gcongr
    _ = _ := by ring
lemma integrable_G (s : ℝ) (hs : 0 < s) : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => G a b s ξ) := by
  have hc : (0:ℝ) < 1 / (2 * s) := by positivity
  refine Integrable.mono' ((((integrable_sq_gauss hc).const_mul (1 / s ^ 2)).add
    ((integrable_gauss hc).const_mul (1 / s))).const_mul (s ^ (-(d : ℝ) / 2))) ?_
    (Eventually.of_forall fun ξ => by rw [Real.norm_eq_abs]; exact abs_G_le_maj a b s hs ξ)
  unfold G kd; fun_prop
lemma integral_abs_G_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s →
    ∫ ξ : EuclideanSpace ℝ (Fin d), |G a b s ξ| ≤ C / s := by
  refine ⟨4 * (4 * π) ^ ((d : ℝ) / 2) + (2 * π) ^ ((d : ℝ) / 2), by positivity, fun s hs => ?_⟩
  have hc : (0:ℝ) < 1 / (2 * s) := by positivity
  have hi1 := integrable_sq_gauss (V := EuclideanSpace ℝ (Fin d)) hc
  have hi2 := integrable_gauss (V := EuclideanSpace ℝ (Fin d)) hc
  calc ∫ ξ, |G a b s ξ| ≤ ∫ ξ : EuclideanSpace ℝ (Fin d), s ^ (-(d : ℝ) / 2) *
        (1 / s ^ 2 * (‖ξ‖ ^ 2 * exp (-(1 / (2 * s)) * ‖ξ‖ ^ 2)) + 1 / s * exp (-(1 / (2 * s)) * ‖ξ‖ ^ 2)) :=
        integral_mono (integrable_G a b s hs).abs (((hi1.const_mul _).add (hi2.const_mul _)).const_mul _)
          (fun ξ => abs_G_le_maj a b s hs ξ)
    _ = s ^ (-(d : ℝ) / 2) * (1 / s ^ 2 * (∫ ξ : EuclideanSpace ℝ (Fin d), ‖ξ‖ ^ 2 * exp (-(1 / (2 * s)) * ‖ξ‖ ^ 2)) +
          1 / s * (∫ ξ : EuclideanSpace ℝ (Fin d), exp (-(1 / (2 * s)) * ‖ξ‖ ^ 2))) := by
        rw [integral_const_mul, integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul,
          integral_const_mul]
    _ ≤ s ^ (-(d : ℝ) / 2) * (1 / s ^ 2 * (2 / (1 / (2 * s)) * (2 * π / (1 / (2 * s))) ^ ((d : ℝ) / 2)) +
          1 / s * (π / (1 / (2 * s))) ^ ((d : ℝ) / 2)) := by
        rw [integral_gauss_eq hc]
        have := integral_sq_gauss_le (d := d) hc
        have := rpow_pos_of_pos hs (-(d : ℝ) / 2)
        gcongr
    _ = (4 * (4 * π) ^ ((d : ℝ) / 2) + (2 * π) ^ ((d : ℝ) / 2)) / s := by
        have e1 : 2 * π / (1 / (2 * s)) = 4 * π * s := by field_simp; ring
        have e2 : π / (1 / (2 * s)) = 2 * π * s := by field_simp
        have e3 : 2 / (1 / (2 * s)) = 4 * s := by field_simp; ring
        rw [e1, e2, e3, mul_rpow (by positivity) hs.le, mul_rpow (by positivity) hs.le, neg_div,
          rpow_neg hs.le]
        have := rpow_pos_of_pos hs ((d : ℝ) / 2)
        field_simp
variable (d) in
noncomputable def splitE : EuclideanSpace ℝ (Fin (d + 1)) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin d) :=
  (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin d → ℝ))))
variable (d) in
lemma splitE_apply (z : EuclideanSpace ℝ (Fin (d + 1))) : splitE d z = (z 0, sp d z) := by
  refine Prod.ext rfl ?_
  ext j
  simp [splitE, sp, MeasurableEquiv.piFinSuccAbove]
  rfl
variable (d) in
lemma splitE_mp : MeasurePreserving (splitE d) volume (volume.prod volume) := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (d + 1))
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
  have h3 := (MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin d))
  exact h3.comp (h2.comp h1)
noncomputable def Phi (ε lam : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ := psi a b ε lam p.2 (-p.1)
lemma kH_eq_Phi (ε lam : ℝ) (z : EuclideanSpace ℝ (Fin (d + 1))) :
    kH a b ε lam z = Phi a b ε lam (splitE d z) := by
  rw [splitE_apply]; rfl
lemma measurable_Phi (ε lam : ℝ) : Measurable (Phi a b ε lam) := by
  unfold Phi psi G kd; fun_prop
lemma integrable_Phi {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam) :
    Integrable (Phi (d := d) a b ε lam) (volume.prod volume) := by
  obtain ⟨C, hC, hCb⟩ := integral_abs_G_le a b (d := d)
  have hm := measurable_Phi a b ε lam
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · refine Eventually.of_forall fun τ => ?_
    rcases le_or_gt (-τ) ε with h | h
    · simp only [Phi]
      simp_rw [psi_eq_zero a b hε lam _ h]; exact integrable_zero _ _ _
    · simp only [Phi, psi]
      exact (integrable_G a b (-τ) (hε.trans h)).const_mul _
  · have hg : Integrable (Set.indicator (Set.Iic (-ε)) (fun τ : ℝ => C / ε * exp (lam * τ))) := by
      rw [integrable_indicator_iff measurableSet_Iic]
      exact (integrableOn_exp_mul_Iic hlam (-ε)).const_mul _
    refine Integrable.mono' hg (hm.aestronglyMeasurable.norm.integral_prod_right') (Eventually.of_forall fun τ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    rcases le_or_gt (-τ) ε with h | h
    · simp only [Phi]
      simp_rw [psi_eq_zero a b hε lam _ h]
      simp only [norm_zero, integral_zero]
      exact Set.indicator_nonneg (fun _ _ => by positivity) _
    · have hs : 0 < -τ := hε.trans h
      rw [Set.indicator_of_mem (by simp; linarith)]
      simp only [Phi, psi, norm_mul, Real.norm_eq_abs]
      rw [integral_const_mul, abs_of_nonneg (Real.smoothTransition.nonneg _), abs_of_pos (exp_pos _)]
      have h1 := Real.smoothTransition.le_one (-τ / ε - 1)
      have h0 := Real.smoothTransition.nonneg (-τ / ε - 1)
      have h2 := hCb (-τ) hs
      have h3 : C / -τ ≤ C / ε := div_le_div_of_nonneg_left hC hε h.le
      have h4 : 0 ≤ ∫ ξ : EuclideanSpace ℝ (Fin d), |G a b (-τ) ξ| := integral_nonneg fun _ => abs_nonneg _
      have he : exp (-(lam * -τ)) = exp (lam * τ) := by ring_nf
      rw [he]
      have := exp_pos (lam * τ)
      calc smoothTransition (-τ / ε - 1) * exp (lam * τ) * ∫ ξ, |G a b (-τ) ξ|
          ≤ 1 * exp (lam * τ) * (C / ε) := by gcongr; exact h2.trans h3
        _ = C / ε * exp (lam * τ) := by ring
lemma integrable_kH {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam) :
    Integrable (kH (d := d) a b ε lam) := by
  have h := integrable_Phi a b (d := d) hε hlam
  rw [← (splitE_mp d).integrable_comp_emb (splitE d).measurableEmbedding] at h
  refine h.congr (Eventually.of_forall fun z => ?_)
  simp [Function.comp, kH_eq_Phi]
lemma measurable_kH (ε lam : ℝ) : Measurable (kH (d := d) a b ε lam) := by
  have : kH (d := d) a b ε lam = Phi a b ε lam ∘ splitE d := by funext z; exact kH_eq_Phi a b ε lam z
  rw [this]; exact (measurable_Phi a b ε lam).comp (splitE d).measurable
lemma abs_kH_le {ε : ℝ} (hε : 0 < ε) : ∃ M : ℝ, 0 ≤ M ∧ ∀ lam : ℝ, 0 ≤ lam →
    ∀ z : EuclideanSpace ℝ (Fin (d + 1)), |kH a b ε lam z| ≤ M := by
  obtain ⟨C, hC, hCb⟩ := envelope_le ((d : ℝ) / 2 + 1) (by positivity)
  refine ⟨C * ε ^ (-((d : ℝ) / 2 + 1)), by have := rpow_pos_of_pos hε (-((d : ℝ) / 2 + 1)); positivity,
    fun lam hlam z => ?_⟩
  unfold kH
  rcases le_or_gt (-(z 0)) ε with h | h
  · rw [psi_eq_zero a b hε lam _ h, abs_zero]
    have := rpow_pos_of_pos hε (-((d : ℝ) / 2 + 1)); positivity
  · have hs : 0 < -(z 0) := hε.trans h
    refine (abs_psi_le a b hlam _ hs).trans ?_
    have h1 := hCb (-(z 0)) (‖sp d z‖ ^ 2) hs (by positivity)
    refine h1.trans ?_
    have hd : (0:ℝ) ≤ d / 2 := by positivity
    exact mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos hε (h.le.trans (le_max_left _ _)) (by linarith)) hC.le
lemma memLp_kH {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam) :
    MemLp (fun z : EuclideanSpace ℝ (Fin (d + 1)) => (kH a b ε lam z : ℂ)) 2 := by
  obtain ⟨M, hM, hMb⟩ := abs_kH_le a b (d := d) hε
  have hr : MemLp (kH (d := d) a b ε lam) 2 := by
    rw [memLp_two_iff_integrable_sq (measurable_kH a b ε lam).aestronglyMeasurable]
    refine Integrable.mono' ((integrable_kH a b hε hlam).abs.const_mul M)
      ((measurable_kH a b ε lam).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq, ← abs_mul_abs_self]
    exact mul_le_mul_of_nonneg_right (hMb lam hlam.le z) (abs_nonneg _)
  exact hr.ofReal
end ParabolicCZ
end
section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Real FourierTransform
open scoped RealInnerProductSpace
namespace ParabolicCZ
variable {d : ℕ} (a b : Fin d)
lemma inner_split (z ζ : EuclideanSpace ℝ (Fin (d + 1))) :
    ⟪z, ζ⟫ = z 0 * ζ 0 + ⟪sp d z, sp d ζ⟫ := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ, sp]
  ring
lemma spatial_fourier_Phi {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 ≤ lam) (τ : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    ‖∫ ξ : EuclideanSpace ℝ (Fin d), Complex.exp (↑(-2 * π * ⟪ξ, w⟫) * Complex.I) * (Phi a b ε lam (τ, ξ) : ℂ)‖
      ≤ Set.indicator (Set.Iic 0) (fun τ : ℝ =>
          4 * π ^ 2 * (2 * π) ^ ((d : ℝ) / 2) * (‖w‖ ^ 2 * exp ((2 * π ^ 2 * ‖w‖ ^ 2) * τ))) τ := by
  rcases le_or_gt (-τ) ε with h | h
  · simp only [Phi]
    simp_rw [psi_eq_zero a b hε lam _ h]
    simp only [Complex.ofReal_zero, mul_zero, integral_zero, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => by positivity) _
  · have hs : 0 < -τ := hε.trans h
    rw [Set.indicator_of_mem (show τ ∈ Set.Iic (0:ℝ) by simp; linarith)]
    have e : ∀ ξ : EuclideanSpace ℝ (Fin d),
        Complex.exp (↑(-2 * π * ⟪ξ, w⟫) * Complex.I) * (Phi a b ε lam (τ, ξ) : ℂ) =
          ((smoothTransition (-τ / ε - 1) * exp (-(lam * -τ)) : ℝ) : ℂ) *
            (Complex.exp (↑(-2 * π * ⟪ξ, w⟫) * Complex.I) • (G a b (-τ) ξ : ℂ)) := by
      intro ξ; simp only [Phi, psi, smul_eq_mul]; push_cast; ring
    simp_rw [e]
    rw [integral_const_mul, ← Real.fourier_eq', norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) (exp_pos _).le)]
    have h1 := norm_fourier_G_le a b hs w
    have h2 : smoothTransition (-τ / ε - 1) * exp (-(lam * -τ)) ≤ 1 :=
      mul_le_one₀ (Real.smoothTransition.le_one _) (exp_pos _).le
        (exp_le_one_iff.2 (by nlinarith))
    have he : exp (-(2 * π ^ 2 * -τ) * ‖w‖ ^ 2) = exp ((2 * π ^ 2 * ‖w‖ ^ 2) * τ) := by ring_nf
    rw [he] at h1
    have h3 : 0 ≤ ‖𝓕 (fun ξ : EuclideanSpace ℝ (Fin d) => (G a b (-τ) ξ : ℂ)) w‖ := norm_nonneg _
    calc smoothTransition (-τ / ε - 1) * exp (-(lam * -τ)) *
          ‖𝓕 (fun ξ : EuclideanSpace ℝ (Fin d) => (G a b (-τ) ξ : ℂ)) w‖
        ≤ 1 * ‖𝓕 (fun ξ : EuclideanSpace ℝ (Fin d) => (G a b (-τ) ξ : ℂ)) w‖ := by gcongr
      _ ≤ _ := by rw [one_mul]; exact h1
lemma norm_fourier_kH_le {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam) (ζ : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖𝓕 (fun z : EuclideanSpace ℝ (Fin (d + 1)) => (kH a b ε lam z : ℂ)) ζ‖ ≤ 2 * (2 * π) ^ ((d : ℝ) / 2) := by
  set w := sp d ζ
  set Ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℂ := fun p =>
    Complex.exp (↑(-2 * π * (p.1 * ζ 0 + ⟪p.2, w⟫)) * Complex.I) * (Phi a b ε lam p : ℂ) with hΨ
  have hPhi := integrable_Phi a b (d := d) hε hlam
  have hΨi : Integrable Ψ (volume.prod volume) := by
    refine Integrable.mono' hPhi.norm ?_ (Eventually.of_forall fun p => ?_)
    · refine ((by fun_prop : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
        Complex.exp (↑(-2 * π * (p.1 * ζ 0 + ⟪p.2, w⟫)) * Complex.I)).aestronglyMeasurable).mul ?_
      exact (Complex.measurable_ofReal.comp (measurable_Phi a b ε lam)).aestronglyMeasurable
    · simp only [hΨ, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]; rfl
  have h1 : 𝓕 (fun z : EuclideanSpace ℝ (Fin (d + 1)) => (kH a b ε lam z : ℂ)) ζ =
      ∫ p, Ψ p ∂(volume.prod volume) := by
    rw [Real.fourier_eq', ← (splitE_mp d).integral_comp' Ψ]
    congr 1; funext z
    simp only [hΨ, splitE_apply, kH_eq_Phi a b ε lam z, smul_eq_mul, inner_split]
    rfl
  have h2 : ∫ p, Ψ p ∂(volume.prod volume) = ∫ τ, ∫ ξ, Ψ (τ, ξ) := integral_prod Ψ hΨi
  have h3 : ∀ τ : ℝ, ∫ ξ, Ψ (τ, ξ) = Complex.exp (↑(-2 * π * (τ * ζ 0)) * Complex.I) *
      ∫ ξ : EuclideanSpace ℝ (Fin d), Complex.exp (↑(-2 * π * ⟪ξ, w⟫) * Complex.I) * (Phi a b ε lam (τ, ξ) : ℂ) := by
    intro τ
    rw [← integral_const_mul]
    congr 1; funext ξ
    simp only [hΨ]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  set c := 4 * π ^ 2 * (2 * π) ^ ((d : ℝ) / 2) with hc
  set g : ℝ → ℝ := Set.indicator (Set.Iic 0) (fun τ : ℝ => c * (‖w‖ ^ 2 * exp ((2 * π ^ 2 * ‖w‖ ^ 2) * τ)))
    with hg
  have hle : ∀ τ, ‖∫ ξ, Ψ (τ, ξ)‖ ≤ g τ := by
    intro τ
    rw [h3, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact spatial_fourier_Phi a b hε hlam.le τ w
  rcases eq_or_lt_of_le (norm_nonneg w) with hw | hw
  ·
    have hg0 : ∀ τ, g τ = 0 := by
      intro τ; simp only [hg, ← hw]; simp
    rw [h1, h2]
    refine (norm_integral_le_integral_norm _).trans ?_
    have : ∫ τ, ‖∫ ξ, Ψ (τ, ξ)‖ = 0 := by
      refine integral_eq_zero_of_ae (Eventually.of_forall fun τ => ?_)
      exact le_antisymm ((hle τ).trans (hg0 τ).le) (norm_nonneg _)
    rw [this]; positivity
  · have ha : 0 < 2 * π ^ 2 * ‖w‖ ^ 2 := by positivity
    have hgi : Integrable g := by
      rw [hg, integrable_indicator_iff measurableSet_Iic]
      exact ((integrableOn_exp_mul_Iic ha 0).const_mul (‖w‖ ^ 2)).const_mul c
    have hgint : ∫ τ, g τ = 2 * (2 * π) ^ ((d : ℝ) / 2) := by
      rw [hg, integral_indicator measurableSet_Iic, integral_const_mul, integral_const_mul,
        integral_exp_mul_Iic ha 0, hc]
      simp only [mul_zero, exp_zero]
      field_simp
      norm_num
    rw [h1, h2]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← hgint]
    exact integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hgi
      (Eventually.of_forall hle)
end ParabolicCZ
end
section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace ParabolicCZ
variable {n : ℕ} (w : Fin n → ℕ)
lemma corner_mem_cellZ (L : ℝ) (hL : 0 < L) (k : ℕ) (z : Fin n → ℤ) :
    (WithLp.toLp 2 fun i => (z i : ℝ) * wd w L k i) ∈ cellZ w L k z := by
  funext i
  simp only [idx, PiLp.toLp_apply]
  rw [mul_div_cancel_right₀ _ (wd_pos w L hL k i).ne', Int.floor_intCast]
lemma volume_cellZ_succ (L : ℝ) (hL : 0 < L) (k : ℕ) (z z' : Fin n → ℤ) :
    volume (cellZ w L k z') = (2 ^ (∑ i, w i) : ℝ≥0∞) * volume (cellZ w L (k + 1) z) := by
  rw [volume_cellZ w L hL, volume_cellZ w L hL]
  have : ∀ i, ENNReal.ofReal (wd w L k i) = 2 ^ w i * ENNReal.ofReal (wd w L (k + 1) i) := by
    intro i
    rw [wd_succ w L k i, mul_comm, ENNReal.ofReal_mul (by positivity)]
    congr 1; push_cast; norm_cast
  simp_rw [this, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
theorem good_bad (hn : 0 < n) (hw : ∀ i, 0 < w i) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (hf : Integrable f volume) (α : ℝ) (hα : 0 < α) :
    ∃ (ι : Type) (_ : Countable ι) (c : ι → EuclideanSpace ℝ (Fin n)) (r : ι → ℝ)
      (b : ι → EuclideanSpace ℝ (Fin n) → ℂ),
      (∀ k, 0 < r k) ∧
      (∀ k, Integrable (b k) volume) ∧
      (∀ k, ∫ x, b k x = 0) ∧
      (∀ k x, b k x ≠ 0 → x ∈ cbox w (c k) (r k)) ∧
      (∀ x k l, b k x ≠ 0 → b l x ≠ 0 → k = l) ∧
      Integrable (fun x => ∑' k, b k x) volume ∧
      (∀ᵐ x, ‖f x - ∑' k, b k x‖ ≤ 2 ^ (∑ i, w i) * α) ∧
      eLpNorm (fun x => f x - ∑' k, b k x) 1 volume ≤ eLpNorm f 1 volume ∧
      ∑' k, eLpNorm (b k) 1 volume ≤ 2 * eLpNorm f 1 volume ∧
      ∑' k, volume (obox w (c k) (2 * r k)) ≤
        (2 ^ n * 2 ^ (∑ i, w i) : ℝ≥0∞) / ENNReal.ofReal α * eLpNorm f 1 volume := by
  classical
  set Qd : ℕ := ∑ i, w i with hQd
  have hQ1 : 1 ≤ Qd := by
    have := Finset.single_le_sum (f := w) (fun i _ => Nat.zero_le _) (Finset.mem_univ ⟨0, hn⟩)
    have := hw ⟨0, hn⟩; omega
  set L : ℝ := max 1 ((∫ x, ‖f x‖) / α) with hLdef
  have hL1 : 1 ≤ L := le_max_left _ _
  have hL : 0 < L := by linarith
  have hLQ : (∫ x, ‖f x‖) ≤ α * L ^ Qd := by
    have h1 : (∫ x, ‖f x‖) / α ≤ L := le_max_right _ _
    have h2 : L ≤ L ^ Qd := le_self_pow₀ hL1 (by omega)
    rw [div_le_iff₀ hα] at h1; nlinarith
  set C : ℕ × (Fin n → ℤ) → Set (EuclideanSpace ℝ (Fin n)) := fun p => cellZ w L p.1 p.2 with hCdef
  have hCm : ∀ p, MeasurableSet (C p) := fun p => measurableSet_cellZ w L hL p.1 p.2
  have hC0 : ∀ p, volume (C p) ≠ 0 := by
    intro p; have := volume_cell_ne_zero w L hL p.1 (WithLp.toLp 2 fun i => (p.2 i : ℝ) * wd w L p.1 i)
    rwa [cell_eq, corner_mem_cellZ w L hL] at this
  have hCt : ∀ p, volume (C p) ≠ ⊤ := by
    intro p; simp only [hCdef]; rw [volume_cellZ w L hL]
    exact ENNReal.prod_ne_top fun i _ => ENNReal.ofReal_ne_top
  set v : ℕ × (Fin n → ℤ) → ℝ := fun p => (volume (C p)).toReal with hvdef
  have hv : ∀ p, 0 < v p := fun p => ENNReal.toReal_pos (hC0 p) (hCt p)
  have hvC : ∀ p, volume (C p) = ENNReal.ofReal (v p) := fun p => (ENNReal.ofReal_toReal (hCt p)).symm
  set A : ℕ × (Fin n → ℤ) → ℝ := fun p => (∫ y in C p, ‖f y‖) / v p with hAdef
  set sel : ℕ × (Fin n → ℤ) → Prop :=
    fun p => α < A p ∧ ∀ m < p.1, ∀ x ∈ C p, A (m, idx w L m x) ≤ α with hsel
  have hA0 : ∀ z, A (0, z) ≤ α := by
    intro z
    simp only [hAdef]
    rw [div_le_iff₀ (hv _)]
    have hv0 : v (0, z) = L ^ Qd := by
      simp only [hvdef, hCdef]
      rw [volume_cellZ w L hL, ENNReal.toReal_prod]
      simp_rw [ENNReal.toReal_ofReal (wd_pos w L hL 0 _).le]
      simp [wd, Finset.prod_pow_eq_pow_sum, hQd]
    rw [hv0]
    exact (setIntegral_le_integral hf.norm (Eventually.of_forall fun _ => norm_nonneg _)).trans hLQ
  have hcorner : ∀ p, (WithLp.toLp 2 fun i => (p.2 i : ℝ) * wd w L p.1 i) ∈ C p :=
    fun p => corner_mem_cellZ w L hL p.1 p.2
  have hidx : ∀ p, ∀ x ∈ C p, idx w L p.1 x = p.2 := fun p x hx => hx
  have hdisjSel : ∀ p q, sel p → sel q → p ≠ q → Disjoint (C p) (C q) := by
    intro p q hp hq hpq
    refine Set.disjoint_left.2 fun x hxp hxq => ?_
    rcases lt_trichotomy p.1 q.1 with h | h | h
    · have := hq.2 p.1 h x hxq
      rw [hidx p x hxp] at this
      exact absurd hp.1 (not_lt.2 (by simpa using this))
    · apply hpq
      ext1
      · exact h
      · rw [← hidx p x hxp, ← hidx q x hxq, h]
    · have := hp.2 q.1 h x hxp
      rw [hidx q x hxq] at this
      exact absurd hq.1 (not_lt.2 (by simpa using this))
  have hoff : ∀ x, (∀ p, sel p → x ∉ C p) → ∀ j, A (j, idx w L j x) ≤ α := by
    intro x hx
    by_contra hcon
    push_neg at hcon
    set j0 := Nat.find hcon
    refine hx (j0, idx w L j0 x) ⟨Nat.find_spec hcon, fun m hm y hy => ?_⟩ rfl
    have : idx w L m y = idx w L m x := idx_eq_of_le w L hL hm.le hy
    rw [this]; exact not_lt.1 (Nat.find_min hcon hm)
  have hup : ∀ p, sel p → A p ≤ 2 ^ Qd * α := by
    rintro ⟨k, z⟩ hp
    rcases k with _ | j
    · exact absurd (hA0 z) (not_le.2 hp.1)
    · set x0 := (WithLp.toLp 2 fun i => (z i : ℝ) * wd w L (j + 1) i)
      have hx0 : x0 ∈ C (j + 1, z) := hcorner (j + 1, z)
      have hpar := hp.2 j (Nat.lt_succ_self j) x0 hx0
      have hsub : C (j + 1, z) ⊆ C (j, idx w L j x0) := fun y hy =>
        idx_eq_of_le w L hL (Nat.le_succ j) (show idx w L (j+1) y = idx w L (j+1) x0 from
          (hidx _ y hy).trans (hidx _ x0 hx0).symm)
      have hvv : v (j, idx w L j x0) = 2 ^ Qd * v (j + 1, z) := by
        simp only [hvdef, hCdef]
        rw [volume_cellZ_succ w L hL j z, ENNReal.toReal_mul]
        simp [hQd]
      simp only [hAdef] at hpar ⊢
      rw [div_le_iff₀ (hv _)] at hpar ⊢
      have hI : (∫ y in C (j + 1, z), ‖f y‖) ≤ ∫ y in C (j, idx w L j x0), ‖f y‖ :=
        setIntegral_mono_set hf.norm.integrableOn
          (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall hsub)
      rw [hvv] at hpar
      linarith
  let ι := {p : ℕ × (Fin n → ℤ) // sel p}
  set O : ι → Set (EuclideanSpace ℝ (Fin n)) := fun k => C k.1 with hOdef
  have hOm : ∀ k, MeasurableSet (O k) := fun k => hCm k.1
  have hpair : Pairwise (Function.onFun Disjoint O) := by
    intro k l hkl
    exact hdisjSel k.1 l.1 k.2 l.2 (fun h => hkl (Subtype.ext h))
  set mm : ι → ℂ := fun k => (∫ x in O k, f x) / (v k.1 : ℂ) with hmdef
  set b : ι → EuclideanSpace ℝ (Fin n) → ℂ := fun k => (O k).indicator (fun x => f x - mm k)
    with hbdef
  have hlow : ∀ k : ι, α * v k.1 < ∫ x in O k, ‖f x‖ := by
    intro k; have := k.2.1; simp only [hAdef] at this; rwa [lt_div_iff₀ (hv _)] at this
  have hupk : ∀ k : ι, (∫ x in O k, ‖f x‖) ≤ 2 ^ Qd * α * v k.1 := by
    intro k; have := hup k.1 k.2; simp only [hAdef] at this; rwa [div_le_iff₀ (hv _)] at this
  have hnm : ∀ k : ι, ‖mm k‖ * v k.1 ≤ ∫ x in O k, ‖f x‖ := by
    intro k
    simp only [hmdef, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hv k.1)]
    rw [div_mul_cancel₀ _ (hv k.1).ne']
    exact norm_integral_le_integral_norm _
  have hlQ : ∀ k : ι, ∫⁻ x in O k, ‖f x‖ₑ = ENNReal.ofReal (∫ x in O k, ‖f x‖) := fun k =>
    (ofReal_integral_norm_eq_lintegral_enorm hf.integrableOn).symm
  have hmQ : ∀ k : ι, ‖mm k‖ₑ * volume (O k) ≤ ∫⁻ x in O k, ‖f x‖ₑ := by
    intro k
    have e1 : volume (O k) = ENNReal.ofReal (v k.1) := hvC k.1
    rw [e1, hlQ, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hnm k)
  have hBO : ∀ k x, x ∈ O k → ∑' l, b l x = f x - mm k := by
    intro k x hx
    rw [tsum_eq_single k]
    · simp [hbdef, indicator_of_mem hx]
    · intro l hl
      have : x ∉ O l := fun hx' => Set.disjoint_left.1 (hpair hl.symm) hx hx'
      simp [hbdef, indicator_of_notMem this]
  have hBn : ∀ x, (∀ k, x ∉ O k) → ∑' l, b l x = 0 := by
    intro x hx
    simp [hbdef, indicator_of_notMem (hx _)]
  have hbint : ∀ k, Integrable (b k) volume := by
    intro k
    refine (integrable_indicator_iff (hOm k)).2 ?_
    exact hf.integrableOn.sub (integrableOn_const (hCt k.1))
  have hSum : ∀ x, Summable (fun k => b k x) := by
    intro x
    by_cases h : ∃ k, x ∈ O k
    · obtain ⟨k, hk⟩ := h
      refine (hasSum_single k fun l hl => ?_).summable
      have : x ∉ O l := fun hx' => Set.disjoint_left.1 (hpair hl.symm) hk hx'
      simp [hbdef, indicator_of_notMem this]
    · push_neg at h
      have : (fun k => b k x) = fun _ => 0 := by
        funext k; simp [hbdef, indicator_of_notMem (h k)]
      rw [this]; exact summable_zero
  have hbk : ∀ k, eLpNorm (b k) 1 volume ≤ 2 * ∫⁻ x in O k, ‖f x‖ₑ := by
    intro k
    rw [eLpNorm_one_eq_lintegral_enorm]
    simp only [hbdef, enorm_indicator_eq_indicator_enorm]
    rw [lintegral_indicator (hOm k)]
    calc ∫⁻ x in O k, ‖f x - mm k‖ₑ ≤ ∫⁻ x in O k, (‖f x‖ₑ + ‖mm k‖ₑ) :=
          lintegral_mono fun x => enorm_sub_le
      _ = (∫⁻ x in O k, ‖f x‖ₑ) + ‖mm k‖ₑ * volume (O k) := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const]
      _ ≤ (∫⁻ x in O k, ‖f x‖ₑ) + ∫⁻ x in O k, ‖f x‖ₑ := by gcongr; exact hmQ k
      _ = 2 * ∫⁻ x in O k, ‖f x‖ₑ := by rw [two_mul]
  have hUnion : ∑' k, ∫⁻ x in O k, ‖f x‖ₑ = ∫⁻ x in ⋃ k, O k, ‖f x‖ₑ :=
    (lintegral_iUnion hOm hpair _).symm
  have hsumb : ∑' k, eLpNorm (b k) 1 volume ≤ 2 * eLpNorm f 1 volume := by
    calc ∑' k, eLpNorm (b k) 1 volume ≤ ∑' k, 2 * ∫⁻ x in O k, ‖f x‖ₑ :=
          ENNReal.tsum_le_tsum hbk
      _ = 2 * ∫⁻ x in ⋃ k, O k, ‖f x‖ₑ := by rw [ENNReal.tsum_mul_left, hUnion]
      _ ≤ 2 * eLpNorm f 1 volume := by
          rw [eLpNorm_one_eq_lintegral_enorm]; gcongr; exact Measure.restrict_le_self
  have hfL1 : eLpNorm f 1 volume < ⊤ := (memLp_one_iff_integrable.2 hf).2
  refine ⟨ι, inferInstance, fun k => WithLp.toLp 2 fun i => (k.1.2 i : ℝ) * wd w L k.1.1 i,
    fun k => L / 2 ^ k.1.1, b, fun k => by positivity, hbint, ?_, ?_, ?_, ?_, ?_, ?_, hsumb, ?_⟩
  ·
    intro k
    simp only [hbdef]
    rw [integral_indicator (hOm k), integral_sub hf.integrableOn
      (integrableOn_const (hCt k.1)), setIntegral_const]
    have hvr : volume.real (O k) = v k.1 := by simp [measureReal_def, hOdef, hvdef]
    rw [hvr, Complex.real_smul, hmdef]
    have : (v k.1 : ℂ) ≠ 0 := by exact_mod_cast (hv k.1).ne'
    field_simp
    ring
  ·
    intro k x hx
    have hxO : x ∈ O k := by
      by_contra h; exact hx (by simp [hbdef, indicator_of_notMem h])
    exact mem_cbox_of_mem_cellZ w L hL hxO
  ·
    intro x k l hk hl
    by_contra hkl
    have hxk : x ∈ O k := by
      by_contra h; exact hk (by simp [hbdef, indicator_of_notMem h])
    have hxl : x ∈ O l := by
      by_contra h; exact hl (by simp [hbdef, indicator_of_notMem h])
    exact Set.disjoint_left.1 (hpair hkl) hxk hxl
  ·
    refine ⟨?_, ?_⟩
    · refine aestronglyMeasurable_of_tendsto_ae (u := (atTop : Filter (Finset ι)))
        (f := fun (t : Finset ι) x => ∑ k ∈ t, b k x) (fun t => ?_)
        (ae_of_all _ fun x => (hSum x).hasSum)
      exact Finset.aestronglyMeasurable_fun_sum t (fun k _ => (hbint k).1)
    · rw [hasFiniteIntegral_iff_enorm]
      calc ∫⁻ x, ‖∑' k, b k x‖ₑ ≤ ∫⁻ x, ∑' k, ‖b k x‖ₑ :=
            lintegral_mono fun x => enorm_tsum_le_tsum_enorm
        _ = ∑' k, ∫⁻ x, ‖b k x‖ₑ := lintegral_tsum fun k => (hbint k).1.enorm
        _ = ∑' k, eLpNorm (b k) 1 volume := by simp [eLpNorm_one_eq_lintegral_enorm]
        _ < ⊤ := lt_of_le_of_lt hsumb (ENNReal.mul_lt_top (by norm_num) hfL1)
  ·
    filter_upwards [ae_tendsto_avg w L hL hw hf.norm] with x hx
    by_cases h : ∃ k, x ∈ O k
    · obtain ⟨k, hk⟩ := h
      rw [hBO k x hk, sub_sub_cancel]
      have h1 : ‖mm k‖ * v k.1 ≤ 2 ^ Qd * α * v k.1 := (hnm k).trans (hupk k)
      exact le_of_mul_le_mul_right h1 (hv k.1)
    · push_neg at h
      rw [hBn x h, sub_zero]
      have hsmall := hoff x (fun p hp hxp => h ⟨p, hp⟩ hxp)
      have hle : ‖f x‖ ≤ α := by
        refine le_of_tendsto' hx fun j => ?_
        have := hsmall j
        simp only [hAdef, hvdef, hCdef] at this
        rw [setAverage_eq, smul_eq_mul, measureReal_def, inv_mul_eq_div]
        exact this
      have h2 : (1 : ℝ) ≤ 2 ^ Qd := one_le_pow₀ (by norm_num)
      nlinarith
  ·
    rw [eLpNorm_one_eq_lintegral_enorm, eLpNorm_one_eq_lintegral_enorm]
    have hpt : ∀ x, ‖f x - ∑' k, b k x‖ₑ ≤ (⋃ k, O k)ᶜ.indicator (fun x => ‖f x‖ₑ) x +
        ∑' k, (O k).indicator (fun _ => ‖mm k‖ₑ) x := by
      intro x
      by_cases h : ∃ k, x ∈ O k
      · obtain ⟨k, hk⟩ := h
        rw [hBO k x hk, sub_sub_cancel]
        have : x ∉ (⋃ k, O k)ᶜ := fun h' => h' (mem_iUnion.2 ⟨k, hk⟩)
        rw [indicator_of_notMem this, zero_add, tsum_eq_single k, indicator_of_mem hk]
        intro l hl
        have : x ∉ O l := fun hx' => Set.disjoint_left.1 (hpair hl.symm) hk hx'
        rw [indicator_of_notMem this]
      · push_neg at h
        rw [hBn x h, sub_zero]
        have : x ∈ (⋃ k, O k)ᶜ := fun h' => by
          obtain ⟨k, hk⟩ := mem_iUnion.1 h'; exact h k hk
        rw [indicator_of_mem this]
        simp [indicator_of_notMem (h _)]
    calc ∫⁻ x, ‖f x - ∑' k, b k x‖ₑ
        ≤ ∫⁻ x, ((⋃ k, O k)ᶜ.indicator (fun x => ‖f x‖ₑ) x +
            ∑' k, (O k).indicator (fun _ => ‖mm k‖ₑ) x) := lintegral_mono hpt
      _ = (∫⁻ x in (⋃ k, O k)ᶜ, ‖f x‖ₑ) + ∑' k, ‖mm k‖ₑ * volume (O k) := by
          rw [lintegral_add_right' _ (AEMeasurable.ennreal_tsum fun k =>
              (aemeasurable_const.indicator (hOm k))),
            lintegral_indicator (MeasurableSet.iUnion hOm).compl,
            lintegral_tsum fun k => aemeasurable_const.indicator (hOm k)]
          simp only [lintegral_indicator_const (hOm _)]
      _ ≤ (∫⁻ x in (⋃ k, O k)ᶜ, ‖f x‖ₑ) + ∑' k, ∫⁻ x in O k, ‖f x‖ₑ := by
          gcongr with k; exact hmQ k
      _ = ∫⁻ x, ‖f x‖ₑ := by
          rw [hUnion, add_comm, lintegral_add_compl _ (MeasurableSet.iUnion hOm)]
  ·
    have hQle : ∀ k : ι, volume (O k) ≤ (∫⁻ x in O k, ‖f x‖ₑ) / ENNReal.ofReal α := by
      intro k
      have e1 : volume (O k) = ENNReal.ofReal (v k.1) := hvC k.1
      rw [e1, hlQ, ← ENNReal.ofReal_div_of_pos hα]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [le_div_iff₀ hα]; linarith [hlow k]
    calc ∑' k : ι, volume (obox w (WithLp.toLp 2 fun i => (k.1.2 i : ℝ) * wd w L k.1.1 i)
          (2 * (L / 2 ^ k.1.1)))
        = ∑' k : ι, (2 ^ n * 2 ^ Qd : ℝ≥0∞) * volume (O k) :=
          tsum_congr fun k => volume_obox_two_mul w L hL k.1.1 _ k.1.2
      _ ≤ ∑' k : ι, (2 ^ n * 2 ^ Qd : ℝ≥0∞) * ((∫⁻ x in O k, ‖f x‖ₑ) / ENNReal.ofReal α) := by
          gcongr with k; exact hQle k
      _ = (2 ^ n * 2 ^ Qd : ℝ≥0∞) / ENNReal.ofReal α * ∑' k, ∫⁻ x in O k, ‖f x‖ₑ := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun k => ?_
          simp only [div_eq_mul_inv]; ring
      _ ≤ _ := by
          rw [hUnion, eLpNorm_one_eq_lintegral_enorm]
          gcongr
          exact Measure.restrict_le_self
end ParabolicCZ
end
section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace ParabolicCZ
variable {n : ℕ} (w : Fin n → ℕ)
lemma mem_obox_add_iff (u c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    u + c ∈ obox w c r ↔ u ∈ obox w 0 r := by
  simp [obox]
lemma sub_mem_cbox_zero {y c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (h : y ∈ cbox w c r) :
    y - c ∈ cbox w 0 r := by
  intro i; simpa using h i
theorem lintegral_compl_obox_le (K : EuclideanSpace ℝ (Fin n) → ℂ)
    (hK : AEStronglyMeasurable K volume) (B : ℝ≥0∞)
    (hH : ∀ y r, 0 < r → y ∈ cbox w 0 r → ∫⁻ x in (obox w 0 (2 * r))ᶜ, ‖K (x - y) - K x‖ₑ ≤ B)
    (b : EuclideanSpace ℝ (Fin n) → ℂ) (hb : Integrable b volume) (hb0 : ∫ x, b x = 0)
    (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) (hr : 0 < r)
    (hsupp : ∀ x, b x ≠ 0 → x ∈ cbox w c r) :
    ∫⁻ x in (obox w c (2 * r))ᶜ, ‖∫ y, K (x - y) * b y‖ₑ ≤ B * eLpNorm b 1 volume := by
  set S : Set (EuclideanSpace ℝ (Fin n)) := (obox w c (2 * r))ᶜ with hS
  have hSm : MeasurableSet S := (measurableSet_obox w _ _).compl
  set F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun x y => ‖K (x - y) - K (x - c)‖ₑ * ‖b y‖ₑ with hF
  have h1 : ∀ x, ‖∫ y, K (x - y) * b y‖ₑ ≤ ∫⁻ y, F x y := by
    intro x
    by_cases hint : Integrable (fun y => K (x - y) * b y) volume
    · have hz : ∫ y, K (x - c) * b y = 0 := by rw [integral_const_mul, hb0, mul_zero]
      have heq : ∫ y, K (x - y) * b y = ∫ y, (K (x - y) - K (x - c)) * b y := by
        calc ∫ y, K (x - y) * b y = (∫ y, K (x - y) * b y) - ∫ y, K (x - c) * b y := by simp [hz]
          _ = ∫ y, (K (x - y) * b y - K (x - c) * b y) :=
              (integral_sub hint (hb.const_mul _)).symm
          _ = ∫ y, (K (x - y) - K (x - c)) * b y := by congr 1; funext y; ring
      rw [heq]
      refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
      simp [hF, enorm_mul]
    · rw [integral_undef hint]; simp
  have hFm : AEMeasurable (Function.uncurry F) (volume.prod volume) := by
    have h2 : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        K (p.1 - p.2) - K (p.1 - c)) (volume.prod volume) := by
      refine (hK.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub volume volume)).sub ?_
      exact (hK.comp_quasiMeasurePreserving
        (measurePreserving_sub_right volume c).quasiMeasurePreserving).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst
    exact h2.enorm.mul (hb.1.enorm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hprod : (volume.restrict S).prod (volume : Measure (EuclideanSpace ℝ (Fin n))) =
      (volume.prod volume).restrict (S ×ˢ univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hFmS : AEMeasurable (Function.uncurry F) ((volume.restrict S).prod volume) := by
    rw [hprod]; exact hFm.restrict
  have hJ : ∀ y, b y ≠ 0 → ∫⁻ x in S, ‖K (x - y) - K (x - c)‖ₑ ≤ B := by
    intro y hy
    have hyc : y - c ∈ cbox w 0 r := sub_mem_cbox_zero w (hsupp y hy)
    rw [← lintegral_indicator hSm]
    rw [← lintegral_add_right_eq_self _ c]
    have hpt : ∀ u, S.indicator (fun x => ‖K (x - y) - K (x - c)‖ₑ) (u + c) =
        (obox w 0 (2 * r))ᶜ.indicator (fun u => ‖K (u - (y - c)) - K u‖ₑ) u := by
      intro u
      have hmem : (u + c ∈ S) ↔ (u ∈ (obox w 0 (2 * r))ᶜ) := by
        simp only [hS, mem_compl_iff, mem_obox_add_iff]
      by_cases h : u ∈ (obox w 0 (2 * r))ᶜ
      · rw [indicator_of_mem (hmem.2 h), indicator_of_mem h]
        congr 2 <;> abel_nf
      · rw [indicator_of_notMem (fun h' => h (hmem.1 h')), indicator_of_notMem h]
    simp_rw [hpt]
    rw [lintegral_indicator (measurableSet_obox w _ _).compl]
    exact hH (y - c) r hr hyc
  calc ∫⁻ x in S, ‖∫ y, K (x - y) * b y‖ₑ
      ≤ ∫⁻ x in S, ∫⁻ y, F x y := lintegral_mono fun x => h1 x
    _ = ∫⁻ y, ∫⁻ x in S, F x y := lintegral_lintegral_swap hFmS
    _ = ∫⁻ y, ‖b y‖ₑ * ∫⁻ x in S, ‖K (x - y) - K (x - c)‖ₑ := by
        refine lintegral_congr fun y => ?_
        simp only [hF]
        rw [lintegral_mul_const' _ _ enorm_ne_top, mul_comm]
    _ ≤ ∫⁻ y, ‖b y‖ₑ * B := by
        refine lintegral_mono fun y => ?_
        by_cases hy : b y = 0
        · simp [hy]
        · gcongr; exact hJ y hy
    _ = B * eLpNorm b 1 volume := by
        rw [lintegral_mul_const'' _ (hb.1.enorm), eLpNorm_one_eq_lintegral_enorm, mul_comm]
theorem weakType_one (hn : 0 < n) (hw : ∀ i, 0 < w i) :
    ∃ C : ℝ≥0, ∀ (K : EuclideanSpace ℝ (Fin n) → ℂ), MemLp K 2 volume → ∀ B₁ B₂ : ℝ≥0,
      (∀ y r, 0 < r → y ∈ cbox w 0 r →
        ∫⁻ x in (obox w 0 (2 * r))ᶜ, ‖K (x - y) - K x‖ₑ ≤ B₁) →
      (∀ g, MemLp g 2 volume →
        eLpNorm (fun x => ∫ y, K (x - y) * g y) 2 volume ≤ B₂ * eLpNorm g 2 volume) →
      ∀ f, MemLp f 1 volume → ∀ α : ℝ≥0, 0 < α →
        volume {x | (α : ℝ≥0∞) < ‖∫ y, K (x - y) * f y‖ₑ} ≤
          ((C * (1 + B₁ + B₂ ^ 2) : ℝ≥0) : ℝ≥0∞) / α * eLpNorm f 1 volume := by
  set Cn : ℝ≥0 := 2 ^ n * 2 ^ (∑ i, w i) with hCn
  set d : ℕ := ∑ i, w i with hd
  refine ⟨Cn + 4 + 4 * 2 ^ d, ?_⟩
  intro K hK B₁ B₂ hH hL2 f hf α hα
  have hf1 : Integrable f volume := memLp_one_iff_integrable.1 hf
  have hαr : (0 : ℝ) < α := by exact_mod_cast hα
  obtain ⟨ι, hι, c, r, b, hr, hbint, hb0, hsupp, hdisj, hBint, hgb, hg1, hsumb, hball⟩ :=
    good_bad w hn hw f hf1 α hαr
  have ha0 : (α : ℝ≥0∞) ≠ 0 := by simp [hα.ne']
  have hatop : (α : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have hNtop : eLpNorm f 1 volume ≠ ⊤ := hf.2.ne
  have hgi : Integrable (fun x => f x - ∑' k, b k x) volume := hf1.sub hBint
  have rpow2 : ∀ z : ℝ≥0∞, z ^ (2 : ℝ) = z ^ 2 := fun z => by
    rw [← ENNReal.rpow_natCast]; norm_num
  have ha2 : (α : ℝ≥0∞) / 2 ≠ 0 := (ENNReal.div_pos ha0 ENNReal.ofNat_ne_top).ne'
  have ha2' : (α : ℝ≥0∞) / 2 ≠ ⊤ := ENNReal.div_ne_top hatop two_ne_zero
  have hinv2 : ((α : ℝ≥0∞) / 2)⁻¹ = 2 * (α : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.inv_div (Or.inl ENNReal.ofNat_ne_top) (Or.inl two_ne_zero), div_eq_mul_inv]
  have hsplit : ∀ᵐ x, ‖∫ y, K (x - y) * f y‖ₑ ≤
      ‖∫ y, K (x - y) * (f y - ∑' k, b k y)‖ₑ + ‖∫ y, K (x - y) * ∑' k, b k y‖ₑ := by
    filter_upwards [DbarRegularity.ae_integrable_mul_sub_of_memLp_two_of_integrable hK hgi,
      DbarRegularity.ae_integrable_mul_sub_of_memLp_two_of_integrable hK hBint] with x h1 h2
    have : ∫ y, K (x - y) * f y =
        (∫ y, K (x - y) * (f y - ∑' k, b k y)) + ∫ y, K (x - y) * ∑' k, b k y := by
      rw [← integral_add h1 h2]; congr 1; funext y; ring
    rw [this]; exact enorm_add_le _ _
  set E : Set (EuclideanSpace ℝ (Fin n)) := ⋃ k, obox w (c k) (2 * r k) with hE
  have hEm : MeasurableSet E := MeasurableSet.iUnion fun k => measurableSet_obox w _ _
  have hincl : ({x | (α : ℝ≥0∞) < ‖∫ y, K (x - y) * f y‖ₑ} : Set (EuclideanSpace ℝ (Fin n)))
      ≤ᵐ[volume] (({x | (α : ℝ≥0∞) / 2 < ‖∫ y, K (x - y) * (f y - ∑' k, b k y)‖ₑ} ∪ E) ∪
        ({x | (α : ℝ≥0∞) / 2 < ‖∫ y, K (x - y) * ∑' k, b k y‖ₑ} ∩ Eᶜ) :
          Set (EuclideanSpace ℝ (Fin n))) := by
    filter_upwards [hsplit] with x hx hxa
    have hxa' : (α : ℝ≥0∞) < ‖∫ y, K (x - y) * f y‖ₑ := hxa
    show x ∈ (_ : Set (EuclideanSpace ℝ (Fin n)))
    by_contra hcon
    simp only [mem_union, mem_inter_iff, mem_compl_iff, mem_setOf_eq, not_or, not_and,
      not_lt] at hcon
    have h3 := hx.trans (add_le_add hcon.1.1 (not_lt.1 fun h => hcon.2 h hcon.1.2))
    rw [ENNReal.add_halves] at h3
    exact absurd hxa' (not_lt.2 h3)
  have hgM : ∀ᵐ x, ‖f x - ∑' k, b k x‖ₑ ≤ 2 ^ d * (α : ℝ≥0∞) := by
    filter_upwards [hgb] with x hx
    rw [← ofReal_norm_eq_enorm]
    calc ENNReal.ofReal ‖f x - ∑' k, b k x‖ ≤ ENNReal.ofReal (2 ^ d * α) :=
          ENNReal.ofReal_le_ofReal hx
      _ = 2 ^ d * (α : ℝ≥0∞) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
            ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]
  have hg2 : ∫⁻ x, ‖f x - ∑' k, b k x‖ₑ ^ 2 ≤ 2 ^ d * (α : ℝ≥0∞) * eLpNorm f 1 volume := by
    calc ∫⁻ x, ‖f x - ∑' k, b k x‖ₑ ^ 2
        ≤ ∫⁻ x, 2 ^ d * (α : ℝ≥0∞) * ‖f x - ∑' k, b k x‖ₑ :=
          lintegral_mono_ae (hgM.mono fun x hx => by rw [pow_two]; exact mul_le_mul' hx le_rfl)
      _ = 2 ^ d * (α : ℝ≥0∞) * ∫⁻ x, ‖f x - ∑' k, b k x‖ₑ :=
          lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
            hatop)
      _ ≤ 2 ^ d * (α : ℝ≥0∞) * eLpNorm f 1 volume := by
          gcongr; rw [← eLpNorm_one_eq_lintegral_enorm]; exact hg1
  have hg2' : eLpNorm (fun x => f x - ∑' k, b k x) 2 volume ^ 2 =
      ∫⁻ x, ‖f x - ∑' k, b k x‖ₑ ^ 2 := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, rpow2]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have hgL2 : MemLp (fun x => f x - ∑' k, b k x) 2 volume := by
    refine ⟨hgi.1, ?_⟩
    have h1 : eLpNorm (fun x => f x - ∑' k, b k x) 2 volume ^ 2 < ⊤ := by
      rw [hg2']
      exact hg2.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top
        (ENNReal.pow_lt_top ENNReal.ofNat_lt_top) hatop.lt_top) hNtop.lt_top)
    by_contra h
    rw [not_lt, top_le_iff] at h
    rw [h] at h1; simp at h1
  have hI : volume {x | (α : ℝ≥0∞) / 2 < ‖∫ y, K (x - y) * (f y - ∑' k, b k y)‖ₑ} ≤
      4 * 2 ^ d * (B₂ : ℝ≥0∞) ^ 2 * (α : ℝ≥0∞)⁻¹ * eLpNorm f 1 volume := by
    have hTgm : AEStronglyMeasurable (fun x => ∫ y, K (x - y) * (f y - ∑' k, b k y)) volume :=
      DbarRegularity.aestronglyMeasurable_integral_mul_sub K _ hK.1 hgi.1
    have cheb := meas_ge_le_mul_pow_eLpNorm_enorm volume (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)
      hTgm ha2 (fun h => (ha2' h).elim)
    simp only [ENNReal.toReal_ofNat, rpow2] at cheb
    calc volume {x | (α : ℝ≥0∞) / 2 < ‖∫ y, K (x - y) * (f y - ∑' k, b k y)‖ₑ}
        ≤ volume {x | (α : ℝ≥0∞) / 2 ≤ ‖∫ y, K (x - y) * (f y - ∑' k, b k y)‖ₑ} :=
          measure_mono (setOf_subset_setOf.2 fun x hx => le_of_lt hx)
      _ ≤ ((α : ℝ≥0∞) / 2)⁻¹ ^ 2 *
            eLpNorm (fun x => ∫ y, K (x - y) * (f y - ∑' k, b k y)) 2 volume ^ 2 := cheb
      _ ≤ ((α : ℝ≥0∞) / 2)⁻¹ ^ 2 *
            ((B₂ : ℝ≥0∞) * eLpNorm (fun x => f x - ∑' k, b k x) 2 volume) ^ 2 := by
          gcongr; exact hL2 _ hgL2
      _ = ((α : ℝ≥0∞) / 2)⁻¹ ^ 2 * (B₂ : ℝ≥0∞) ^ 2 *
            eLpNorm (fun x => f x - ∑' k, b k x) 2 volume ^ 2 := by ring
      _ ≤ ((α : ℝ≥0∞) / 2)⁻¹ ^ 2 * (B₂ : ℝ≥0∞) ^ 2 *
            (2 ^ d * (α : ℝ≥0∞) * eLpNorm f 1 volume) := by
          gcongr; rw [hg2']; exact hg2
      _ = 4 * 2 ^ d * (B₂ : ℝ≥0∞) ^ 2 * (α : ℝ≥0∞)⁻¹ * eLpNorm f 1 volume *
            ((α : ℝ≥0∞)⁻¹ * α) := by rw [hinv2]; ring
      _ = 4 * 2 ^ d * (B₂ : ℝ≥0∞) ^ 2 * (α : ℝ≥0∞)⁻¹ * eLpNorm f 1 volume := by
          rw [ENNReal.inv_mul_cancel ha0 hatop, mul_one]
  have hII : volume E ≤ (Cn : ℝ≥0∞) * (α : ℝ≥0∞)⁻¹ * eLpNorm f 1 volume := by
    calc volume E ≤ ∑' k, volume (obox w (c k) (2 * r k)) := measure_iUnion_le _
      _ ≤ (Cn : ℝ≥0∞) / ENNReal.ofReal α * eLpNorm f 1 volume := by
          simpa [hCn] using hball
      _ = (Cn : ℝ≥0∞) * (α : ℝ≥0∞)⁻¹ * eLpNorm f 1 volume := by
          rw [ENNReal.ofReal_coe_nnreal, div_eq_mul_inv]
  have hTb : ∫⁻ x in Eᶜ, ‖∫ y, K (x - y) * ∑' k, b k y‖ₑ ≤
      (B₁ : ℝ≥0∞) * (2 * eLpNorm f 1 volume) := by
    calc ∫⁻ x in Eᶜ, ‖∫ y, K (x - y) * ∑' k, b k y‖ₑ
        ≤ ∫⁻ x in Eᶜ, ∑' k, ‖∫ y, K (x - y) * b k y‖ₑ :=
          lintegral_mono_ae (ae_restrict_of_ae
            (DbarRegularity.ae_enorm_integral_mul_tsum_le hK b hbint hdisj hBint))
      _ = ∑' k, ∫⁻ x in Eᶜ, ‖∫ y, K (x - y) * b k y‖ₑ :=
          lintegral_tsum fun k =>
            (DbarRegularity.aestronglyMeasurable_integral_mul_sub K (b k) hK.1 (hbint k).1).enorm.restrict
      _ ≤ ∑' k, ∫⁻ x in (obox w (c k) (2 * r k))ᶜ, ‖∫ y, K (x - y) * b k y‖ₑ :=
          ENNReal.tsum_le_tsum fun k => lintegral_mono_set
            (compl_subset_compl.2 (subset_iUnion (fun k => obox w (c k) (2 * r k)) k))
      _ ≤ ∑' k, (B₁ : ℝ≥0∞) * eLpNorm (b k) 1 volume := ENNReal.tsum_le_tsum fun k =>
          lintegral_compl_obox_le w K hK.1 (B₁ : ℝ≥0∞) hH (b k) (hbint k) (hb0 k) (c k)
            (r k) (hr k) (hsupp k)
      _ = (B₁ : ℝ≥0∞) * ∑' k, eLpNorm (b k) 1 volume := ENNReal.tsum_mul_left
      _ ≤ (B₁ : ℝ≥0∞) * (2 * eLpNorm f 1 volume) := by gcongr
  have hIII : volume ({x | (α : ℝ≥0∞) / 2 < ‖∫ y, K (x - y) * ∑' k, b k y‖ₑ} ∩ Eᶜ) ≤
      4 * (B₁ : ℝ≥0∞) * (α : ℝ≥0∞)⁻¹ * eLpNorm f 1 volume := by
    rw [← Measure.restrict_apply' hEm.compl]
    calc volume.restrict Eᶜ {x | (α : ℝ≥0∞) / 2 < ‖∫ y, K (x - y) * ∑' k, b k y‖ₑ}
        ≤ volume.restrict Eᶜ {x | (α : ℝ≥0∞) / 2 ≤ ‖∫ y, K (x - y) * ∑' k, b k y‖ₑ} :=
          measure_mono (setOf_subset_setOf.2 fun x hx => le_of_lt hx)
      _ ≤ (∫⁻ x in Eᶜ, ‖∫ y, K (x - y) * ∑' k, b k y‖ₑ) / ((α : ℝ≥0∞) / 2) :=
          meas_ge_le_lintegral_div
            (DbarRegularity.aestronglyMeasurable_integral_mul_sub K _ hK.1 hBint.1).enorm.restrict ha2 ha2'
      _ ≤ (B₁ : ℝ≥0∞) * (2 * eLpNorm f 1 volume) / ((α : ℝ≥0∞) / 2) := by gcongr
      _ = 4 * (B₁ : ℝ≥0∞) * (α : ℝ≥0∞)⁻¹ * eLpNorm f 1 volume := by
          rw [div_eq_mul_inv, hinv2]; ring
  have key : (4 * 2 ^ d * B₂ ^ 2 + Cn + 4 * B₁ : ℝ≥0) ≤
      (Cn + 4 + 4 * 2 ^ d) * (1 + B₁ + B₂ ^ 2) := by
    rw [← NNReal.coe_le_coe]; push_cast
    have hc : (0 : ℝ) ≤ Cn := NNReal.coe_nonneg _
    have hx : (0 : ℝ) ≤ B₁ := NNReal.coe_nonneg _
    have hy : (0 : ℝ) ≤ (B₂ : ℝ) ^ 2 := sq_nonneg _
    have ht : (0 : ℝ) ≤ 2 ^ d := by positivity
    nlinarith [mul_nonneg hc hx, mul_nonneg hc hy, mul_nonneg ht hx, mul_nonneg ht hy]
  calc volume {x | (α : ℝ≥0∞) < ‖∫ y, K (x - y) * f y‖ₑ}
      ≤ volume (({x | (α : ℝ≥0∞) / 2 < ‖∫ y, K (x - y) * (f y - ∑' k, b k y)‖ₑ} ∪ E) ∪
          ({x | (α : ℝ≥0∞) / 2 < ‖∫ y, K (x - y) * ∑' k, b k y‖ₑ} ∩ Eᶜ)) :=
        measure_mono_ae hincl
    _ ≤ volume {x | (α : ℝ≥0∞) / 2 < ‖∫ y, K (x - y) * (f y - ∑' k, b k y)‖ₑ} + volume E +
          volume ({x | (α : ℝ≥0∞) / 2 < ‖∫ y, K (x - y) * ∑' k, b k y‖ₑ} ∩ Eᶜ) :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ 4 * 2 ^ d * (B₂ : ℝ≥0∞) ^ 2 * (α : ℝ≥0∞)⁻¹ * eLpNorm f 1 volume +
          (Cn : ℝ≥0∞) * (α : ℝ≥0∞)⁻¹ * eLpNorm f 1 volume +
          4 * (B₁ : ℝ≥0∞) * (α : ℝ≥0∞)⁻¹ * eLpNorm f 1 volume := by gcongr
    _ = ((4 * 2 ^ d * B₂ ^ 2 + Cn + 4 * B₁ : ℝ≥0) : ℝ≥0∞) * (α : ℝ≥0∞)⁻¹ *
          eLpNorm f 1 volume := by
        push_cast; ring
    _ ≤ (((Cn + 4 + 4 * 2 ^ d) * (1 + B₁ + B₂ ^ 2) : ℝ≥0) : ℝ≥0∞) / α *
          eLpNorm f 1 volume := by
        rw [div_eq_mul_inv]; gcongr
        all_goals exact_mod_cast key
end ParabolicCZ
end
section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace ParabolicCZ
variable {n : ℕ} (w : Fin n → ℕ)
theorem lp_lt_two (hn : 0 < n) (hw : ∀ i, 0 < w i) (p : ℝ≥0∞)
    (hp : 1 < p) (hp2 : p < 2) (B₁ B₂ : ℝ≥0) :
    ∃ A : ℝ≥0, ∀ K : EuclideanSpace ℝ (Fin n) → ℂ, MemLp K 2 volume →
      (∀ y r, 0 < r → y ∈ cbox w 0 r →
        ∫⁻ x in (obox w 0 (2 * r))ᶜ, ‖K (x - y) - K x‖ₑ ≤ B₁) →
      (∀ g, MemLp g 2 volume →
        eLpNorm (fun x => ∫ y, K (x - y) * g y) 2 volume ≤ B₂ * eLpNorm g 2 volume) →
      ∀ f, MemLp f p volume →
        eLpNorm (fun x => ∫ y, K (x - y) * f y) p volume ≤ A * eLpNorm f p volume := by
  obtain ⟨C, hC⟩ := weakType_one w hn hw
  obtain ⟨A, hA⟩ := DbarRegularity.marcinkiewicz_interpolation 2 p (by norm_num) hp hp2
    (C * (1 + B₁ + B₂ ^ 2)) B₂
  refine ⟨A, fun K hK hH hL2 f hf => ?_⟩
  have hint : ∀ f : EuclideanSpace ℝ (Fin n) → ℂ,
      (∃ f₁ f₂, MemLp f₁ 1 volume ∧ MemLp f₂ 2 volume ∧ f = f₁ + f₂) →
      ∀ᵐ x, Integrable (fun y => K (x - y) * f y) volume := by
    rintro f ⟨f₁, f₂, h1, h2, rfl⟩
    filter_upwards [DbarRegularity.ae_integrable_mul_sub_of_memLp_two_of_integrable hK
      (memLp_one_iff_integrable.1 h1)] with x hx
    refine (hx.add (DbarRegularity.integrable_mul_sub_of_memLp_two hK h2 x)).congr
      (ae_of_all _ fun y => ?_)
    simp only [Pi.add_apply]; ring
  refine hA n (fun f x => ∫ y, K (x - y) * f y) ?_ ?_
    (fun f hf α hα => hC K hK B₁ B₂ hH hL2 f hf α hα) ?_ (fun h => absurd h (by norm_num)) f hf
  · rintro f ⟨f₁, f₂, h1, h2, rfl⟩
    exact DbarRegularity.aestronglyMeasurable_integral_mul_sub K _ hK.1 (h1.1.add h2.1)
  · intro f g hf hg
    filter_upwards [hint f hf, hint g hg] with x h1 h2
    simp only [Pi.add_apply, mul_add]
    rw [integral_add h1 h2]
    exact norm_add_le _ _
  · intro _ f hf α hα
    have hα0 : (α : ℝ≥0∞) ≠ 0 := by simpa using hα.ne'
    have cheb := meas_ge_le_mul_pow_eLpNorm_enorm volume (p := (2 : ℝ≥0∞)) (by norm_num)
      (by norm_num) (DbarRegularity.aestronglyMeasurable_integral_mul_sub K f hK.1 hf.1) hα0
      (fun h => absurd h ENNReal.coe_ne_top)
    simp only [ENNReal.toReal_ofNat] at cheb ⊢
    calc volume {x | (α : ℝ≥0∞) < ‖∫ y, K (x - y) * f y‖ₑ}
        ≤ volume {x | (α : ℝ≥0∞) ≤ ‖∫ y, K (x - y) * f y‖ₑ} :=
          measure_mono (setOf_subset_setOf.2 fun x hx => le_of_lt hx)
      _ ≤ (α : ℝ≥0∞)⁻¹ ^ (2 : ℝ) *
            eLpNorm (fun x => ∫ y, K (x - y) * f y) 2 volume ^ (2 : ℝ) := cheb
      _ ≤ (α : ℝ≥0∞)⁻¹ ^ (2 : ℝ) * ((B₂ : ℝ≥0∞) * eLpNorm f 2 volume) ^ (2 : ℝ) := by
          gcongr; exact hL2 f hf
      _ = ((B₂ : ℝ≥0∞) / α * eLpNorm f 2 volume) ^ (2 : ℝ) := by
          rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
          congr 1; rw [div_eq_mul_inv]; ring
theorem lp_bound (hn : 0 < n) (hw : ∀ i, 0 < w i) (p : ℝ) (hp : 1 < p)
    (B₁ B₂ : ℝ≥0) :
    ∃ A : ℝ≥0, ∀ K : EuclideanSpace ℝ (Fin n) → ℂ, MemLp K 2 volume →
      (∀ y r, 0 < r → y ∈ cbox w 0 r →
        ∫⁻ x in (obox w 0 (2 * r))ᶜ, ‖K (x - y) - K x‖ₑ ≤ B₁) →
      (∀ g, MemLp g 2 volume →
        eLpNorm (fun x => ∫ y, K (x - y) * g y) 2 volume ≤ B₂ * eLpNorm g 2 volume) →
      ∀ f, Integrable f volume → MemLp f (ENNReal.ofReal p) volume →
        eLpNorm (fun x => ∫ y, K (x - y) * f y) (ENNReal.ofReal p) volume ≤
          A * eLpNorm f (ENNReal.ofReal p) volume := by
  have hrefl : ∀ K : EuclideanSpace ℝ (Fin n) → ℂ, MemLp K 2 volume →
      (∀ y r, 0 < r → y ∈ cbox w 0 r →
        ∫⁻ x in (obox w 0 (2 * r))ᶜ, ‖K (x - y) - K x‖ₑ ≤ B₁) →
      (∀ g, MemLp g 2 volume →
        eLpNorm (fun x => ∫ y, K (x - y) * g y) 2 volume ≤ B₂ * eLpNorm g 2 volume) →
      MemLp (fun z => K (-z)) 2 volume ∧
      (∀ y r, 0 < r → y ∈ cbox w 0 r →
        ∫⁻ x in (obox w 0 (2 * r))ᶜ, ‖K (-(x - y)) - K (-x)‖ₑ ≤ B₁) ∧
      (∀ g, MemLp g 2 volume →
        eLpNorm (fun x => ∫ y, K (-(x - y)) * g y) 2 volume ≤ B₂ * eLpNorm g 2 volume) := by
    intro K hK hH hL2
    refine ⟨hK.comp_measurePreserving (Measure.measurePreserving_neg volume), ?_, ?_⟩
    · intro y r hr hy
      have hy' : -y ∈ cbox w 0 r := fun i => by simpa [abs_neg] using hy i
      have h := hH (-y) r hr hy'
      have hS : MeasurableSet (obox w (0 : EuclideanSpace ℝ (Fin n)) (2 * r))ᶜ :=
        (measurableSet_obox w _ _).compl
      rw [← lintegral_indicator hS] at h ⊢
      rw [← lintegral_neg_eq_self]
      refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) h
      have hmem : (-x ∈ (obox w (0 : EuclideanSpace ℝ (Fin n)) (2 * r))ᶜ) ↔
          (x ∈ (obox w (0 : EuclideanSpace ℝ (Fin n)) (2 * r))ᶜ) := by
        simp [obox, abs_neg]
      by_cases hx : x ∈ (obox w (0 : EuclideanSpace ℝ (Fin n)) (2 * r))ᶜ
      · rw [indicator_of_mem (hmem.2 hx), indicator_of_mem hx,
          show -(-x - y) = x - -y by abel, neg_neg]
      · rw [indicator_of_notMem (fun h' => hx (hmem.1 h')), indicator_of_notMem hx]
    · intro g hg
      have hg' : MemLp (fun y => g (-y)) 2 volume :=
        hg.comp_measurePreserving (Measure.measurePreserving_neg volume)
      have hu := DbarRegularity.aestronglyMeasurable_integral_mul_sub K _ hK.1 hg'.1
      have heq : (fun x => ∫ y, K (-(x - y)) * g y) =
          fun x => (fun x => ∫ y, K (x - y) * g (-y)) (-x) := by
        funext x
        simp only
        rw [← integral_neg_eq_self]
        congr 1; funext y
        rw [show -(x - -y) = -x - y by abel]
      rw [heq]
      calc eLpNorm (fun x => (fun x => ∫ y, K (x - y) * g (-y)) (-x)) 2 volume
          = eLpNorm (fun x => ∫ y, K (x - y) * g (-y)) 2 volume :=
            eLpNorm_comp_measurePreserving hu (Measure.measurePreserving_neg volume)
        _ ≤ B₂ * eLpNorm (fun y => g (-y)) 2 volume := hL2 _ hg'
        _ = B₂ * eLpNorm g 2 volume := by
            rw [show (fun y => g (-y)) = g ∘ Neg.neg from rfl,
              eLpNorm_comp_measurePreserving hg.1 (Measure.measurePreserving_neg volume)]
  rcases lt_trichotomy p 2 with hp2 | rfl | hp2
  · obtain ⟨A, hA⟩ := lp_lt_two w hn hw (ENNReal.ofReal p)
      (ENNReal.one_lt_ofReal.2 hp)
      (by rw [← ENNReal.ofReal_ofNat 2]; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hp2)
      B₁ B₂
    exact ⟨A, fun K hK hH hL2 f _ hf => hA K hK hH hL2 f hf⟩
  · refine ⟨B₂, fun K hK hH hL2 f _ hf => ?_⟩
    rw [ENNReal.ofReal_ofNat] at hf ⊢
    exact hL2 f hf
  · set q := p / (p - 1) with hq
    have hq1 : 1 < q := by rw [hq, lt_div_iff₀ (by linarith)]; linarith
    have hq2 : q < 2 := by rw [hq, div_lt_iff₀ (by linarith)]; linarith
    obtain ⟨A, hA⟩ := lp_lt_two w hn hw (ENNReal.ofReal q)
      (ENNReal.one_lt_ofReal.2 hq1)
      (by rw [← ENNReal.ofReal_ofNat 2]; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hq2)
      B₁ B₂
    refine ⟨A, fun K hK hH hL2 f hf1 hf => ?_⟩
    obtain ⟨hK', hH', hL2'⟩ := hrefl K hK hH hL2
    have hpq : q.HolderConjugate p := (Real.HolderConjugate.conjExponent hp).symm
    refine DbarRegularity.eLpNorm_le_of_forall_enorm_integral_mul_le
      (DbarRegularity.aestronglyMeasurable_integral_mul_sub K f hK.1 hf1.1) hp hq _ ?_
    intro g hg
    have hg2 : MemLp g 2 volume := hg 2 (by norm_num)
    have hgq : MemLp g (ENNReal.ofReal q) volume :=
      hg _ (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq1.le)
    set v : EuclideanSpace ℝ (Fin n) → ℂ := fun y => ∫ x, K (-(y - x)) * g x with hv
    have hT : ∫ x, (∫ y, K (x - y) * f y) * g x = ∫ y, v y * f y := by
      rw [DbarRegularity.integral_integral_mul_sub_mul_comm hK hf1 hg2]
      congr 1; funext y; simp only [hv, neg_sub]
    have hvq : eLpNorm v (ENNReal.ofReal q) volume ≤ A * eLpNorm g (ENNReal.ofReal q) volume :=
      hA (fun z => K (-z)) hK' hH' hL2' g hgq
    have hvm : AEStronglyMeasurable v volume :=
      DbarRegularity.aestronglyMeasurable_integral_mul_sub (fun z => K (-z)) g hK'.1 hg2.1
    have hq0 : ENNReal.ofReal q ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]; linarith
    have hp0 : ENNReal.ofReal p ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]; linarith
    have holder : ∫⁻ y, ‖v y‖ₑ * ‖f y‖ₑ ≤
        eLpNorm v (ENNReal.ofReal q) volume * eLpNorm f (ENNReal.ofReal p) volume := by
      have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hvm.enorm hf.1.enorm
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 ENNReal.ofReal_ne_top,
        eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
      simpa only [Pi.mul_apply] using h
    calc ‖∫ x, (∫ y, K (x - y) * f y) * g x‖ₑ = ‖∫ y, v y * f y‖ₑ := by rw [hT]
      _ ≤ ∫⁻ y, ‖v y‖ₑ * ‖f y‖ₑ :=
          (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (by simp only [enorm_mul]))
      _ ≤ eLpNorm v (ENNReal.ofReal q) volume * eLpNorm f (ENNReal.ofReal p) volume := holder
      _ ≤ (A * eLpNorm g (ENNReal.ofReal q) volume) * eLpNorm f (ENNReal.ofReal p) volume := by
          gcongr
      _ = (A * eLpNorm f (ENNReal.ofReal p) volume) * eLpNorm g (ENNReal.ofReal q) volume := by
          ring
end ParabolicCZ
end
section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Real FourierTransform
open scoped RealInnerProductSpace NNReal ENNReal
namespace ParabolicCZ
variable {d : ℕ} (a b : Fin d)
lemma kH_hormander : ∃ B₁ : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ lam : ℝ, 0 ≤ lam →
    ∀ y r, 0 < r → y ∈ cbox (wt d) 0 r →
      ∫⁻ x in (obox (wt d) 0 (2 * r))ᶜ,
        ‖((kH a b ε lam (x - y) : ℝ) : ℂ) - ((kH a b ε lam x : ℝ) : ℂ)‖ₑ ≤ B₁ := by
  obtain ⟨A, hA, hS⟩ := kH_shell a b (d := d)
  refine ⟨(A * 2 ^ (d + 1) * 2 ^ (∑ i, wt d i)).toNNReal, fun ε hε lam hlam => ?_⟩
  exact hormander_of_shell (wt d) (wt_pos d) (fun z => ((kH a b ε lam z : ℝ) : ℂ)) A hA
    (hS ε hε lam hlam)
lemma kH_l2 {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam) (g : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
    (hg : MemLp g 2 volume) :
    eLpNorm (fun x => ∫ y, ((kH a b ε lam (x - y) : ℝ) : ℂ) * g y) 2 volume ≤
      ((2 * (2 * π) ^ ((d : ℝ) / 2)).toNNReal : ℝ≥0∞) * eLpNorm g 2 volume := by
  have hK := memLp_kH a b hε hlam
  have hK1 : Integrable (fun z : EuclideanSpace ℝ (Fin (d + 1)) => ((kH a b ε lam z : ℝ) : ℂ)) :=
    (integrable_kH a b hε hlam).ofReal
  have hae := DbarRegularity.fourierTransformL2_ae_eq_fourier _ hK1 hK
  have hB : ∀ᵐ ξ, ‖Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin (d + 1))) ℂ (hK.toLp _) ξ‖ ≤
      2 * (2 * π) ^ ((d : ℝ) / 2) := by
    filter_upwards [hae] with ξ hξ
    rw [hξ]; exact norm_fourier_kH_le a b hε hlam ξ
  exact (DbarRegularity.convolution_l2_bound _ hK _ hB g hg).2
theorem kH_lp (p : ℝ) (hp : 1 < p) : ∃ A : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ lam : ℝ, 0 < lam →
    ∀ f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ, Integrable f → MemLp f (ENNReal.ofReal p) volume →
      eLpNorm (fun x => ∫ y, ((kH a b ε lam (x - y) : ℝ) : ℂ) * f y) (ENNReal.ofReal p) volume ≤
        A * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨B₁, hB₁⟩ := kH_hormander a b (d := d)
  obtain ⟨A, hA⟩ := lp_bound (wt d) (Nat.succ_pos d) (wt_pos d) p hp B₁ (2 * (2 * π) ^ ((d : ℝ) / 2)).toNNReal
  refine ⟨A, fun ε hε lam hlam => ?_⟩
  have h1 := hB₁ ε hε lam hlam.le
  have h2 := fun g hg => kH_l2 (d := d) a b hε hlam g hg
  have h0 := memLp_kH (d := d) a b hε hlam
  exact hA (fun z => ((kH a b ε lam z : ℝ) : ℂ)) h0 h1 h2
end ParabolicCZ
end
section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Real FourierTransform
open scoped RealInnerProductSpace NNReal ENNReal ContDiff
namespace ParabolicCZ
section IBP
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
lemma hasFDerivAt_gaussShift (c : ℝ) (x y : V) :
    HasFDerivAt (fun y : V => exp (-c * ‖x - y‖ ^ 2))
      ((exp (-c * ‖x - y‖ ^ 2) • ((-c) • (2 • innerSL ℝ (x - y)))).comp (-ContinuousLinearMap.id ℝ V)) y := by
  have h1 : HasFDerivAt (fun y : V => x - y) (-ContinuousLinearMap.id ℝ V) y := by
    simpa using (hasFDerivAt_id y).const_sub x
  exact (hasFDerivAt_e c (x - y)).comp y h1
lemma gaussShift_deriv_apply (c : ℝ) (x y v : V) :
    ((exp (-c * ‖x - y‖ ^ 2) • ((-c) • (2 • innerSL ℝ (x - y)))).comp (-ContinuousLinearMap.id ℝ V)) v =
      2 * c * exp (-c * ‖x - y‖ ^ 2) * ⟪x - y, v⟫ := by
  simp [innerSL_apply_apply, inner_sub_left]; ring
lemma hasFDerivAt_r (c : ℝ) (x v y : V) :
    ∃ D : V →L[ℝ] ℝ, HasFDerivAt (fun y : V => 2 * c * exp (-c * ‖x - y‖ ^ 2) * ⟪x - y, v⟫) D y ∧
      ∀ u, D u = exp (-c * ‖x - y‖ ^ 2) * (4 * c ^ 2 * ⟪x - y, u⟫ * ⟪x - y, v⟫ - 2 * c * ⟪u, v⟫) := by
  have hE := hasFDerivAt_gaussShift c x y
  have hi : HasFDerivAt (fun y : V => ⟪x - y, v⟫) (-(innerSL ℝ v)) y := by
    have : (fun y : V => ⟪x - y, v⟫) = fun y => ⟪v, x⟫ - innerSL ℝ v y := by
      funext y; simp [inner_sub_left, real_inner_comm]
    rw [this]; exact (innerSL ℝ v).hasFDerivAt.const_sub _
  refine ⟨_, ((hE.const_mul (2 * c)).mul hi), fun u => ?_⟩
  simp [innerSL_apply_apply, real_inner_comm, inner_sub_left, inner_sub_right]
  ring
lemma ibp_gauss (c : ℝ) (x : V) (φ : V → ℝ) (hφ : ContDiff ℝ 2 φ) (hs : HasCompactSupport φ) (u v : V) :
    ∫ y, exp (-c * ‖x - y‖ ^ 2) * (4 * c ^ 2 * ⟪x - y, u⟫ * ⟪x - y, v⟫ - 2 * c * ⟪u, v⟫) * φ y =
      ∫ y, exp (-c * ‖x - y‖ ^ 2) * fderiv ℝ (fun y => fderiv ℝ φ y u) y v := by
  choose Dr hDr hDru using fun y => hasFDerivAt_r c x v y
  set r : V → ℝ := fun y => 2 * c * exp (-c * ‖x - y‖ ^ 2) * ⟪x - y, v⟫ with hr
  set E : V → ℝ := fun y => exp (-c * ‖x - y‖ ^ 2) with hE
  set ψ : V → ℝ := fun y => fderiv ℝ φ y u with hψ
  have hφd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hφ1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have hψc : ContDiff ℝ 1 ψ := by
    have : ContDiff ℝ 1 (fun y => (fderiv ℝ φ y) u) :=
      (ContinuousLinearMap.apply ℝ ℝ u).contDiff.comp hφ1
    exact this
  have hψd : Differentiable ℝ ψ := hψc.differentiable one_ne_zero
  have hψ' : Continuous (fun y => fderiv ℝ ψ y v) :=
    ((hψc.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hsψ : HasCompactSupport ψ := hs.fderiv_apply (𝕜 := ℝ) u
  have hsψ' : HasCompactSupport (fun y => fderiv ℝ ψ y v) := hsψ.fderiv_apply (𝕜 := ℝ) v
  have hEc : Continuous E := by simp only [hE]; fun_prop
  have hrc : Continuous r := by simp only [hr]; fun_prop
  have hφc : Continuous φ := hφ.continuous
  have hψcc : Continuous ψ := hψc.continuous
  have hDrc : Continuous (fun y => exp (-c * ‖x - y‖ ^ 2) *
      (4 * c ^ 2 * ⟪x - y, u⟫ * ⟪x - y, v⟫ - 2 * c * ⟪u, v⟫)) := by fun_prop
  have I1 := integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure V)) (B := ContinuousLinearMap.mul ℝ ℝ) (f := φ) (f' := fderiv ℝ φ)
    (g := r) (g' := Dr) (v := u)
    (by simp only [ContinuousLinearMap.mul_apply']
        exact (hψcc.mul hrc).integrable_of_hasCompactSupport (hsψ.mul_right))
    (by simp only [ContinuousLinearMap.mul_apply', hDru]
        exact (hφc.mul hDrc).integrable_of_hasCompactSupport hs.mul_right)
    (by simp only [ContinuousLinearMap.mul_apply']
        exact (hφc.mul hrc).integrable_of_hasCompactSupport hs.mul_right)
    (fun y _ => (hφd y).hasFDerivAt) (fun y _ => hDr y)
  have I2 := integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure V)) (B := ContinuousLinearMap.mul ℝ ℝ) (f := ψ) (f' := fderiv ℝ ψ)
    (g := E) (g' := fun y => (exp (-c * ‖x - y‖ ^ 2) • ((-c) • (2 • innerSL ℝ (x - y)))).comp
      (-ContinuousLinearMap.id ℝ V)) (v := v)
    (by simp only [ContinuousLinearMap.mul_apply']
        exact (hψ'.mul hEc).integrable_of_hasCompactSupport hsψ'.mul_right)
    (by simp only [ContinuousLinearMap.mul_apply', gaussShift_deriv_apply]
        exact (hψcc.mul (by fun_prop)).integrable_of_hasCompactSupport hsψ.mul_right)
    (by simp only [ContinuousLinearMap.mul_apply']
        exact (hψcc.mul hEc).integrable_of_hasCompactSupport hsψ.mul_right)
    (fun y _ => (hψd y).hasFDerivAt) (fun y _ => hasFDerivAt_gaussShift c x y)
  simp only [ContinuousLinearMap.mul_apply', hDru, gaussShift_deriv_apply] at I1 I2
  have e1 : ∫ y, exp (-c * ‖x - y‖ ^ 2) * (4 * c ^ 2 * ⟪x - y, u⟫ * ⟪x - y, v⟫ - 2 * c * ⟪u, v⟫) * φ y =
      ∫ y, φ y * (exp (-c * ‖x - y‖ ^ 2) * (4 * c ^ 2 * ⟪x - y, u⟫ * ⟪x - y, v⟫ - 2 * c * ⟪u, v⟫)) := by
    congr 1; funext y; ring
  have e2 : ∫ y, fderiv ℝ φ y u * r y = ∫ y, ψ y * (2 * c * exp (-c * ‖x - y‖ ^ 2) * ⟪x - y, v⟫) := rfl
  have e3 : ∫ y, exp (-c * ‖x - y‖ ^ 2) * fderiv ℝ (fun y => fderiv ℝ φ y u) y v =
      ∫ y, fderiv ℝ ψ y v * E y := by
    congr 1; funext y; simp only [hE, hψ]; ring
  rw [e1, I1, e2, I2, e3, neg_neg]
end IBP
variable {d : ℕ} (a b : Fin d)
lemma G_eq_gauss (s : ℝ) (hs : 0 < s) (ξ : EuclideanSpace ℝ (Fin d)) :
    G a b s ξ = s ^ (-(d : ℝ) / 2) * (exp (-(1 / (2 * s)) * ‖ξ‖ ^ 2) *
      (4 * (1 / (2 * s)) ^ 2 * ⟪ξ, EuclideanSpace.single a (1:ℝ)⟫ * ⟪ξ, EuclideanSpace.single b (1:ℝ)⟫ -
        2 * (1 / (2 * s)) * ⟪EuclideanSpace.single a (1:ℝ), EuclideanSpace.single b (1:ℝ)⟫)) := by
  unfold G
  rw [inner_single_eq, inner_single_eq, inner_single_eq]
  have hk : (EuclideanSpace.single a (1:ℝ) : EuclideanSpace ℝ (Fin d)) b = kd a b := by
    unfold kd; by_cases h : a = b <;> simp [h, EuclideanSpace.single_apply, eq_comm]
  rw [hk]
  have he : exp (-(‖ξ‖ ^ 2) / (2 * s)) = exp (-(1 / (2 * s)) * ‖ξ‖ ^ 2) := by congr 1; field_simp
  rw [he]; field_simp; ring
lemma conv_G (s : ℝ) (hs : 0 < s) (x : EuclideanSpace ℝ (Fin d)) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ : ContDiff ℝ 2 φ) (hsφ : HasCompactSupport φ) :
    ∫ y, G a b s (x - y) * φ y = s ^ (-(d : ℝ) / 2) * ∫ y, exp (-(1 / (2 * s)) * ‖x - y‖ ^ 2) *
      fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single a (1:ℝ))) y (EuclideanSpace.single b 1) := by
  rw [← ibp_gauss (1 / (2 * s)) x φ hφ hsφ _ _, ← integral_const_mul]
  congr 1; funext y
  rw [G_eq_gauss a b s hs]; ring
variable (d) in
noncomputable def emb (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.cons t (fun j => y j))
@[simp] lemma emb_zero (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) : emb d t y 0 = t := rfl
@[simp] lemma emb_succ (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) (j : Fin d) : emb d t y j.succ = y j := rfl
lemma sp_emb (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) : sp d (emb d t y) = y := by ext j; simp
lemma emb_sp (z : EuclideanSpace ℝ (Fin (d + 1))) : emb d (z 0) (sp d z) = z := by
  ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
lemma splitE_symm (p : ℝ × EuclideanSpace ℝ (Fin d)) : (splitE d).symm p = emb d p.1 p.2 := by
  apply (splitE d).injective
  rw [MeasurableEquiv.apply_symm_apply, splitE_apply, emb_zero, sp_emb]
lemma sub_emb (z : EuclideanSpace ℝ (Fin (d + 1))) (τ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    z - emb d τ ξ = emb d (z 0 - τ) (sp d z - ξ) := by
  ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
variable (d) in
noncomputable def embL : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => emb d 0 y
      map_add' := fun y y' => by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
      map_smul' := fun c y => by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp }
lemma emb_eq (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) : emb d t y = emb d t 0 + embL d y := by
  ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [embL]
lemma hasFDerivAt_emb (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (emb d t) (embL d) y := by
  have : emb d t = fun y => emb d t 0 + embL d y := funext (emb_eq t)
  rw [this]; exact (embL d).hasFDerivAt.const_add _
variable (d) in
noncomputable def D2f (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (w : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  fderiv ℝ (fun w => fderiv ℝ f w (embL d (EuclideanSpace.single a 1))) w
    (embL d (EuclideanSpace.single b 1))
lemma fderiv_comp_emb (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (hf : Differentiable ℝ f) (t : ℝ)
    (y v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y => f (emb d t y)) y v = fderiv ℝ f (emb d t y) (embL d v) := by
  have := ((hf (emb d t y)).hasFDerivAt.comp y (hasFDerivAt_emb t y)).fderiv
  rw [show (fun y => f (emb d t y)) = f ∘ emb d t from rfl, this]; rfl
lemma D2_comp_emb (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (hf : ContDiff ℝ 2 f) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y => fderiv ℝ (fun y => f (emb d t y)) y (EuclideanSpace.single a (1:ℝ))) y
      (EuclideanSpace.single b 1) = D2f d a b f (emb d t y) := by
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have e : (fun y => fderiv ℝ (fun y => f (emb d t y)) y (EuclideanSpace.single a (1:ℝ))) =
      (fun w => fderiv ℝ f w (embL d (EuclideanSpace.single a 1))) ∘ emb d t := by
    funext y; simp only [Function.comp]; exact fderiv_comp_emb f hfd t y _
  rw [e]
  have hh : Differentiable ℝ (fun w => fderiv ℝ f w (embL d (EuclideanSpace.single a 1))) := by
    have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
    exact ((ContinuousLinearMap.apply ℝ ℝ _).contDiff.comp h1).differentiable one_ne_zero
  have := ((hh (emb d t y)).hasFDerivAt.comp y (hasFDerivAt_emb t y)).fderiv
  rw [this]; rfl
lemma contDiff_comp_emb (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) {n : ℕ∞} (hf : ContDiff ℝ n f) (t : ℝ) :
    ContDiff ℝ n (fun y => f (emb d t y)) := by
  have : (fun y => f (emb d t y)) = fun y => f (emb d t 0 + embL d y) := funext fun y => by rw [emb_eq]
  rw [this]
  exact hf.comp (contDiff_const.add (embL d).contDiff)
lemma hasCompactSupport_comp_emb (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (hf : HasCompactSupport f)
    (t : ℝ) : HasCompactSupport (fun y => f (emb d t y)) := by
  have hc : Continuous (sp d) := by
    have : sp d = fun z => WithLp.toLp 2 (fun i : Fin d => z i.succ) := rfl
    rw [this]; fun_prop
  refine HasCompactSupport.intro (hf.image hc) (fun y hy => ?_)
  by_contra h
  apply hy
  refine ⟨emb d t y, subset_tsupport _ h, sp_emb t y⟩
noncomputable def Rint (ε lam : ℝ) (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (z : EuclideanSpace ℝ (Fin (d + 1))) (s : ℝ) : ℝ :=
  smoothTransition (s / ε - 1) * exp (-(lam * s)) * (s ^ (-(d : ℝ) / 2) *
    ∫ y, exp (-(1 / (2 * s)) * ‖sp d z - y‖ ^ 2) * D2f d a b f (emb d (z 0 + s) y))
lemma measurable_emb_fun (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (hf : Continuous f)
    (z : EuclideanSpace ℝ (Fin (d + 1))) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) => f (z - emb d p.1 p.2)) := by
  have : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) => emb d p.1 p.2) := by
    unfold emb
    refine (PiLp.continuous_toLp 2 _).comp ?_
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp; fun_prop
    · simp; fun_prop
  fun_prop
theorem conv_kH_eq {ε : ℝ} (hε : 0 < ε) (lam : ℝ) (hlam : 0 < lam) (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (hf : ContDiff ℝ 2 f) (hsf : HasCompactSupport f) (z : EuclideanSpace ℝ (Fin (d + 1))) :
    ∫ w, kH a b ε lam (z - w) * f w = ∫ s, Rint a b ε lam f z s := by
  obtain ⟨M, hM⟩ := hf.continuous.bounded_above_of_compact_support hsf
  have h1 : ∫ w, kH a b ε lam (z - w) * f w = ∫ w, kH a b ε lam w * f (z - w) := by
    rw [← integral_sub_left_eq_self (fun w => kH a b ε lam w * f (z - w)) volume z]
    simp
  set g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p => Phi a b ε lam p * f (z - emb d p.1 p.2) with hg
  have h2 : ∫ w, kH a b ε lam w * f (z - w) = ∫ p, g p ∂(volume.prod volume) := by
    rw [← (splitE_mp d).integral_comp' g]
    congr 1; funext w
    simp only [hg, splitE_apply, kH_eq_Phi a b ε lam w, emb_sp]
  have hgi : Integrable g (volume.prod volume) := by
    refine Integrable.mono' ((integrable_Phi a b hε hlam).norm.mul_const M) ?_
      (Eventually.of_forall fun p => ?_)
    · exact (measurable_Phi a b ε lam).aestronglyMeasurable.mul
        (measurable_emb_fun f hf.continuous z).aestronglyMeasurable
    · simp only [hg, norm_mul]
      exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
  rw [h1, h2, integral_prod g hgi]
  rw [← integral_neg_eq_self (fun s => Rint a b ε lam f z s) volume]
  congr 1; funext τ
  rcases le_or_gt (-τ) ε with h | h
  · simp only [hg, Phi]
    simp_rw [psi_eq_zero a b hε lam _ h, zero_mul, integral_zero]
    unfold Rint
    rw [Real.smoothTransition.zero_of_nonpos (by rw [sub_nonpos, div_le_one hε]; exact h)]
    simp
  · have hs : 0 < -τ := hε.trans h
    set φ : EuclideanSpace ℝ (Fin d) → ℝ := fun y => f (emb d (z 0 + -τ) y) with hφ
    have hφc : ContDiff ℝ 2 φ := contDiff_comp_emb f hf _
    have hφs : HasCompactSupport φ := hasCompactSupport_comp_emb f hsf _
    have e1 : ∀ ξ, g (τ, ξ) = (smoothTransition (-τ / ε - 1) * exp (-(lam * -τ))) *
        (G a b (-τ) ξ * φ (sp d z - ξ)) := by
      intro ξ
      simp only [hg, Phi, psi, hφ, sub_emb]
      ring_nf
    simp_rw [e1]
    rw [integral_const_mul]
    have e2 : ∫ ξ, G a b (-τ) ξ * φ (sp d z - ξ) = ∫ y, G a b (-τ) (sp d z - y) * φ y := by
      rw [← integral_sub_left_eq_self (fun y => G a b (-τ) (sp d z - y) * φ y) volume (sp d z)]
      simp
    rw [e2, conv_G a b (-τ) hs (sp d z) φ hφc hφs]
    unfold Rint
    congr 2
    congr 1; funext y
    rw [D2_comp_emb a b f hf]
end ParabolicCZ
end
section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Real
open scoped RealInnerProductSpace NNReal ENNReal ContDiff
namespace ParabolicCZ
variable {d : ℕ} (a b : Fin d)
lemma continuous_D2f (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (hf : ContDiff ℝ 2 f) :
    Continuous (D2f d a b f) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h2 : ContDiff ℝ 1 (fun w => fderiv ℝ f w (embL d (EuclideanSpace.single a 1))) :=
    (ContinuousLinearMap.apply ℝ ℝ (embL d (EuclideanSpace.single a 1))).contDiff.comp h1
  exact (h2.continuous_fderiv one_ne_zero).clm_apply continuous_const
lemma hasCompactSupport_D2f (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (hsf : HasCompactSupport f) :
    HasCompactSupport (D2f d a b f) :=
  (hsf.fderiv_apply (𝕜 := ℝ) _).fderiv_apply (𝕜 := ℝ) _
noncomputable def heatW (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (z : EuclideanSpace ℝ (Fin (d + 1)))
    (s : ℝ) : ℝ :=
  s ^ (-(d : ℝ) / 2) * ∫ y, exp (-(1 / (2 * s)) * ‖sp d z - y‖ ^ 2) * D2f d a b f (emb d (z 0 + s) y)
noncomputable def heatD2 (lam : ℝ) (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (z : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  ∫ s in Set.Ioi 0, exp (-(lam * s)) * heatW a b f z s
lemma integral_gauss_shift {c : ℝ} (hc : 0 < c) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y, exp (-c * ‖x - y‖ ^ 2) = (π / c) ^ ((d : ℝ) / 2) := by
  rw [integral_sub_left_eq_self (fun y => exp (-c * ‖y‖ ^ 2)) volume x, integral_gauss_eq hc]
lemma abs_heatW_le (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (M : ℝ) (hM : ∀ w, ‖D2f d a b f w‖ ≤ M)
    (z : EuclideanSpace ℝ (Fin (d + 1))) {s : ℝ} (hs : 0 < s) :
    |heatW a b f z s| ≤ (2 * π) ^ ((d : ℝ) / 2) * M := by
  have hc : (0:ℝ) < 1 / (2 * s) := by positivity
  have hint := (integrable_gauss (V := EuclideanSpace ℝ (Fin d)) hc)
  have hint' : Integrable (fun y : EuclideanSpace ℝ (Fin d) => exp (-(1 / (2 * s)) * ‖sp d z - y‖ ^ 2)) := by
    have := hint.comp_sub_left (sp d z); simpa using this
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  unfold heatW
  rw [abs_mul, abs_of_pos (rpow_pos_of_pos hs _)]
  have h1 : |∫ y, exp (-(1 / (2 * s)) * ‖sp d z - y‖ ^ 2) * D2f d a b f (emb d (z 0 + s) y)| ≤
      ∫ y, exp (-(1 / (2 * s)) * ‖sp d z - y‖ ^ 2) * M := by
    refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun _ => abs_nonneg _) (hint'.mul_const M) (Eventually.of_forall fun y => ?_))
    simp only
    rw [abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).symm.le.trans (hM _)) (exp_pos _).le
  rw [integral_mul_const, integral_gauss_shift hc] at h1
  have e : s ^ (-(d : ℝ) / 2) * (π / (1 / (2 * s))) ^ ((d : ℝ) / 2) = (2 * π) ^ ((d : ℝ) / 2) := by
    rw [show π / (1 / (2 * s)) = 2 * π * s by field_simp, mul_rpow (by positivity) hs.le, neg_div,
      rpow_neg hs.le]
    have := rpow_pos_of_pos hs ((d : ℝ) / 2)
    field_simp
  calc s ^ (-(d : ℝ) / 2) * |∫ y, exp (-(1 / (2 * s)) * ‖sp d z - y‖ ^ 2) * D2f d a b f (emb d (z 0 + s) y)|
      ≤ s ^ (-(d : ℝ) / 2) * ((π / (1 / (2 * s))) ^ ((d : ℝ) / 2) * M) := by
        gcongr
    _ = (2 * π) ^ ((d : ℝ) / 2) * M := by rw [← mul_assoc, e]
lemma continuous_emb2 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) => emb d p.1 p.2) := by
  unfold emb
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp; fun_prop
  · simp; fun_prop
lemma measurable_heatW (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (hf : ContDiff ℝ 2 f)
    (z : EuclideanSpace ℝ (Fin (d + 1))) : Measurable (heatW a b f z) := by
  have hD := continuous_D2f a b f hf
  have hF : StronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      exp (-(1 / (2 * p.1)) * ‖sp d z - p.2‖ ^ 2) * D2f d a b f (emb d (z 0 + p.1) p.2)) := by
    apply Measurable.stronglyMeasurable
    have h1 : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => D2f d a b f (emb d (z 0 + p.1) p.2)) :=
      (hD.comp (continuous_emb2.comp (by fun_prop : Continuous
        (fun p : ℝ × EuclideanSpace ℝ (Fin d) => (z 0 + p.1, p.2))))).measurable
    have h2 : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => exp (-(1 / (2 * p.1)) * ‖sp d z - p.2‖ ^ 2)) := by
      fun_prop
    exact h2.mul h1
  have := hF.integral_prod_right' (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
  unfold heatW
  exact (measurable_id.pow_const _).mul this.measurable
lemma Rint_eq_zero {ε : ℝ} (hε : 0 < ε) (lam : ℝ) (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (z : EuclideanSpace ℝ (Fin (d + 1))) {s : ℝ} (hs : s ≤ ε) : Rint a b ε lam f z s = 0 := by
  unfold Rint
  rw [smoothTransition.zero_of_nonpos (by rw [sub_nonpos, div_le_one hε]; exact hs)]; simp
lemma Rint_eq (ε lam : ℝ) (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (z : EuclideanSpace ℝ (Fin (d + 1)))
    (s : ℝ) : Rint a b ε lam f z s = smoothTransition (s / ε - 1) * (exp (-(lam * s)) * heatW a b f z s) := by
  unfold Rint heatW; ring
lemma tendsto_Rint {lam : ℝ} (hlam : 0 < lam) (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (hf : ContDiff ℝ 2 f) (hsf : HasCompactSupport f) (z : EuclideanSpace ℝ (Fin (d + 1))) :
    Tendsto (fun n : ℕ => ∫ s, Rint a b (1 / ((n : ℝ) + 1)) lam f z s) atTop (𝓝 (heatD2 a b lam f z)) := by
  obtain ⟨M, hM⟩ := (continuous_D2f a b f hf).bounded_above_of_compact_support (hasCompactSupport_D2f a b f hsf)
  have e : ∀ n : ℕ, ∫ s, Rint a b (1 / ((n : ℝ) + 1)) lam f z s =
      ∫ s in Set.Ioi 0, smoothTransition (s / (1 / ((n : ℝ) + 1)) - 1) * (exp (-(lam * s)) * heatW a b f z s) := by
    intro n
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioi 0)]
    · exact setIntegral_congr_fun measurableSet_Ioi (fun s _ => Rint_eq a b _ _ f z s)
    · intro s hs
      simp only [Set.mem_Ioi, not_lt] at hs
      exact Rint_eq_zero a b (by positivity) lam f z (hs.trans (by positivity))
  simp_rw [e]
  unfold heatD2
  have hmeas := measurable_heatW a b f hf z
  refine tendsto_integral_of_dominated_convergence (fun s => exp (-(lam * s)) * ((2 * π) ^ ((d : ℝ) / 2) * M))
    (fun n => ?_) ?_ (fun n => ?_) ?_
  · exact (((smoothTransition.continuous.measurable.comp ((measurable_id.div_const _).sub_const 1))).mul
      ((by fun_prop : Measurable (fun s : ℝ => exp (-(lam * s)))).mul hmeas)).aestronglyMeasurable
  · have := (exp_neg_integrableOn_Ioi 0 hlam).mul_const ((2 * π) ^ ((d : ℝ) / 2) * M)
    simpa [neg_mul] using this
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (smoothTransition.nonneg _), abs_of_pos (exp_pos _)]
    have h1 := abs_heatW_le a b f M hM z hs
    have h2 := smoothTransition.le_one (s / (1 / ((n : ℝ) + 1)) - 1)
    have h3 := smoothTransition.nonneg (s / (1 / ((n : ℝ) + 1)) - 1)
    have h4 := exp_pos (-(lam * s))
    calc smoothTransition (s / (1 / ((n : ℝ) + 1)) - 1) * (exp (-(lam * s)) * |heatW a b f z s|)
        ≤ 1 * (exp (-(lam * s)) * |heatW a b f z s|) := by gcongr
      _ ≤ exp (-(lam * s)) * ((2 * π) ^ ((d : ℝ) / 2) * M) := by rw [one_mul]; gcongr
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
    refine tendsto_const_nhds.congr' ?_
    have hs' : (0:ℝ) < s := hs
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / s)
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [smoothTransition.one_of_one_le, one_mul]
    have : (2 / s) < (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [div_lt_iff₀ hs'] at this
    rw [div_div_eq_mul_div, div_one]; linarith
end ParabolicCZ
end
section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Real
open scoped RealInnerProductSpace NNReal ENNReal ContDiff
namespace ParabolicCZ
variable {d : ℕ} (a b : Fin d)
lemma conv_ofReal (k f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    ∫ y, ((k (x - y) : ℝ) : ℂ) * ((f y : ℝ) : ℂ) = ((∫ y, k (x - y) * f y : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]; congr 1; funext y; push_cast; ring
theorem heat_D2_lp (p : ℝ) (hp : 1 < p) : ∃ A : ℝ≥0, ∀ lam : ℝ, 0 < lam →
    ∀ f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      eLpNorm (heatD2 a b lam f) (ENNReal.ofReal p) volume ≤ A * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨A, hA⟩ := kH_lp a b p hp
  refine ⟨A, fun lam hlam f hf hsf => ?_⟩
  set F : ℕ → EuclideanSpace ℝ (Fin (d + 1)) → ℝ :=
    fun n z => ∫ w, kH a b (1 / ((n : ℝ) + 1)) lam (z - w) * f w with hF
  have hfC : Continuous (fun y => ((f y : ℝ) : ℂ)) := Complex.continuous_ofReal.comp hf.continuous
  have hsfC : HasCompactSupport (fun y => ((f y : ℝ) : ℂ)) := hsf.comp_left Complex.ofReal_zero
  have hint : Integrable (fun y => ((f y : ℝ) : ℂ)) := hfC.integrable_of_hasCompactSupport hsfC
  have hmem : MemLp (fun y => ((f y : ℝ) : ℂ)) (ENNReal.ofReal p) volume :=
    hfC.memLp_of_hasCompactSupport hsfC
  have hfn : eLpNorm (fun y => ((f y : ℝ) : ℂ)) (ENNReal.ofReal p) volume =
      eLpNorm f (ENNReal.ofReal p) volume :=
    eLpNorm_congr_norm_ae (Eventually.of_forall fun y => by simp)
  have hbd : ∀ n, eLpNorm (F n) (ENNReal.ofReal p) volume ≤ A * eLpNorm f (ENNReal.ofReal p) volume := by
    intro n
    have h := hA (1 / ((n : ℝ) + 1)) (by positivity) lam hlam _ hint hmem
    rw [hfn] at h
    refine le_trans (le_of_eq ?_) h
    refine eLpNorm_congr_norm_ae (Eventually.of_forall fun x => ?_)
    rw [conv_ofReal (kH a b (1 / ((n : ℝ) + 1)) lam) f x]
    simp [hF]
  have hmeas : ∀ n, AEStronglyMeasurable (F n) volume := by
    intro n
    have hk := measurable_kH a b (d := d) (1 / ((n : ℝ) + 1)) lam
    have : StronglyMeasurable (fun q : EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin (d + 1)) =>
        kH a b (1 / ((n : ℝ) + 1)) lam (q.1 - q.2) * f q.2) :=
      ((hk.comp (measurable_fst.sub measurable_snd)).mul (hf.continuous.measurable.comp measurable_snd)).stronglyMeasurable
    exact (this.integral_prod_right' (ν := volume)).aestronglyMeasurable
  have hlim : ∀ z, Tendsto (fun n => F n z) atTop (𝓝 (heatD2 a b lam f z)) := by
    intro z
    have := tendsto_Rint a b hlam f hf hsf z
    refine this.congr (fun n => ?_)
    simp only [hF]
    exact (conv_kH_eq a b (by positivity) lam hlam f hf hsf z).symm
  calc eLpNorm (heatD2 a b lam f) (ENNReal.ofReal p) volume
      ≤ atTop.liminf (fun n => eLpNorm (F n) (ENNReal.ofReal p) volume) :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm hmeas _ (Eventually.of_forall hlim)
    _ ≤ A * eLpNorm f (ENNReal.ofReal p) volume :=
        liminf_le_of_frequently_le' (Frequently.of_forall hbd)
end ParabolicCZ
end
section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Real
open scoped ContDiff RealInnerProductSpace NNReal ENNReal
namespace LevyU
open ParabolicCZ
variable {d : ℕ}
variable (d) in
noncomputable def SLE : EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin d) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun w => (w 0, sp d w)
      invFun := fun p => emb d p.1 p.2
      map_add' := fun w w' => by ext <;> simp [sp]
      map_smul' := fun c w => by ext <;> simp [sp]
      left_inv := fun w => emb_sp w
      right_inv := fun p => by ext <;> simp [sp_emb] }
lemma SLE_apply (w : EuclideanSpace ℝ (Fin (d + 1))) : SLE d w = (w 0, sp d w) := rfl
lemma SLE_eq_splitE (w : EuclideanSpace ℝ (Fin (d + 1))) : SLE d w = splitE d w := by
  rw [SLE_apply, splitE_apply]
lemma SLE_symm_apply (p : ℝ × EuclideanSpace ℝ (Fin d)) : (SLE d).symm p = emb d p.1 p.2 := rfl
lemma SLE_embL (y : EuclideanSpace ℝ (Fin d)) : SLE d (embL d y) = ((0 : ℝ), y) := by
  rw [SLE_apply]; ext
  · rfl
  · simp [embL, sp_emb]
lemma fderiv_comp_SLE (g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (hg : Differentiable ℝ g)
    (w v : EuclideanSpace ℝ (Fin (d + 1))) :
    fderiv ℝ (fun w => g (SLE d w)) w v = fderiv ℝ g (SLE d w) (SLE d v) := by
  have := ((hg (SLE d w)).hasFDerivAt.comp w (SLE d).hasFDerivAt).fderiv
  rw [show (fun w => g (SLE d w)) = g ∘ SLE d from rfl, this]; rfl
lemma D2f_comp (a b : Fin d) (g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (hg : ContDiff ℝ ∞ g)
    (w : EuclideanSpace ℝ (Fin (d + 1))) :
    D2f d a b (fun w => g (SLE d w)) w = dir (eX b) (dir (eX a) g) (SLE d w) := by
  unfold D2f
  have h1 : (fun w => fderiv ℝ (fun w => g (SLE d w)) w (embL d (EuclideanSpace.single a 1))) =
      fun w => dir (eX a) g (SLE d w) := by
    funext w; rw [fderiv_comp_SLE g (hg.differentiable (by simp)), SLE_embL]; rfl
  rw [h1, fderiv_comp_SLE _ ((contDiff_dir (eX a) hg).differentiable (by simp)), SLE_embL]; rfl
lemma gauss_cov {s : ℝ} (hs : 0 < s) (x : EuclideanSpace ℝ (Fin d)) (G : EuclideanSpace ℝ (Fin d) → ℝ) :
    s ^ (-(d : ℝ) / 2) * ∫ y, exp (-(1 / (2 * s)) * ‖x - y‖ ^ 2) * G y =
      (2 * π) ^ ((d : ℝ) / 2) * ∫ y, gam d y * G (x + Real.sqrt s • y) := by
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have h1 := MeasureTheory.Measure.integral_comp_smul (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (fun y => exp (-(1 / (2 * s)) * ‖y‖ ^ 2) * G (x + y)) (Real.sqrt s)
  have h2 : ∫ y, exp (-(1 / (2 * s)) * ‖x - y‖ ^ 2) * G y = ∫ y, exp (-(1 / (2 * s)) * ‖y‖ ^ 2) * G (x + y) := by
    rw [← integral_add_left_eq_self (μ := volume) (fun y => exp (-(1 / (2 * s)) * ‖x - y‖ ^ 2) * G y) x]
    congr 1; funext y; simp
  rw [h2]
  have h3 : ∫ y, exp (-(1 / (2 * s)) * ‖y‖ ^ 2) * G (x + y) =
      |Real.sqrt s ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d))| *
        ∫ y, exp (-(1 / (2 * s)) * ‖Real.sqrt s • y‖ ^ 2) * G (x + Real.sqrt s • y) := by
    rw [h1, smul_eq_mul, ← mul_assoc, abs_inv, mul_inv_cancel₀ (by positivity), one_mul]
  rw [h3, finrank_euclideanSpace_fin, abs_of_pos (by positivity)]
  unfold gam
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  congr 1; funext y
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsq, mul_pow, Real.sq_sqrt hs.le]
  have e1 : -(1 / (2 * s)) * (s * ‖y‖ ^ 2) = -(1 / 2) * ‖y‖ ^ 2 := by field_simp
  rw [e1]
  have e2 : s ^ (-(d : ℝ) / 2) * Real.sqrt s ^ d = 1 := by
    rw [Real.sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hs.le, ← rpow_add hs]; ring_nf; simp
  have e3 : (2 * π) ^ ((d : ℝ) / 2) * (2 * π) ^ (-(d : ℝ) / 2) = 1 := by
    rw [← rpow_add (by positivity)]; ring_nf; simp
  calc s ^ (-(d : ℝ) / 2) * (Real.sqrt s ^ d * (exp (-(1 / 2) * ‖y‖ ^ 2) * G (x + Real.sqrt s • y)))
      = (s ^ (-(d : ℝ) / 2) * Real.sqrt s ^ d) * (exp (-(1 / 2) * ‖y‖ ^ 2) * G (x + Real.sqrt s • y)) := by ring
    _ = ((2 * π) ^ ((d : ℝ) / 2) * (2 * π) ^ (-(d : ℝ) / 2)) *
          (exp (-(1 / 2) * ‖y‖ ^ 2) * G (x + Real.sqrt s • y)) := by rw [e2, e3]
    _ = _ := by ring
end LevyU
namespace LevyU
open ParabolicCZ
variable {d : ℕ}
lemma SLE_emb (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) : SLE d (emb d t y) = (t, y) := by
  rw [SLE_apply, emb_zero, sp_emb]
lemma heatD2_comp (a b : Fin d) {lam : ℝ} (hlam : 0 < lam) (g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) (w : EuclideanSpace ℝ (Fin (d + 1))) :
    heatD2 a b lam (fun w => g (SLE d w)) w =
      (2 * π) ^ ((d : ℝ) / 2) * pot lam (dir (eX b) (dir (eX a) g)) (SLE d w) := by
  set G := dir (eX b) (dir (eX a) g) with hG
  have hGc : Continuous G := (contDiff_dir _ (contDiff_dir _ hg)).continuous
  obtain ⟨B, hB⟩ := bdd_g (contDiff_dir (eX b) (contDiff_dir (eX a) hg))
    (hasCompactSupport_dir _ (hasCompactSupport_dir _ hs))
  rw [pot_eq_Fs hlam hGc hB, ← integral_const_mul]
  unfold heatD2
  refine setIntegral_congr_fun measurableSet_Ioi (fun s hs0 => ?_)
  unfold heatW
  simp_rw [D2f_comp a b g hg, SLE_emb]
  rw [gauss_cov hs0 (sp d w) (fun y => G (w 0 + s, y))]
  unfold Fs
  simp only [SLE_apply, Prod.mk_add_mk]
  ring
theorem pot_D2_lp (a b : Fin d) (p : ℝ) (hp : 1 < p) : ∃ A : ℝ≥0, ∀ lam : ℝ, 0 < lam →
    ∀ g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      eLpNorm (pot lam (dir (eX b) (dir (eX a) g))) (ENNReal.ofReal p) volume ≤
        A * eLpNorm g (ENNReal.ofReal p) volume := by
  obtain ⟨A, hA⟩ := heat_D2_lp a b p hp
  set c : ℝ := (2 * π) ^ ((d : ℝ) / 2) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨A * (Real.toNNReal c⁻¹), fun lam hlam g hg hs => ?_⟩
  have hf2 : ContDiff ℝ 2 (fun w => g (SLE d w)) :=
    (hg.of_le (by norm_cast)).comp (SLE d).contDiff
  have hfs : HasCompactSupport (fun w => g (SLE d w)) :=
    hs.comp_homeomorph (SLE d).toHomeomorph
  have h := hA lam hlam _ hf2 hfs
  have hmp : MeasurePreserving (SLE d) volume volume := by
    have := splitE_mp d
    rw [← Measure.volume_eq_prod] at this
    have e : (SLE d : EuclideanSpace ℝ (Fin (d + 1)) → ℝ × EuclideanSpace ℝ (Fin d)) = splitE d :=
      funext SLE_eq_splitE
    rw [e]; exact this
  set G := dir (eX b) (dir (eX a) g) with hG
  have hpc : Continuous (pot lam G) :=
    (contDiff_pot hlam (contDiff_dir _ (contDiff_dir _ hg))
      (hasCompactSupport_dir _ (hasCompactSupport_dir _ hs))).continuous
  have e1 : eLpNorm (heatD2 a b lam (fun w => g (SLE d w))) (ENNReal.ofReal p) volume =
      ENNReal.ofReal c * eLpNorm (pot lam G) (ENNReal.ofReal p) volume := by
    have : heatD2 a b lam (fun w => g (SLE d w)) = c • (pot lam G ∘ SLE d) := by
      funext w; rw [heatD2_comp a b hlam g hg hs w]; rfl
    rw [this, eLpNorm_const_smul, eLpNorm_comp_measurePreserving hpc.aestronglyMeasurable hmp,
      Real.enorm_eq_ofReal hc0.le]
  have e2 : eLpNorm (fun w => g (SLE d w)) (ENNReal.ofReal p) volume = eLpNorm g (ENNReal.ofReal p) volume :=
    eLpNorm_comp_measurePreserving (g := g) hg.continuous.aestronglyMeasurable hmp
  rw [e1, e2] at h
  have hc' : ENNReal.ofReal c ≠ 0 := by simpa using hc0
  have hc'' : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  calc eLpNorm (pot lam G) (ENNReal.ofReal p) volume
      = (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal c * eLpNorm (pot lam G) (ENNReal.ofReal p) volume) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hc' hc'', one_mul]
    _ ≤ (ENNReal.ofReal c)⁻¹ * (A * eLpNorm g (ENNReal.ofReal p) volume) := by gcongr
    _ = ↑(A * c⁻¹.toNNReal) * eLpNorm g (ENNReal.ofReal p) volume := by
        rw [ENNReal.coe_mul, ← ENNReal.ofReal_inv_of_pos hc0]; simp [ENNReal.ofReal]; ring
end LevyU
end
section
theorem LevyU.d2_root (d : ℕ) (a b : Fin d) (p : ℝ) (hp : 1 < p) :
    ∃ A : NNReal, ∀ lam : ℝ, 0 < lam →
      ∀ g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
        MeasureTheory.eLpNorm (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
            ∫ q : ℝ × EuclideanSpace ℝ (Fin d),
              (Real.exp (-(lam * q.1)) *
                  ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / 2) * ‖q.2‖ ^ 2))) •
                fderiv ℝ (fun w => fderiv ℝ g w ((0 : ℝ), EuclideanSpace.single a (1 : ℝ)))
                  (z + (q.1, Real.sqrt q.1 • q.2)) ((0 : ℝ), EuclideanSpace.single b (1 : ℝ))
              ∂((MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))).prod MeasureTheory.volume))
          (ENNReal.ofReal p) MeasureTheory.volume ≤ A * MeasureTheory.eLpNorm g (ENNReal.ofReal p) MeasureTheory.volume :=
  LevyU.pot_D2_lp a b p hp
end

theorem solution (d : ℕ) (a b : Fin d) (p : ℝ) (hp : 1 < p) :
    ∃ A : NNReal, ∀ lam : ℝ, 0 < lam →
      ∀ g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
        MeasureTheory.eLpNorm (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
            ∫ q : ℝ × EuclideanSpace ℝ (Fin d),
              (Real.exp (-(lam * q.1)) *
                  ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / 2) * ‖q.2‖ ^ 2))) •
                fderiv ℝ (fun w => fderiv ℝ g w ((0 : ℝ), EuclideanSpace.single a (1 : ℝ)))
                  (z + (q.1, Real.sqrt q.1 • q.2)) ((0 : ℝ), EuclideanSpace.single b (1 : ℝ))
              ∂((MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))).prod MeasureTheory.volume))
          (ENNReal.ofReal p) MeasureTheory.volume ≤ A * MeasureTheory.eLpNorm g (ENNReal.ofReal p) MeasureTheory.volume :=
  LevyU.pot_D2_lp a b p hp
