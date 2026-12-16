-- Prove2me | solution 1 for Chemotaxis.Paper1.capWeighted_flux_difference_l2_bounded
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:18:48.478572+00:00
-- url     : https://prove2.me/submissions/fd352f4a-c473-4ace-a467-5a39068c03a5

import Definitions.hex_c5.hex_5d.Def_Chemotaxis_Paper1_WholeLineCauchyBUCSources
import Definitions.hex_c5.hex_6c.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityNonlinearity
import Mathlib
import Theorems.hex_cb.hex_83.Thm_Chemotaxis_Paper1_weighted_resolver_gradient_of_ratio_bound

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
lemma rpow_difference_isCUnifBdd
    {gamma M : ℝ} (hgamma : 1 ≤ gamma)
    {u1 u2 : ℝ → ℝ}
    (hu1 : IsCUnifBdd u1) (hu2 : IsCUnifBdd u2)
    (hu1_mem : ∀ x, u1 x ∈ Set.Icc (0 : ℝ) M)
    (hu2_mem : ∀ x, u2 x ∈ Set.Icc (0 : ℝ) M) :
    IsCUnifBdd (fun x => u2 x ^ gamma - u1 x ^ gamma) := by
  have hgamma_nonneg : 0 ≤ gamma := le_trans zero_le_one hgamma
  have hpow1_cont : Continuous (fun x => u1 x ^ gamma) :=
    hu1.1.rpow_const (fun _ => Or.inr hgamma_nonneg)
  have hpow2_cont : Continuous (fun x => u2 x ^ gamma) :=
    hu2.1.rpow_const (fun _ => Or.inr hgamma_nonneg)
  refine ⟨hpow2_cont.sub hpow1_cont, 2 * M ^ gamma, ?_⟩
  intro x
  have hp1_nn : 0 ≤ u1 x ^ gamma := Real.rpow_nonneg (hu1_mem x).1 _
  have hp2_nn : 0 ≤ u2 x ^ gamma := Real.rpow_nonneg (hu2_mem x).1 _
  have hp1_le : u1 x ^ gamma ≤ M ^ gamma :=
    Real.rpow_le_rpow (hu1_mem x).1 (hu1_mem x).2 hgamma_nonneg
  have hp2_le : u2 x ^ gamma ≤ M ^ gamma :=
    Real.rpow_le_rpow (hu2_mem x).1 (hu2_mem x).2 hgamma_nonneg
  calc
    |u2 x ^ gamma - u1 x ^ gamma| ≤
        |u2 x ^ gamma| + |u1 x ^ gamma| := abs_sub _ _
    _ = u2 x ^ gamma + u1 x ^ gamma := by
      rw [abs_of_nonneg hp2_nn, abs_of_nonneg hp1_nn]
    _ ≤ 2 * M ^ gamma := by linarith
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
/-- Signed derivative-kernel representation for the frozen Green resolver. -/
theorem Psi_deriv_eq_frozenEllipticDerivKernel
    {s : ℝ → ℝ} (hs : IsCUnifBdd s) (x : ℝ) :
    deriv (Psi s 1 1) x =
      1 / 2 * ∫ y, frozenEllipticDerivKernel x y * s y := by
  have hfun :
      Psi s 1 1 = fun z =>
        1 / 2 * ∫ y, Real.exp (-(1 : ℝ) * |z - y|) * s y := by
    funext z
    unfold Psi
    simp only [Real.sqrt_one, mul_one]
  have hLeib := hasDerivAt_integral_exp_neg_mul_abs_sub_general
    (a := 1) one_pos hs x
  have hda := hLeib.const_mul (1 / 2)
  rw [hfun, hda.deriv]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  unfold frozenEllipticDerivKernel
  by_cases hyx : y ≤ x
  · simp only [hyx, if_true]
    ring_nf
  · simp only [hyx, if_false]
    ring_nf
/-- STEP 1b for a positive smooth exhaustion weight with uniformly bounded
logarithmic slope. -/
theorem weighted_frozenElliptic_gradient_difference_of_ratio_bound
    (p : CMParams) {M k : ℝ} {a u1 u2 : ℝ → ℝ}
    (hM : 0 ≤ M) (hk0 : 0 ≤ k) (hk1 : k < 1)
    (ha : Continuous a) (ha_pos : ∀ x, 0 < a x)
    (hratio : ∀ x y, a x ≤ Real.exp (k * |x - y|) * a y)
    (hu1 : IsCUnifBdd u1) (hu2 : IsCUnifBdd u2)
    (hu1_mem : ∀ x, u1 x ∈ Set.Icc (0 : ℝ) M)
    (hu2_mem : ∀ x, u2 x ∈ Set.Icc (0 : ℝ) M)
    (hclose : Integrable (fun x => (a x * (u2 x - u1 x)) ^ 2)) :
    Integrable (fun x =>
        (a x * (deriv (frozenElliptic p u2) x -
          deriv (frozenElliptic p u1) x)) ^ 2) ∧
      (∫ x : ℝ, (a x * (deriv (frozenElliptic p u2) x -
          deriv (frozenElliptic p u1) x)) ^ 2) ≤
        ((1 / (1 - k)) * (p.γ * M ^ (p.γ - 1))) ^ 2 *
          ∫ x : ℝ, (a x * (u2 x - u1 x)) ^ 2 := by
  let s : ℝ → ℝ := fun x => u2 x ^ p.γ - u1 x ^ p.γ
  let L : ℝ := p.γ * M ^ (p.γ - 1)
  have hs : IsCUnifBdd s := by
    dsimp [s]
    exact rpow_difference_isCUnifBdd p.hγ hu1 hu2 hu1_mem hu2_mem
  have hL0 : 0 ≤ L := by
    dsimp [L]
    exact mul_nonneg (zero_le_one.trans p.hγ)
      (Real.rpow_nonneg hM _)
  have hsourcePoint : ∀ x,
      (a x * s x) ^ 2 ≤ L ^ 2 * (a x * (u2 x - u1 x)) ^ 2 := by
    intro x
    have hp := abs_rpow_sub_rpow_le_of_mem_Icc
      p.hγ hM (hu2_mem x) (hu1_mem x)
    have ha0 : 0 ≤ a x := (ha_pos x).le
    have habs : |a x * s x| ≤ L * |a x * (u2 x - u1 x)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha0]
      dsimp [s, L]
      calc
        a x * |u2 x ^ p.γ - u1 x ^ p.γ| ≤
            a x * (p.γ * M ^ (p.γ - 1) * |u2 x - u1 x|) :=
          mul_le_mul_of_nonneg_left hp ha0
        _ = p.γ * M ^ (p.γ - 1) * (a x * |u2 x - u1 x|) := by
          ring
    have hsq := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hL0 (abs_nonneg _))).2 habs
    simpa [sq_abs, mul_pow] using hsq
  have hsourceDom : Integrable
      (fun x => L ^ 2 * (a x * (u2 x - u1 x)) ^ 2) :=
    hclose.const_mul _
  have hsourceInt : Integrable (fun x => (a x * s x) ^ 2) := by
    refine Integrable.mono' hsourceDom
      ((ha.mul hs.1).pow 2).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hsourcePoint x
  have hsourceBound :
      (∫ x : ℝ, (a x * s x) ^ 2) ≤
        L ^ 2 * ∫ x : ℝ, (a x * (u2 x - u1 x)) ^ 2 := by
    calc
      (∫ x : ℝ, (a x * s x) ^ 2) ≤
          ∫ x : ℝ, L ^ 2 * (a x * (u2 x - u1 x)) ^ 2 :=
        integral_mono hsourceInt hsourceDom hsourcePoint
      _ = L ^ 2 * ∫ x : ℝ, (a x * (u2 x - u1 x)) ^ 2 := by
        rw [integral_const_mul]
  have hgrad := weighted_resolver_gradient_of_ratio_bound
    hk0 hk1 ha ha_pos hratio hs hsourceInt
  have hdiff : ∀ x,
      deriv (frozenElliptic p u2) x - deriv (frozenElliptic p u1) x =
        deriv (Psi s 1 1) x := by
    intro x
    rw [frozenElliptic_deriv_diff_eq p hu2
      (fun y => (hu2_mem y).1) hu1 (fun y => (hu1_mem y).1) x,
      Psi_deriv_eq_frozenEllipticDerivKernel hs x]
  have hout : Integrable (fun x =>
      (a x * (deriv (frozenElliptic p u2) x -
        deriv (frozenElliptic p u1) x)) ^ 2) := by
    refine hgrad.1.congr (Eventually.of_forall fun x => ?_)
    change (a x * deriv (Psi s 1 1) x) ^ 2 =
      (a x * (deriv (frozenElliptic p u2) x -
        deriv (frozenElliptic p u1) x)) ^ 2
    rw [hdiff x]
  refine ⟨hout, ?_⟩
  calc
    (∫ x : ℝ, (a x * (deriv (frozenElliptic p u2) x -
        deriv (frozenElliptic p u1) x)) ^ 2) =
        ∫ x : ℝ, (a x * deriv (Psi s 1 1) x) ^ 2 := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        change (a x * (deriv (frozenElliptic p u2) x -
          deriv (frozenElliptic p u1) x)) ^ 2 =
            (a x * deriv (Psi s 1 1) x) ^ 2
        rw [hdiff x]
    _ ≤ (1 / (1 - k)) ^ 2 *
        ∫ x : ℝ, (a x * s x) ^ 2 := hgrad.2
    _ ≤ (1 / (1 - k)) ^ 2 *
        (L ^ 2 * ∫ x : ℝ, (a x * (u2 x - u1 x)) ^ 2) := by
      apply mul_le_mul_of_nonneg_left
      · exact hsourceBound
      · exact sq_nonneg _
    _ = ((1 / (1 - k)) * (p.γ * M ^ (p.γ - 1))) ^ 2 *
        ∫ x : ℝ, (a x * (u2 x - u1 x)) ^ 2 := by
      dsimp [L]
      ring
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
theorem capWeight_continuous (eta R : ℝ) :
    Continuous (capWeight eta R) := by
  unfold capWeight
  apply Continuous.div₀
  · fun_prop
  · fun_prop
  · intro z
    positivity
theorem capWeight_deriv_eq (eta R z : ℝ) :
    deriv (capWeight eta R) z =
      2 * eta * capWeight eta R z /
        (1 + Real.exp (2 * eta * (z - R))) :=
  (capWeight_hasDerivAt eta R z).deriv
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
/-- The cap is increasing in its spatial argument when `eta` is nonnegative. -/
theorem capWeight_monotone_space {eta : ℝ} (heta : 0 ≤ eta) (R : ℝ) :
    Monotone (capWeight eta R) := by
  apply monotone_of_deriv_nonneg
  · intro z
    exact (capWeight_hasDerivAt eta R z).differentiableAt
  · intro z
    rw [capWeight_deriv_eq]
    exact div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) heta)
        (capWeight_pos eta R z).le)
      (by positivity)
/-- Uniform logarithmic-Lipschitz estimate for the logistic cap. -/
theorem capWeight_le_exp_abs_mul
    {eta : ℝ} (heta : 0 ≤ eta) (R x y : ℝ) :
    capWeight eta R x ≤
      Real.exp (2 * eta * |x - y|) * capWeight eta R y := by
  rcases le_total x y with hxy | hyx
  · have hmono : capWeight eta R x ≤ capWeight eta R y :=
      capWeight_monotone_space heta R hxy
    have hexp : 1 ≤ Real.exp (2 * eta * |x - y|) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg (by norm_num) heta) (abs_nonneg _))
    calc
      capWeight eta R x ≤ capWeight eta R y := hmono
      _ ≤ Real.exp (2 * eta * |x - y|) * capWeight eta R y := by
        nlinarith [capWeight_pos eta R y]
  · have hden :
        1 + Real.exp (2 * eta * (y - R)) ≤
          1 + Real.exp (2 * eta * (x - R)) := by
      gcongr
    have hdiv :
        Real.exp (2 * eta * x) /
            (1 + Real.exp (2 * eta * (x - R))) ≤
          Real.exp (2 * eta * x) /
            (1 + Real.exp (2 * eta * (y - R))) :=
      div_le_div_of_nonneg_left (Real.exp_nonneg _)
        (by positivity) hden
    rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    unfold capWeight
    calc
      Real.exp (2 * eta * x) /
          (1 + Real.exp (2 * eta * (x - R))) ≤
        Real.exp (2 * eta * x) /
          (1 + Real.exp (2 * eta * (y - R))) := hdiv
      _ = Real.exp (2 * eta * (x - y)) *
          (Real.exp (2 * eta * y) /
            (1 + Real.exp (2 * eta * (y - R)))) := by
        rw [show Real.exp (2 * eta * x) =
            Real.exp (2 * eta * (x - y)) * Real.exp (2 * eta * y) by
          rw [← Real.exp_add]
          congr 1
          ring]
        ring
theorem capWeightSqrt_continuous (eta R : ℝ) :
    Continuous (capWeightSqrt eta R) := by
  unfold capWeightSqrt
  exact (capWeight_continuous eta R).sqrt
/-- The square-root cap ratio is bounded by `exp (eta * |x-y|)`, uniformly
in the cap radius `R`. -/
theorem capWeightSqrtRatio_le_exp_abs
    {eta : ℝ} (heta : 0 ≤ eta) (R x y : ℝ) :
    capWeightSqrtRatio eta R x y ≤ Real.exp (eta * |x - y|) := by
  unfold capWeightSqrtRatio
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · have hcap := capWeight_le_exp_abs_mul heta R x y
    rw [div_le_iff₀ (capWeight_pos eta R y)]
    calc
      capWeight eta R x ≤
          Real.exp (2 * eta * |x - y|) * capWeight eta R y := hcap
      _ = Real.exp (eta * |x - y|) ^ 2 * capWeight eta R y := by
        rw [pow_two, ← Real.exp_add]
        congr 2
        ring
/-- Multiplicative form of the square-root ratio estimate, matching the
resolver API. -/
theorem capWeightSqrt_le_exp_abs_mul
    {eta : ℝ} (heta : 0 ≤ eta) (R x y : ℝ) :
    capWeightSqrt eta R x ≤
      Real.exp (eta * |x - y|) * capWeightSqrt eta R y := by
  have hratio := capWeightSqrtRatio_le_exp_abs heta R x y
  have hratio_eq : capWeightSqrtRatio eta R x y =
      capWeightSqrt eta R x / capWeightSqrt eta R y := by
    unfold capWeightSqrtRatio capWeightSqrt
    rw [Real.sqrt_div (capWeight_pos eta R x).le]
  rw [hratio_eq] at hratio
  have hy : capWeightSqrt eta R y ≠ 0 :=
    ne_of_gt (capWeightSqrt_pos eta R y)
  calc
    capWeightSqrt eta R x =
        (capWeightSqrt eta R x / capWeightSqrt eta R y) *
          capWeightSqrt eta R y := by field_simp
    _ ≤ Real.exp (eta * |x - y|) * capWeightSqrt eta R y :=
      mul_le_mul_of_nonneg_right hratio (capWeightSqrt_pos eta R y).le
/-- Cap-weight form of the frozen elliptic gradient estimate.  The cap is
applied to the raw population difference, so no exponential weight is
inserted twice. -/
theorem capWeight_frozenElliptic_gradient_difference_l2_bounded
    (p : CMParams) {M eta R : ℝ}
    (hM : 0 ≤ M) (heta0 : 0 ≤ eta) (heta1 : eta < 1)
    {u1 u2 : ℝ → ℝ}
    (hu1 : IsCUnifBdd u1) (hu2 : IsCUnifBdd u2)
    (hu1_mem : ∀ x, u1 x ∈ Set.Icc (0 : ℝ) M)
    (hu2_mem : ∀ x, u2 x ∈ Set.Icc (0 : ℝ) M)
    (hclose : Integrable (fun x =>
      capWeight eta R x * |u2 x - u1 x| ^ 2)) :
    Integrable (fun x => capWeight eta R x *
        |deriv (frozenElliptic p u2) x -
          deriv (frozenElliptic p u1) x| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x *
          |deriv (frozenElliptic p u2) x -
            deriv (frozenElliptic p u1) x| ^ 2) ≤
        ((1 / (1 - eta)) * (p.γ * M ^ (p.γ - 1))) ^ 2 *
          ∫ x : ℝ, capWeight eta R x * |u2 x - u1 x| ^ 2 := by
  have hclose' : Integrable (fun x =>
      (capWeightSqrt eta R x * (u2 x - u1 x)) ^ 2) := by
    refine hclose.congr (Eventually.of_forall fun x => ?_)
    change capWeight eta R x * |u2 x - u1 x| ^ 2 =
      (capWeightSqrt eta R x * (u2 x - u1 x)) ^ 2
    exact (capWeightSqrt_mul_sq_eq eta R x (u2 x - u1 x)).symm
  have hgrad := weighted_frozenElliptic_gradient_difference_of_ratio_bound
    p hM heta0 heta1
    (capWeightSqrt_continuous eta R)
    (capWeightSqrt_pos eta R)
    (capWeightSqrt_le_exp_abs_mul heta0 R)
    hu1 hu2 hu1_mem hu2_mem hclose'
  have hout : Integrable (fun x => capWeight eta R x *
      |deriv (frozenElliptic p u2) x -
        deriv (frozenElliptic p u1) x| ^ 2) := by
    refine hgrad.1.congr (Eventually.of_forall fun x => ?_)
    change (capWeightSqrt eta R x *
        (deriv (frozenElliptic p u2) x -
          deriv (frozenElliptic p u1) x)) ^ 2 =
      capWeight eta R x *
        |deriv (frozenElliptic p u2) x -
          deriv (frozenElliptic p u1) x| ^ 2
    exact capWeightSqrt_mul_sq_eq eta R x
      (deriv (frozenElliptic p u2) x -
        deriv (frozenElliptic p u1) x)
  refine ⟨hout, ?_⟩
  calc
    (∫ x : ℝ, capWeight eta R x *
        |deriv (frozenElliptic p u2) x -
          deriv (frozenElliptic p u1) x| ^ 2) =
      ∫ x : ℝ,
        (capWeightSqrt eta R x *
          (deriv (frozenElliptic p u2) x -
            deriv (frozenElliptic p u1) x)) ^ 2 := by
      apply integral_congr_ae
      filter_upwards with x
      rw [capWeightSqrt_mul_sq_eq eta R x
        (deriv (frozenElliptic p u2) x -
          deriv (frozenElliptic p u1) x)]
    _ ≤ ((1 / (1 - eta)) * (p.γ * M ^ (p.γ - 1))) ^ 2 *
        ∫ x : ℝ,
          (capWeightSqrt eta R x * (u2 x - u1 x)) ^ 2 := hgrad.2
    _ = ((1 / (1 - eta)) * (p.γ * M ^ (p.γ - 1))) ^ 2 *
        ∫ x : ℝ, capWeight eta R x * |u2 x - u1 x| ^ 2 := by
      congr 1
      apply integral_congr_ae
      filter_upwards with x
      rw [capWeightSqrt_mul_sq_eq eta R x (u2 x - u1 x)]
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
 theorem capWeighted_raw_difference_sq_integrable
    {eta R : ℝ} {u₂ u₁ : ℝ → ℝ}
    (hclose : Integrable (fun x =>
      capWeight eta R x * |u₂ x - u₁ x| ^ 2)) :
    Integrable (fun x =>
      (capWeightSqrt eta R x * (u₂ x - u₁ x)) ^ 2) := by
  refine hclose.congr (Eventually.of_forall fun x => ?_)
  exact (capWeightSqrt_mul_sq_eq eta R x (u₂ x - u₁ x)).symm
 theorem capWeighted_raw_difference_sq_integral_eq
    {eta R : ℝ} {u₂ u₁ : ℝ → ℝ} :
    (∫ x : ℝ, (capWeightSqrt eta R x * (u₂ x - u₁ x)) ^ 2) =
      ∫ x : ℝ, capWeight eta R x * |u₂ x - u₁ x| ^ 2 := by
  apply integral_congr_ae
  exact Eventually.of_forall fun x =>
    capWeightSqrt_mul_sq_eq eta R x (u₂ x - u₁ x)
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter MeasureTheory Set
open Chemotaxis

theorem solution
    (p : CMParams) {M eta R : ℝ}
    (hM : 0 ≤ M) (heta_nonneg : 0 ≤ eta) (heta_one : eta < 1)
    {u₂ u₁ : ℝ → ℝ}
    (hu₂ : IsCUnifBdd u₂) (hu₁ : IsCUnifBdd u₁)
    (hu₂_mem : ∀ x, u₂ x ∈ Set.Icc (0 : ℝ) M)
    (hu₁_mem : ∀ x, u₁ x ∈ Set.Icc (0 : ℝ) M)
    (hclose : Integrable (fun x =>
      capWeight eta R x * |u₂ x - u₁ x| ^ 2)) :
    Integrable (fun x =>
        capWeightedFluxDifference p eta R u₂ u₁ x ^ 2) ∧
      (∫ x : ℝ,
          capWeightedFluxDifference p eta R u₂ u₁ x ^ 2) ≤
        capWeightedFluxSquareConstant p M eta *
          ∫ x : ℝ, capWeight eta R x * |u₂ x - u₁ x| ^ 2 := by
  let A : ℝ := M ^ p.m
  let B : ℝ := (p.m * M ^ (p.m - 1)) * M ^ p.γ
  let K : ℝ := (1 / (1 - eta)) * (p.γ * M ^ (p.γ - 1))
  let dV : ℝ → ℝ := fun x =>
    capWeightSqrt eta R x *
      (deriv (frozenElliptic p u₂) x -
        deriv (frozenElliptic p u₁) x)
  let q : ℝ → ℝ := fun x =>
    capWeightSqrt eta R x * (u₂ x - u₁ x)
  have hgrad := capWeight_frozenElliptic_gradient_difference_l2_bounded
    p hM heta_nonneg heta_one hu₁ hu₂ hu₁_mem hu₂_mem hclose
  have hq : Integrable (fun x => q x ^ 2) := by
    simpa only [q] using capWeighted_raw_difference_sq_integrable hclose
  have hA0 : 0 ≤ A := Real.rpow_nonneg hM _
  have hB0 : 0 ≤ B := by
    dsimp [B]
    exact mul_nonneg
      (mul_nonneg (le_trans zero_le_one p.hm)
        (Real.rpow_nonneg hM _))
      (Real.rpow_nonneg hM _)
  have hpoint : ∀ x,
      |capWeightedFluxDifference p eta R u₂ u₁ x| ≤
        A * |dV x| + B * |q x| := by
    intro x
    have hu₂m : u₂ x ^ p.m ≤ M ^ p.m :=
      Real.rpow_le_rpow (hu₂_mem x).1 (hu₂_mem x).2
        (le_trans zero_le_one p.hm)
    have hpow := abs_rpow_sub_rpow_le_of_mem_Icc
      p.hm hM (hu₂_mem x) (hu₁_mem x)
    have hV := frozenElliptic_deriv_abs_le_rpow_of_Icc
      p hM hu₁ hu₁_mem x
    have hweight0 : 0 ≤ capWeightSqrt eta R x :=
      (capWeightSqrt_pos eta R x).le
    have hsplit :
        u₂ x ^ p.m * deriv (frozenElliptic p u₂) x -
            u₁ x ^ p.m * deriv (frozenElliptic p u₁) x =
          u₂ x ^ p.m *
              (deriv (frozenElliptic p u₂) x -
                deriv (frozenElliptic p u₁) x) +
            (u₂ x ^ p.m - u₁ x ^ p.m) *
              deriv (frozenElliptic p u₁) x := by ring
    rw [capWeightedFluxDifference, hsplit, abs_mul,
      abs_of_nonneg hweight0]
    calc
      capWeightSqrt eta R x *
          |u₂ x ^ p.m *
              (deriv (frozenElliptic p u₂) x -
                deriv (frozenElliptic p u₁) x) +
            (u₂ x ^ p.m - u₁ x ^ p.m) *
              deriv (frozenElliptic p u₁) x| ≤
          capWeightSqrt eta R x *
            (|u₂ x ^ p.m| *
                |deriv (frozenElliptic p u₂) x -
                  deriv (frozenElliptic p u₁) x| +
              |u₂ x ^ p.m - u₁ x ^ p.m| *
                |deriv (frozenElliptic p u₁) x|) := by
        gcongr
        simpa only [abs_mul] using abs_add_le
          (u₂ x ^ p.m *
            (deriv (frozenElliptic p u₂) x -
              deriv (frozenElliptic p u₁) x))
          ((u₂ x ^ p.m - u₁ x ^ p.m) *
            deriv (frozenElliptic p u₁) x)
      _ ≤ A * |dV x| + B * |q x| := by
        rw [abs_of_nonneg (Real.rpow_nonneg (hu₂_mem x).1 _)]
        dsimp [A, B, dV, q]
        rw [abs_mul, abs_mul, abs_of_nonneg hweight0]
        calc
          capWeightSqrt eta R x *
              (u₂ x ^ p.m *
                  |deriv (frozenElliptic p u₂) x -
                    deriv (frozenElliptic p u₁) x| +
                |u₂ x ^ p.m - u₁ x ^ p.m| *
                  |deriv (frozenElliptic p u₁) x|) ≤
            capWeightSqrt eta R x *
              (M ^ p.m *
                  |deriv (frozenElliptic p u₂) x -
                    deriv (frozenElliptic p u₁) x| +
                (p.m * M ^ (p.m - 1) * |u₂ x - u₁ x|) *
                  M ^ p.γ) := by
            apply mul_le_mul_of_nonneg_left _ hweight0
            apply add_le_add
            · exact mul_le_mul_of_nonneg_right hu₂m (abs_nonneg _)
            · exact mul_le_mul hpow hV (abs_nonneg _)
                (mul_nonneg
                  (mul_nonneg (le_trans zero_le_one p.hm)
                    (Real.rpow_nonneg hM _))
                  (abs_nonneg _))
          _ = M ^ p.m *
                (capWeightSqrt eta R x *
                  |deriv (frozenElliptic p u₂) x -
                    deriv (frozenElliptic p u₁) x|) +
              p.m * M ^ (p.m - 1) * M ^ p.γ *
                (capWeightSqrt eta R x * |u₂ x - u₁ x|) := by ring
  have hpoint_sq : ∀ x,
      capWeightedFluxDifference p eta R u₂ u₁ x ^ 2 ≤
        2 * A ^ 2 * dV x ^ 2 + 2 * B ^ 2 * q x ^ 2 := by
    intro x
    have hs := (sq_le_sq₀ (abs_nonneg _)
      (add_nonneg (mul_nonneg hA0 (abs_nonneg _))
        (mul_nonneg hB0 (abs_nonneg _)))).2 (hpoint x)
    rw [sq_abs] at hs
    calc
      capWeightedFluxDifference p eta R u₂ u₁ x ^ 2 ≤
          (A * |dV x| + B * |q x|) ^ 2 := hs
      _ ≤ 2 * (A * |dV x|) ^ 2 + 2 * (B * |q x|) ^ 2 := by
        nlinarith [sq_nonneg (A * |dV x| - B * |q x|)]
      _ = 2 * A ^ 2 * dV x ^ 2 + 2 * B ^ 2 * q x ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs, sq_abs]
        ring
  have hdV : Integrable (fun x => dV x ^ 2) := by
    refine hgrad.1.congr (Eventually.of_forall fun x => ?_)
    dsimp [dV]
    exact (capWeightSqrt_mul_sq_eq eta R x
      (deriv (frozenElliptic p u₂) x -
        deriv (frozenElliptic p u₁) x)).symm
  have hdom : Integrable (fun x =>
      2 * A ^ 2 * dV x ^ 2 + 2 * B ^ 2 * q x ^ 2) :=
    (hdV.const_mul (2 * A ^ 2)).add
      (hq.const_mul (2 * B ^ 2))
  have hflux_cont :
      Continuous (capWeightedFluxDifference p eta R u₂ u₁) := by
    unfold capWeightedFluxDifference
    have hm0 : 0 ≤ p.m := le_trans zero_le_one p.hm
    have hp₂ : Continuous (fun x => u₂ x ^ p.m) :=
      hu₂.1.rpow_const (fun _ => Or.inr hm0)
    have hp₁ : Continuous (fun x => u₁ x ^ p.m) :=
      hu₁.1.rpow_const (fun _ => Or.inr hm0)
    have hd₂ : Continuous (deriv (frozenElliptic p u₂)) :=
      (frozenElliptic_deriv_lipschitz_of_Icc
        p hM hu₂ hu₂_mem).continuous
    have hd₁ : Continuous (deriv (frozenElliptic p u₁)) :=
      (frozenElliptic_deriv_lipschitz_of_Icc
        p hM hu₁ hu₁_mem).continuous
    exact (capWeightSqrt_continuous eta R).mul
      ((hp₂.mul hd₂).sub (hp₁.mul hd₁))
  have hout : Integrable (fun x =>
      capWeightedFluxDifference p eta R u₂ u₁ x ^ 2) := by
    refine Integrable.mono' hdom
      (hflux_cont.pow 2).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hpoint_sq x
  refine ⟨hout, ?_⟩
  calc
    (∫ x : ℝ, capWeightedFluxDifference p eta R u₂ u₁ x ^ 2) ≤
        ∫ x : ℝ, 2 * A ^ 2 * dV x ^ 2 + 2 * B ^ 2 * q x ^ 2 :=
      integral_mono hout hdom hpoint_sq
    _ = 2 * A ^ 2 * (∫ x : ℝ, dV x ^ 2) +
        2 * B ^ 2 * (∫ x : ℝ, q x ^ 2) := by
      rw [integral_add (hdV.const_mul _) (hq.const_mul _),
        integral_const_mul, integral_const_mul]
    _ ≤ 2 * A ^ 2 *
          (K ^ 2 * ∫ x : ℝ,
            capWeight eta R x * |u₂ x - u₁ x| ^ 2) +
        2 * B ^ 2 * ∫ x : ℝ,
          capWeight eta R x * |u₂ x - u₁ x| ^ 2 := by
      have hgrad_le : (∫ x : ℝ, dV x ^ 2) ≤
          K ^ 2 * ∫ x : ℝ,
            capWeight eta R x * |u₂ x - u₁ x| ^ 2 := by
        calc
          (∫ x : ℝ, dV x ^ 2) =
              ∫ x : ℝ, capWeight eta R x *
                |deriv (frozenElliptic p u₂) x -
                  deriv (frozenElliptic p u₁) x| ^ 2 := by
            apply integral_congr_ae
            exact Eventually.of_forall fun x => by
              dsimp [dV]
              exact capWeightSqrt_mul_sq_eq eta R x _
          _ ≤ K ^ 2 * ∫ x : ℝ,
              capWeight eta R x * |u₂ x - u₁ x| ^ 2 := by
            simpa only [K] using hgrad.2
      have hq_eq : (∫ x : ℝ, q x ^ 2) =
          ∫ x : ℝ, capWeight eta R x * |u₂ x - u₁ x| ^ 2 := by
        simpa only [q] using
          (capWeighted_raw_difference_sq_integral_eq
            (eta := eta) (R := R) (u₂ := u₂) (u₁ := u₁))
      rw [hq_eq]
      exact add_le_add
        (mul_le_mul_of_nonneg_left hgrad_le (by positivity)) le_rfl
    _ = capWeightedFluxSquareConstant p M eta *
        ∫ x : ℝ, capWeight eta R x * |u₂ x - u₁ x| ^ 2 := by
      dsimp [A, B, K, capWeightedFluxSquareConstant]
      ring
