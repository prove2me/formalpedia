-- Prove2me | solution 1 for Chemotaxis.Paper1.capWeight_genuineFluxDifference_rawSpatialDQ_l2_bounded
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:18:58.378479+00:00
-- url     : https://prove2.me/submissions/8281efe0-93f2-412c-a737-9ba774cb74fa

import Definitions.hex_41.hex_f9.Def_Chemotaxis_Paper1_WavePositiveLeftEndpoint
import Definitions.hex_c5.hex_5d.Def_Chemotaxis_Paper1_WholeLineCauchyBUCSources
import Definitions.hex_b8.hex_1b.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityMatchedSourceDQ
import Definitions.hex_0e.hex_c6.Def_Chemotaxis_Paper1_WholeLineWeightedRegularitySpatialDifference
import Mathlib
import Theorems.hex_71.hex_bc.Thm_Chemotaxis_Paper1_capWeight_fourProfile_resolver_commutator_of_source_bound
import Theorems.hex_33.hex_69.Thm_Chemotaxis_Paper1_capWeighted_flux_difference_l2_bounded
import Theorems.hex_fa.hex_33.Thm_Chemotaxis_Paper1_capWeighted_fourTerm_l2_bounded
import Theorems.hex_4f.hex_45.Thm_Chemotaxis_Paper1_fourProfileFluxQuotient_abs_le
import Theorems.hex_42.hex_e9.Thm_Chemotaxis_Paper1_four_profile_secant_difference_bound_of_two_le
import Theorems.hex_58.hex_33.Thm_Chemotaxis_Paper1_four_profile_secant_relative_increment_bound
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
open Chemotaxis.Paper1
noncomputable section
namespace Chemotaxis.Paper1
theorem meanCoefficient_mul_sub (beta s r : ℝ) :
    meanCoefficient beta s r * (s - r) = s ^ beta - r ^ beta := by
  by_cases hsr : s = r
  · simp [meanCoefficient, hsr]
  · rw [meanCoefficient, if_neg hsr, div_mul_cancel₀]
    exact sub_ne_zero.mpr hsr
theorem meanCoefficient_abs_le
    {beta M s r : ℝ} (hbeta : 1 ≤ beta) (hM : 0 ≤ M)
    (hs : s ∈ Set.Icc (0 : ℝ) M) (hr : r ∈ Set.Icc (0 : ℝ) M) :
    |meanCoefficient beta s r| ≤ beta * M ^ (beta - 1) := by
  have hLip := rpow_m_lipschitz_on_Icc hbeta hM
  have hL0 : 0 ≤ rpowLip beta M := rpowLip_nonneg hbeta hM
  have hdist := hLip hs hr
  rw [edist_dist, edist_dist] at hdist
  have hpow : |s ^ beta - r ^ beta| ≤ rpowLip beta M * |s - r| := by
    have hdist' : dist (s ^ beta) (r ^ beta) ≤
        (Real.toNNReal (rpowLip beta M) : ℝ) * dist s r := by
      rw [← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at hdist
      exact hdist
    rw [Real.coe_toNNReal _ hL0] at hdist'
    simpa [Real.dist_eq] using hdist'
  by_cases hsr : s = r
  · rw [meanCoefficient, if_pos hsr, abs_of_nonneg
        (mul_nonneg (le_trans zero_le_one hbeta)
          (Real.rpow_nonneg hs.1 _))]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hs.1 hs.2 (by linarith))
      (le_trans zero_le_one hbeta)
  · rw [meanCoefficient, if_neg hsr, abs_div]
    apply (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hsr))).2
    simpa [rpowLip] using hpow
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Set Topology Real
noncomputable section
namespace Chemotaxis.Paper1
theorem frozenElliptic_deriv_comp_add_const
    (p : CMParams) {U : ℝ → ℝ}
    (hU : IsCUnifBdd U) (hU0 : ∀ x, 0 ≤ U x) (a x : ℝ) :
    deriv (frozenElliptic p (fun y => U (y + a))) x =
      deriv (frozenElliptic p U) (x + a) := by
  rw [frozenElliptic_comp_add_const_fun p hU hU0 a]
  exact deriv_comp_add_const (frozenElliptic p U) a x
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
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
/-- Two-term cap-weighted `L²` lift. -/
theorem capWeighted_twoTerm_l2_bounded
    {eta R Cq C0 : ℝ} (hCq : 0 ≤ Cq) (hC0 : 0 ≤ C0)
    {q d out : ℝ → ℝ}
    (hout_cont : Continuous out)
    (hq : Integrable (fun x => capWeight eta R x * |q x| ^ 2))
    (hd : Integrable (fun x => capWeight eta R x * |d x| ^ 2))
    (hpoint : ∀ x, |out x| ≤ Cq * |q x| + C0 * |d x|) :
    Integrable (fun x => (capWeightSqrt eta R x * out x) ^ 2) ∧
      (∫ x : ℝ, (capWeightSqrt eta R x * out x) ^ 2) ≤
        2 * Cq ^ 2 *
            (∫ x : ℝ, capWeight eta R x * |q x| ^ 2) +
          2 * C0 ^ 2 *
            (∫ x : ℝ, capWeight eta R x * |d x| ^ 2) := by
  let qw : ℝ → ℝ := fun x => capWeightSqrt eta R x * q x
  let dw : ℝ → ℝ := fun x => capWeightSqrt eta R x * d x
  let ow : ℝ → ℝ := fun x => capWeightSqrt eta R x * out x
  have hqw : Integrable (fun x => qw x ^ 2) := by
    refine hq.congr (Eventually.of_forall fun x => ?_)
    dsimp [qw]
    exact (capWeightSqrt_mul_sq_eq eta R x (q x)).symm
  have hdw : Integrable (fun x => dw x ^ 2) := by
    refine hd.congr (Eventually.of_forall fun x => ?_)
    dsimp [dw]
    exact (capWeightSqrt_mul_sq_eq eta R x (d x)).symm
  have how_cont : Continuous ow := by
    dsimp [ow]
    exact (capWeightSqrt_continuous eta R).mul hout_cont
  have hpoint_w : ∀ x,
      |ow x| ≤ Cq * |qw x| + C0 * |dw x| := by
    intro x
    have hw : 0 ≤ capWeightSqrt eta R x :=
      (capWeightSqrt_pos eta R x).le
    dsimp [ow, qw, dw]
    rw [abs_mul, abs_of_nonneg hw, abs_mul, abs_of_nonneg hw,
      abs_mul, abs_of_nonneg hw]
    calc
      capWeightSqrt eta R x * |out x| ≤
          capWeightSqrt eta R x * (Cq * |q x| + C0 * |d x|) :=
        mul_le_mul_of_nonneg_left (hpoint x) hw
      _ = Cq * (capWeightSqrt eta R x * |q x|) +
          C0 * (capWeightSqrt eta R x * |d x|) := by ring
  have hpoint_sq : ∀ x, ow x ^ 2 ≤
      2 * Cq ^ 2 * qw x ^ 2 + 2 * C0 ^ 2 * dw x ^ 2 := by
    intro x
    have hrhs : 0 ≤ Cq * |qw x| + C0 * |dw x| :=
      add_nonneg (mul_nonneg hCq (abs_nonneg _))
        (mul_nonneg hC0 (abs_nonneg _))
    have hs := (sq_le_sq₀ (abs_nonneg _) hrhs).2 (hpoint_w x)
    calc
      ow x ^ 2 = |ow x| ^ 2 := (sq_abs _).symm
      _ ≤ (Cq * |qw x| + C0 * |dw x|) ^ 2 := hs
      _ ≤ 2 * ((Cq * |qw x|) ^ 2 + (C0 * |dw x|) ^ 2) := add_sq_le
      _ = 2 * Cq ^ 2 * qw x ^ 2 + 2 * C0 ^ 2 * dw x ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs, sq_abs]
        ring
  have hdom : Integrable (fun x =>
      2 * Cq ^ 2 * qw x ^ 2 + 2 * C0 ^ 2 * dw x ^ 2) :=
    (hqw.const_mul (2 * Cq ^ 2)).add (hdw.const_mul (2 * C0 ^ 2))
  have how : Integrable (fun x => ow x ^ 2) := by
    refine Integrable.mono' hdom (how_cont.pow 2).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hpoint_sq x
  have hqw_eq : (∫ x : ℝ, qw x ^ 2) =
      ∫ x : ℝ, capWeight eta R x * |q x| ^ 2 := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x =>
      capWeightSqrt_mul_sq_eq eta R x (q x)
  have hdw_eq : (∫ x : ℝ, dw x ^ 2) =
      ∫ x : ℝ, capWeight eta R x * |d x| ^ 2 := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x =>
      capWeightSqrt_mul_sq_eq eta R x (d x)
  refine ⟨by simpa only [ow] using how, ?_⟩
  calc
    (∫ x : ℝ, (capWeightSqrt eta R x * out x) ^ 2) =
        ∫ x : ℝ, ow x ^ 2 := by rfl
    _ ≤ ∫ x : ℝ,
        (2 * Cq ^ 2 * qw x ^ 2 + 2 * C0 ^ 2 * dw x ^ 2) :=
      integral_mono how hdom hpoint_sq
    _ = 2 * Cq ^ 2 * (∫ x : ℝ, qw x ^ 2) +
          2 * C0 ^ 2 * (∫ x : ℝ, dw x ^ 2) := by
      rw [integral_add (hqw.const_mul _) (hdw.const_mul _),
        integral_const_mul, integral_const_mul]
    _ = 2 * Cq ^ 2 *
            (∫ x : ℝ, capWeight eta R x * |q x| ^ 2) +
          2 * C0 ^ 2 *
            (∫ x : ℝ, capWeight eta R x * |d x| ^ 2) := by
      rw [hqw_eq, hdw_eq]
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
 theorem isCUnifBdd_sub {f g : ℝ → ℝ}
    (hf : IsCUnifBdd f) (hg : IsCUnifBdd g) :
    IsCUnifBdd (fun x => f x - g x) := by
  refine ⟨hf.1.sub hg.1, ?_⟩
  rcases hf.2 with ⟨Bf, hBf⟩
  rcases hg.2 with ⟨Bg, hBg⟩
  exact ⟨Bf + Bg, fun x => le_trans (abs_sub _ _) (add_le_add (hBf x) (hBg x))⟩
/-- Pointwise-source version tailored to a matched four-profile estimate.
The two input fields can be instantiated by the matched perturbation increment
and by the unshifted perturbation, respectively. -/
theorem capWeight_fourProfile_resolver_commutator_of_pointwise_source_bound
    (p : CMParams) {M eta R CΔ C₀ : ℝ}
    (heta0 : 0 ≤ eta) (heta1 : eta < 1)
    {u₂ u₁ v₂ v₁ delta base : ℝ → ℝ}
    (hu₂ : IsCUnifBdd u₂) (hu₁ : IsCUnifBdd u₁)
    (hv₂ : IsCUnifBdd v₂) (hv₁ : IsCUnifBdd v₁)
    (hu₂_mem : ∀ x, u₂ x ∈ Set.Icc (0 : ℝ) M)
    (hu₁_mem : ∀ x, u₁ x ∈ Set.Icc (0 : ℝ) M)
    (hv₂_mem : ∀ x, v₂ x ∈ Set.Icc (0 : ℝ) M)
    (hv₁_mem : ∀ x, v₁ x ∈ Set.Icc (0 : ℝ) M)
    (hdelta : Integrable (fun x =>
      capWeight eta R x * |delta x| ^ 2))
    (hbase : Integrable (fun x =>
      capWeight eta R x * |base x| ^ 2))
    (hsourcePoint : ∀ x,
      |fourProfilePowerSource p u₂ u₁ v₂ v₁ x| ^ 2 ≤
        CΔ ^ 2 * |delta x| ^ 2 + C₀ ^ 2 * |base x| ^ 2) :
    (Integrable (fun x => capWeight eta R x *
        |fourProfileResolverValue p u₂ u₁ v₂ v₁ x| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x *
        |fourProfileResolverValue p u₂ u₁ v₂ v₁ x| ^ 2) ≤
          (1 / (1 - eta)) ^ 2 *
            (CΔ ^ 2 * (∫ x : ℝ, capWeight eta R x * |delta x| ^ 2) +
              C₀ ^ 2 * (∫ x : ℝ, capWeight eta R x * |base x| ^ 2))) ∧
    (Integrable (fun x => capWeight eta R x *
        |fourProfileResolverGradient p u₂ u₁ v₂ v₁ x| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x *
        |fourProfileResolverGradient p u₂ u₁ v₂ v₁ x| ^ 2) ≤
          (1 / (1 - eta)) ^ 2 *
            (CΔ ^ 2 * (∫ x : ℝ, capWeight eta R x * |delta x| ^ 2) +
              C₀ ^ 2 * (∫ x : ℝ, capWeight eta R x * |base x| ^ 2))) := by
  let s : ℝ → ℝ := fourProfilePowerSource p u₂ u₁ v₂ v₁
  let major : ℝ → ℝ := fun x =>
    CΔ ^ 2 * (capWeight eta R x * |delta x| ^ 2) +
      C₀ ^ 2 * (capWeight eta R x * |base x| ^ 2)
  have hs : IsCUnifBdd s := by
    let s₂₁ : ℝ → ℝ := fun x => u₂ x ^ p.γ - u₁ x ^ p.γ
    let sᵥ₂₁ : ℝ → ℝ := fun x => v₂ x ^ p.γ - v₁ x ^ p.γ
    have hs₂₁ : IsCUnifBdd s₂₁ := by
      dsimp [s₂₁]
      exact rpow_difference_isCUnifBdd p.hγ hu₁ hu₂ hu₁_mem hu₂_mem
    have hsᵥ₂₁ : IsCUnifBdd sᵥ₂₁ := by
      dsimp [sᵥ₂₁]
      exact rpow_difference_isCUnifBdd p.hγ hv₁ hv₂ hv₁_mem hv₂_mem
    change IsCUnifBdd (fun x => s₂₁ x - sᵥ₂₁ x)
    exact isCUnifBdd_sub hs₂₁ hsᵥ₂₁
  have hmajor : Integrable major := by
    dsimp [major]
    exact (hdelta.const_mul (CΔ ^ 2)).add (hbase.const_mul (C₀ ^ 2))
  have hpointWeighted : ∀ x,
      capWeight eta R x * |s x| ^ 2 ≤ major x := by
    intro x
    dsimp [s, major]
    calc
      capWeight eta R x *
          |fourProfilePowerSource p u₂ u₁ v₂ v₁ x| ^ 2 ≤
          capWeight eta R x *
            (CΔ ^ 2 * |delta x| ^ 2 + C₀ ^ 2 * |base x| ^ 2) :=
        mul_le_mul_of_nonneg_left (hsourcePoint x) (capWeight_pos eta R x).le
      _ = CΔ ^ 2 * (capWeight eta R x * |delta x| ^ 2) +
          C₀ ^ 2 * (capWeight eta R x * |base x| ^ 2) := by ring
  have hsource : Integrable (fun x => capWeight eta R x *
      |fourProfilePowerSource p u₂ u₁ v₂ v₁ x| ^ 2) := by
    refine Integrable.mono' hmajor
      (((capWeight_continuous eta R).mul (hs.1.abs.pow 2)).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (capWeight_pos eta R x).le (sq_nonneg _))]
      exact hpointWeighted x
  have hsourceBound :
      (∫ x : ℝ, capWeight eta R x *
        |fourProfilePowerSource p u₂ u₁ v₂ v₁ x| ^ 2) ≤
        CΔ ^ 2 * (∫ x : ℝ, capWeight eta R x * |delta x| ^ 2) +
          C₀ ^ 2 * (∫ x : ℝ, capWeight eta R x * |base x| ^ 2) := by
    calc
      (∫ x : ℝ, capWeight eta R x *
          |fourProfilePowerSource p u₂ u₁ v₂ v₁ x| ^ 2) ≤
          ∫ x : ℝ, major x :=
        integral_mono hsource hmajor hpointWeighted
      _ = CΔ ^ 2 * (∫ x : ℝ, capWeight eta R x * |delta x| ^ 2) +
          C₀ ^ 2 * (∫ x : ℝ, capWeight eta R x * |base x| ^ 2) := by
        dsimp [major]
        rw [integral_add (hdelta.const_mul (CΔ ^ 2))
          (hbase.const_mul (C₀ ^ 2)), integral_const_mul, integral_const_mul]
  exact capWeight_fourProfile_resolver_commutator_of_source_bound
    p heta0 heta1 hu₂ hu₁ hv₂ hv₁
      hu₂_mem hu₁_mem hv₂_mem hv₁_mem hsource hsourceBound
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
/-- Shifting an exact cap-weighted `L²` profile costs only the uniform
exponential ratio factor.  This estimate is independent of the cap radius. -/
theorem capWeight_shift_sq_integrable_and_integral_le
    {eta R d : ℝ} (heta : 0 ≤ eta) {f : ℝ → ℝ}
    (hf : Continuous f)
    (hint : Integrable (fun x : ℝ =>
      capWeight eta R x * |f x| ^ 2)) :
    Integrable (fun x : ℝ =>
        capWeight eta R x * |f (x + d)| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x * |f (x + d)| ^ 2) ≤
        Real.exp (2 * eta * |d|) *
          ∫ x : ℝ, capWeight eta R x * |f x| ^ 2 := by
  let base : ℝ → ℝ := fun x => capWeight eta R x * |f x| ^ 2
  let shiftedWeight : ℝ → ℝ := fun y =>
    capWeight eta R (y - d) * |f y| ^ 2
  let major : ℝ → ℝ := fun y =>
    Real.exp (2 * eta * |d|) * base y
  have hpoint : ∀ y, shiftedWeight y ≤ major y := by
    intro y
    have hcap := capWeight_le_exp_abs_mul heta R (y - d) y
    have habs : |(y - d) - y| = |d| := by
      rw [show (y - d) - y = -d by ring, abs_neg]
    rw [habs] at hcap
    dsimp only [shiftedWeight, major, base]
    calc
      capWeight eta R (y - d) * |f y| ^ 2 ≤
          (Real.exp (2 * eta * |d|) * capWeight eta R y) *
            |f y| ^ 2 :=
        mul_le_mul_of_nonneg_right hcap (sq_nonneg _)
      _ = Real.exp (2 * eta * |d|) *
          (capWeight eta R y * |f y| ^ 2) := by ring
  have hmajor : Integrable major := by
    simpa only [major, base] using
      hint.const_mul (Real.exp (2 * eta * |d|))
  have hshiftedMeas : AEStronglyMeasurable shiftedWeight volume := by
    dsimp only [shiftedWeight]
    exact (((capWeight_continuous eta R).comp
      (continuous_id.sub continuous_const)).mul
        (hf.abs.pow 2)).aestronglyMeasurable
  have hshifted : Integrable shiftedWeight := by
    refine Integrable.mono' hmajor hshiftedMeas ?_
    exact Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (capWeight_pos eta R (y - d)).le (sq_nonneg _))]
      exact hpoint y
  have htarget : Integrable (fun x : ℝ =>
      capWeight eta R x * |f (x + d)| ^ 2) := by
    have hcomp := hshifted.comp_add_right d
    simpa only [shiftedWeight, add_sub_cancel_right] using hcomp
  refine ⟨htarget, ?_⟩
  calc
    (∫ x : ℝ, capWeight eta R x * |f (x + d)| ^ 2) =
        ∫ y : ℝ, shiftedWeight y := by
      have htrans := integral_add_right_eq_self (μ := volume) shiftedWeight d
      simpa only [shiftedWeight, add_sub_cancel_right] using htrans
    _ ≤ ∫ y : ℝ, major y := integral_mono hshifted hmajor hpoint
    _ = Real.exp (2 * eta * |d|) *
          ∫ x : ℝ, capWeight eta R x * |f x| ^ 2 := by
      rw [integral_const_mul]
end Chemotaxis.Paper1
end
end

section
noncomputable section
namespace Chemotaxis.Paper1
/-- Exact matched-secant identity for two pairs of profiles. -/
theorem four_profile_power_sub_identity
    (beta a2 b2 a1 b1 : ℝ) :
    (a2 ^ beta - b2 ^ beta) - (a1 ^ beta - b1 ^ beta) =
      meanCoefficient beta a2 a1 *
          ((a2 - b2) - (a1 - b1)) +
        (meanCoefficient beta a2 a1 -
            meanCoefficient beta b2 b1) * (b2 - b1) := by
  have ha := meanCoefficient_mul_sub beta a2 a1
  have hb := meanCoefficient_mul_sub beta b2 b1
  calc
    (a2 ^ beta - b2 ^ beta) - (a1 ^ beta - b1 ^ beta) =
        (a2 ^ beta - a1 ^ beta) - (b2 ^ beta - b1 ^ beta) := by ring
    _ = meanCoefficient beta a2 a1 * (a2 - a1) -
          meanCoefficient beta b2 b1 * (b2 - b1) := by rw [ha, hb]
    _ = meanCoefficient beta a2 a1 *
          ((a2 - b2) - (a1 - b1)) +
        (meanCoefficient beta a2 a1 -
          meanCoefficient beta b2 b1) * (b2 - b1) := by ring
/-- Matched four-profile finite-difference estimate for `1 < m < 2`.
The lower-order term is linear in the perturbation because the reference
increment is controlled relative to the positive reference segment. -/
theorem four_profile_power_quotient_bound
    {m M B h a2 b2 a1 b1 : ℝ}
    (hm1 : 1 < m) (hm2 : m < 2)
    (hM : 0 ≤ M) (hB : 0 ≤ B)
    (ha2 : a2 ∈ Set.Icc (0 : ℝ) M)
    (hb2 : b2 ∈ Set.Icc (0 : ℝ) M)
    (ha1 : a1 ∈ Set.Icc (0 : ℝ) M)
    (hb1 : b1 ∈ Set.Icc (0 : ℝ) M)
    (hb2pos : 0 < b2) (hb1pos : 0 < b1)
    (hrelative : ∀ tau ∈ Set.Icc (0 : ℝ) 1,
      |(b2 - b1) / h| ≤ B * (tau * b2 + (1 - tau) * b1)) :
    |((a2 ^ m - b2 ^ m) - (a1 ^ m - b1 ^ m)) / h| ≤
      m * M ^ (m - 1) *
          |((a2 - b2) - (a1 - b1)) / h| +
        m * B * M ^ (m - 1) * (|a1 - b1| + |a2 - b2|) := by
  have hm : 1 ≤ m := hm1.le
  have hm0 : 0 ≤ m := le_trans zero_le_one hm
  have hMq0 : 0 ≤ M ^ (m - 1) := Real.rpow_nonneg hM _
  have hA := meanCoefficient_abs_le
    (beta := m) (M := M) (s := a2) (r := a1) hm hM ha2 ha1
  have hsec := four_profile_secant_relative_increment_bound
    hm1 hm2 hM hB ha2 hb2 ha1 hb1 hb2pos hb1pos hrelative
  have hid := four_profile_power_sub_identity m a2 b2 a1 b1
  have hquot :
      ((a2 ^ m - b2 ^ m) - (a1 ^ m - b1 ^ m)) / h =
        meanCoefficient m a2 a1 *
            (((a2 - b2) - (a1 - b1)) / h) +
          (meanCoefficient m a2 a1 -
              meanCoefficient m b2 b1) * ((b2 - b1) / h) := by
    rw [hid]
    ring
  rw [hquot]
  calc
    |meanCoefficient m a2 a1 *
          (((a2 - b2) - (a1 - b1)) / h) +
        (meanCoefficient m a2 a1 -
            meanCoefficient m b2 b1) * ((b2 - b1) / h)|
        ≤ |meanCoefficient m a2 a1 *
              (((a2 - b2) - (a1 - b1)) / h)| +
            |(meanCoefficient m a2 a1 -
                meanCoefficient m b2 b1) * ((b2 - b1) / h)| :=
          abs_add_le _ _
    _ = |meanCoefficient m a2 a1| *
            |((a2 - b2) - (a1 - b1)) / h| +
          |meanCoefficient m a2 a1 -
              meanCoefficient m b2 b1| * |(b2 - b1) / h| := by
        rw [abs_mul, abs_mul]
    _ ≤ (m * M ^ (m - 1)) *
            |((a2 - b2) - (a1 - b1)) / h| +
          m * B * M ^ (m - 1) * (|a1 - b1| + |a2 - b2|) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_right hA (abs_nonneg _)) hsec
/-- Matched four-profile quotient estimate in the `m ≥ 2` branch. -/
theorem four_profile_power_quotient_bound_of_two_le
    {m M DU h a2 b2 a1 b1 : ℝ}
    (hm2 : 2 ≤ m) (hM : 0 ≤ M) (hDU : 0 ≤ DU)
    (ha2 : a2 ∈ Set.Icc (0 : ℝ) M)
    (hb2 : b2 ∈ Set.Icc (0 : ℝ) M)
    (ha1 : a1 ∈ Set.Icc (0 : ℝ) M)
    (hb1 : b1 ∈ Set.Icc (0 : ℝ) M)
    (hbase : |(b2 - b1) / h| ≤ DU) :
    |((a2 ^ m - b2 ^ m) - (a1 ^ m - b1 ^ m)) / h| ≤
      m * M ^ (m - 1) *
          |((a2 - b2) - (a1 - b1)) / h| +
        (m * (m - 1) * M ^ (m - 2) * DU) *
          (|a1 - b1| + |a2 - b2|) := by
  have _ := hDU
  have hm : 1 ≤ m := by linarith
  have hm0 : 0 ≤ m := by linarith
  have hA := meanCoefficient_abs_le
    (beta := m) (M := M) (s := a2) (r := a1) hm hM ha2 ha1
  have hsec := four_profile_secant_difference_bound_of_two_le
    hm2 hM ha2 hb2 ha1 hb1
  have hsecUpper0 :
      0 ≤ m * (m - 1) * M ^ (m - 2) *
        (|a1 - b1| + |a2 - b2|) := by
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg hm0 (by linarith))
        (Real.rpow_nonneg hM _))
      (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have hid := four_profile_power_sub_identity m a2 b2 a1 b1
  have hquot :
      ((a2 ^ m - b2 ^ m) - (a1 ^ m - b1 ^ m)) / h =
        meanCoefficient m a2 a1 *
            (((a2 - b2) - (a1 - b1)) / h) +
          (meanCoefficient m a2 a1 -
              meanCoefficient m b2 b1) * ((b2 - b1) / h) := by
    rw [hid]
    ring
  rw [hquot]
  calc
    |meanCoefficient m a2 a1 *
          (((a2 - b2) - (a1 - b1)) / h) +
        (meanCoefficient m a2 a1 -
            meanCoefficient m b2 b1) * ((b2 - b1) / h)|
        ≤ |meanCoefficient m a2 a1| *
              |((a2 - b2) - (a1 - b1)) / h| +
            |meanCoefficient m a2 a1 -
                meanCoefficient m b2 b1| * |(b2 - b1) / h| := by
          rw [← abs_mul, ← abs_mul]
          exact abs_add_le _ _
    _ ≤ (m * M ^ (m - 1)) *
            |((a2 - b2) - (a1 - b1)) / h| +
          (m * (m - 1) * M ^ (m - 2) *
            (|a1 - b1| + |a2 - b2|)) * DU := by
        exact add_le_add
          (mul_le_mul_of_nonneg_right hA (abs_nonneg _))
          (mul_le_mul hsec hbase (abs_nonneg _)
            hsecUpper0)
    _ = m * M ^ (m - 1) *
            |((a2 - b2) - (a1 - b1)) / h| +
          (m * (m - 1) * M ^ (m - 2) * DU) *
            (|a1 - b1| + |a2 - b2|) := by ring
/-- At `m = 1`, the matched power quotient is exactly the perturbation
difference quotient. -/
theorem four_profile_power_quotient_eq_of_m_eq_one
    {m h a2 b2 a1 b1 : ℝ} (hm : m = 1) :
    ((a2 ^ m - b2 ^ m) - (a1 ^ m - b1 ^ m)) / h =
      ((a2 - b2) - (a1 - b1)) / h := by
  subst m
  simp only [Real.rpow_one]
/-- Unified matched four-profile power quotient estimate for every `m ≥ 1`.
The subquadratic branch consumes the relative wave-increment estimate; the
superquadratic branch only consumes an absolute wave quotient bound. -/
theorem four_profile_power_quotient_bound_of_one_le
    {m M Brel DU h a2 b2 a1 b1 : ℝ}
    (hm : 1 ≤ m) (hM : 0 ≤ M) (hBrel : 0 ≤ Brel) (hDU : 0 ≤ DU)
    (ha2 : a2 ∈ Set.Icc (0 : ℝ) M)
    (hb2 : b2 ∈ Set.Icc (0 : ℝ) M)
    (ha1 : a1 ∈ Set.Icc (0 : ℝ) M)
    (hb1 : b1 ∈ Set.Icc (0 : ℝ) M)
    (hb2pos : 0 < b2) (hb1pos : 0 < b1)
    (hbase : |(b2 - b1) / h| ≤ DU)
    (hrelative : ∀ tau ∈ Set.Icc (0 : ℝ) 1,
      |(b2 - b1) / h| ≤
        Brel * (tau * b2 + (1 - tau) * b1)) :
    |((a2 ^ m - b2 ^ m) - (a1 ^ m - b1 ^ m)) / h| ≤
      m * M ^ (m - 1) *
          |((a2 - b2) - (a1 - b1)) / h| +
        (if m < 2 then m * Brel * M ^ (m - 1)
          else m * (m - 1) * M ^ (m - 2) * DU) *
          (|a1 - b1| + |a2 - b2|) := by
  by_cases hmone : m = 1
  · have heq := four_profile_power_quotient_eq_of_m_eq_one
      (h := h) (a2 := a2) (b2 := b2) (a1 := a1) (b1 := b1) hmone
    subst m
    rw [heq]
    simp only [sub_self, Real.rpow_zero, one_mul, mul_one,
      if_pos (by norm_num : (1 : ℝ) < 2)]
    exact le_add_of_nonneg_right <|
      mul_nonneg hBrel (add_nonneg (abs_nonneg _) (abs_nonneg _))
  · have hm1 : 1 < m := lt_of_le_of_ne hm (Ne.symm hmone)
    by_cases hmlt : m < 2
    · rw [if_pos hmlt]
      exact four_profile_power_quotient_bound
        hm1 hmlt hM hBrel ha2 hb2 ha1 hb1 hb2pos hb1pos hrelative
    · have hm2 : 2 ≤ m := le_of_not_gt hmlt
      rw [if_neg hmlt]
      exact four_profile_power_quotient_bound_of_two_le
        hm2 hM hDU ha2 hb2 ha1 hb1 hbase
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
/-- Scaled four-profile resolver-gradient estimate.  This is the quotient
form needed after spatial differencing; the denominator cancels exactly and
does not enter the final constant. -/
theorem capWeight_fourProfile_resolverGradient_quotient_l2_bounded
    (p : CMParams) {M eta R Cq Cw h : ℝ}
    (heta0 : 0 ≤ eta) (heta1 : eta < 1) (hh : h ≠ 0)
    {a2 a1 b2 b1 q w : ℝ → ℝ}
    (ha2 : IsCUnifBdd a2) (ha1 : IsCUnifBdd a1)
    (hb2 : IsCUnifBdd b2) (hb1 : IsCUnifBdd b1)
    (ha2_mem : ∀ x, a2 x ∈ Set.Icc (0 : ℝ) M)
    (ha1_mem : ∀ x, a1 x ∈ Set.Icc (0 : ℝ) M)
    (hb2_mem : ∀ x, b2 x ∈ Set.Icc (0 : ℝ) M)
    (hb1_mem : ∀ x, b1 x ∈ Set.Icc (0 : ℝ) M)
    (hq : Integrable (fun x => capWeight eta R x * |q x| ^ 2))
    (hw : Integrable (fun x => capWeight eta R x * |w x| ^ 2))
    (hsource : ∀ x,
      |fourProfilePowerSource p a2 a1 b2 b1 x / h| ^ 2 ≤
        Cq ^ 2 * |q x| ^ 2 + Cw ^ 2 * |w x| ^ 2) :
    Integrable (fun x => capWeight eta R x *
        |fourProfileResolverGradient p a2 a1 b2 b1 x / h| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x *
          |fourProfileResolverGradient p a2 a1 b2 b1 x / h| ^ 2) ≤
        (1 / (1 - eta)) ^ 2 *
          (Cq ^ 2 * (∫ x : ℝ, capWeight eta R x * |q x| ^ 2) +
            Cw ^ 2 * (∫ x : ℝ, capWeight eta R x * |w x| ^ 2)) := by
  have hsourceRaw : ∀ x,
      |fourProfilePowerSource p a2 a1 b2 b1 x| ^ 2 ≤
        (|h| * Cq) ^ 2 * |q x| ^ 2 +
          (|h| * Cw) ^ 2 * |w x| ^ 2 := by
    intro x
    have hmul := mul_le_mul_of_nonneg_left (hsource x) (sq_nonneg h)
    calc
      |fourProfilePowerSource p a2 a1 b2 b1 x| ^ 2 =
          h ^ 2 * |fourProfilePowerSource p a2 a1 b2 b1 x / h| ^ 2 := by
        rw [abs_div, div_pow, sq_abs h]
        field_simp
      _ ≤ h ^ 2 * (Cq ^ 2 * |q x| ^ 2 + Cw ^ 2 * |w x| ^ 2) := hmul
      _ = (|h| * Cq) ^ 2 * |q x| ^ 2 +
          (|h| * Cw) ^ 2 * |w x| ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs h]
        ring_nf
  have hraw := capWeight_fourProfile_resolver_commutator_of_pointwise_source_bound
    p heta0 heta1 ha2 ha1 hb2 hb1
      ha2_mem ha1_mem hb2_mem hb1_mem hq hw hsourceRaw
  have hgrad := hraw.2
  have hint : Integrable (fun x => capWeight eta R x *
      |fourProfileResolverGradient p a2 a1 b2 b1 x / h| ^ 2) := by
    have hs := hgrad.1.const_mul (h⁻¹ ^ 2)
    refine hs.congr (Eventually.of_forall fun x => ?_)
    change h⁻¹ ^ 2 * (capWeight eta R x *
        |fourProfileResolverGradient p a2 a1 b2 b1 x| ^ 2) =
      capWeight eta R x *
        |fourProfileResolverGradient p a2 a1 b2 b1 x / h| ^ 2
    rw [abs_div, div_pow, sq_abs h]
    field_simp
  refine ⟨hint, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hgrad.2 (sq_nonneg h⁻¹)
  calc
    (∫ x : ℝ, capWeight eta R x *
        |fourProfileResolverGradient p a2 a1 b2 b1 x / h| ^ 2) =
        h⁻¹ ^ 2 * (∫ x : ℝ, capWeight eta R x *
          |fourProfileResolverGradient p a2 a1 b2 b1 x| ^ 2) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      rw [abs_div, div_pow, sq_abs h]
      ring
    _ ≤ h⁻¹ ^ 2 * ((1 / (1 - eta)) ^ 2 *
        ((|h| * Cq) ^ 2 *
            (∫ x : ℝ, capWeight eta R x * |q x| ^ 2) +
          (|h| * Cw) ^ 2 *
            (∫ x : ℝ, capWeight eta R x * |w x| ^ 2))) := hmul
    _ = (1 / (1 - eta)) ^ 2 *
        (Cq ^ 2 * (∫ x : ℝ, capWeight eta R x * |q x| ^ 2) +
          Cw ^ 2 * (∫ x : ℝ, capWeight eta R x * |w x| ^ 2)) := by
      rw [mul_pow, mul_pow, sq_abs]
      field_simp
/-- The two perturbation endpoints which occur in a matched spatial
increment are cap-square integrable, with only the usual translation cost. -/
theorem capWeight_shifted_perturbationSum_l2_bounded
    {eta R h : ℝ} (heta : 0 ≤ eta)
    {u U : ℝ → ℝ} (hu : Continuous u) (hU : Continuous U)
    (hW : Integrable (fun x : ℝ =>
      capWeight eta R x * |u x - U x| ^ 2)) :
    Integrable (fun x : ℝ => capWeight eta R x *
        |fourProfilePerturbationSum
          (fun y => u (y + h)) (fun y => U (y + h)) u U x| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x *
          |fourProfilePerturbationSum
            (fun y => u (y + h)) (fun y => U (y + h)) u U x| ^ 2) ≤
        2 * (1 + Real.exp (2 * eta * |h|)) *
          ∫ x : ℝ, capWeight eta R x * |u x - U x| ^ 2 := by
  let w : ℝ → ℝ := fun x => u x - U x
  let ws : ℝ → ℝ := fun x => w (x + h)
  let out : ℝ → ℝ := fun x => |w x| + |ws x|
  have hw : Continuous w := hu.sub hU
  have hshift := capWeight_shift_sq_integrable_and_integral_le
    (eta := eta) (R := R) (d := h) heta hw
      (by simpa only [w] using hW)
  have hout : Continuous out := hw.abs.add
    (hw.comp (continuous_id.add continuous_const)).abs
  have hcore := capWeighted_twoTerm_l2_bounded
    (eta := eta) (R := R) (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) ≤ 1) hout
      (by simpa only [w] using hW)
      (by simpa only [ws, w] using hshift.1)
      (fun x => by
        dsimp [out, ws, w]
        rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)),
          one_mul, one_mul])
  have hcore_int : Integrable (fun x : ℝ =>
      capWeight eta R x * |out x| ^ 2) := by
    refine hcore.1.congr (Eventually.of_forall fun x => ?_)
    exact capWeightSqrt_mul_sq_eq eta R x (out x)
  refine ⟨by simpa only [out, w, ws,
      fourProfilePerturbationSum] using hcore_int, ?_⟩
  have hcore_le :
      (∫ x : ℝ, capWeight eta R x * |out x| ^ 2) ≤
        2 * (∫ x : ℝ, capWeight eta R x * |w x| ^ 2) +
          2 * ∫ x : ℝ, capWeight eta R x * |ws x| ^ 2 := by
    calc
      (∫ x : ℝ, capWeight eta R x * |out x| ^ 2) =
          ∫ x : ℝ, (capWeightSqrt eta R x * out x) ^ 2 := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x =>
          (capWeightSqrt_mul_sq_eq eta R x (out x)).symm
      _ ≤ 2 * 1 ^ 2 *
            (∫ x : ℝ, capWeight eta R x * |w x| ^ 2) +
          2 * 1 ^ 2 *
            ∫ x : ℝ, capWeight eta R x * |ws x| ^ 2 := hcore.2
      _ = _ := by norm_num
  change (∫ x : ℝ, capWeight eta R x * |out x| ^ 2) ≤ _
  calc
    (∫ x : ℝ, capWeight eta R x * |out x| ^ 2) ≤
        2 * (∫ x : ℝ, capWeight eta R x * |w x| ^ 2) +
          2 * ∫ x : ℝ, capWeight eta R x * |ws x| ^ 2 := hcore_le
    _ ≤ 2 * (∫ x : ℝ, capWeight eta R x * |w x| ^ 2) +
          2 * (Real.exp (2 * eta * |h|) *
            ∫ x : ℝ, capWeight eta R x * |w x| ^ 2) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (by simpa only [ws, w] using hshift.2) (by norm_num))
    _ = 2 * (1 + Real.exp (2 * eta * |h|)) *
          ∫ x : ℝ, capWeight eta R x * |w x| ^ 2 := by ring
    _ = _ := by rfl
/-- Translation covariance plus the elliptic equation give the uniform
wave-resolver spatial quotient coefficient used by the matched flux bound. -/
theorem frozenElliptic_deriv_shift_quotient_abs_le
    (p : CMParams) {M h : ℝ} (hM : 0 ≤ M) (hh : h ≠ 0)
    {U : ℝ → ℝ} (hU : IsCUnifBdd U)
    (hU_mem : ∀ x, U x ∈ Set.Icc (0 : ℝ) M) :
    ∀ x,
      |(deriv (frozenElliptic p (fun y => U (y + h))) x -
          deriv (frozenElliptic p U) x) / h| ≤ 2 * M ^ p.γ := by
  intro x
  rw [frozenElliptic_deriv_comp_add_const p hU
    (fun y => (hU_mem y).1) h x, abs_div]
  have hlip := (frozenElliptic_deriv_lipschitz_of_Icc
    p hM hU hU_mem).dist_le_mul (x + h) x
  have hdist : dist (x + h) x = |h| := by
    rw [Real.dist_eq]
    congr 1
    ring
  rw [hdist, Real.coe_toNNReal _ (mul_nonneg (by norm_num)
    (Real.rpow_nonneg hM _))] at hlip
  have hhabs : 0 < |h| := abs_pos.mpr hh
  calc
    |deriv (frozenElliptic p U) (x + h) -
        deriv (frozenElliptic p U) x| / |h| ≤
        (2 * M ^ p.γ * |h|) / |h| :=
      div_le_div_of_nonneg_right hlip hhabs.le
    _ = 2 * M ^ p.γ := by field_simp
/-- Cap-square lift of the pointwise matched four-profile flux estimate. -/
theorem capWeighted_fourProfileFluxQuotient_l2_bounded
    (p : CMParams) {M Brel DU eta R h : ℝ}
    (hM : 0 ≤ M) (hBrel : 0 ≤ Brel) (hDU : 0 ≤ DU) (hh : h ≠ 0)
    {a2 b2 a1 b1 : ℝ → ℝ}
    (ha2 : IsCUnifBdd a2) (hb2 : IsCUnifBdd b2)
    (ha1 : IsCUnifBdd a1) (hb1 : IsCUnifBdd b1)
    (ha2_mem : ∀ x, a2 x ∈ Set.Icc (0 : ℝ) M)
    (hb2_mem : ∀ x, b2 x ∈ Set.Icc (0 : ℝ) M)
    (ha1_mem : ∀ x, a1 x ∈ Set.Icc (0 : ℝ) M)
    (hb1_mem : ∀ x, b1 x ∈ Set.Icc (0 : ℝ) M)
    (hb2pos : ∀ x, 0 < b2 x) (hb1pos : ∀ x, 0 < b1 x)
    (hbase : ∀ x, |(b2 x - b1 x) / h| ≤ DU)
    (hbase_resolver : ∀ x,
      |(deriv (frozenElliptic p b2) x -
        deriv (frozenElliptic p b1) x) / h| ≤ 2 * M ^ p.γ)
    (hrelative : ∀ x, ∀ tau ∈ Set.Icc (0 : ℝ) 1,
      |(b2 x - b1 x) / h| ≤
        Brel * (tau * b2 x + (1 - tau) * b1 x))
    (hq : Integrable (fun x => capWeight eta R x *
      |fourProfilePerturbationQuotient h a2 b2 a1 b1 x| ^ 2))
    (hwsum : Integrable (fun x => capWeight eta R x *
      |fourProfilePerturbationSum a2 b2 a1 b1 x| ^ 2))
    (hD2 : Integrable (fun x => capWeight eta R x *
      |deriv (frozenElliptic p a2) x -
        deriv (frozenElliptic p b2) x| ^ 2))
    (hG : Integrable (fun x => capWeight eta R x *
      |fourProfileResolverGradient p a2 a1 b2 b1 x / h| ^ 2)) :
    Integrable (fun x =>
        (capWeightSqrt eta R x *
          fourProfileFluxQuotient p h a2 b2 a1 b1 x) ^ 2) ∧
      (∫ x : ℝ, (capWeightSqrt eta R x *
          fourProfileFluxQuotient p h a2 b2 a1 b1 x) ^ 2) ≤
        4 * ((3 * M ^ p.γ * fourProfilePowerLinearConstant p.m M) ^ 2 *
            (∫ x : ℝ, capWeight eta R x *
              |fourProfilePerturbationQuotient h a2 b2 a1 b1 x| ^ 2) +
          (3 * M ^ p.γ * fourProfilePowerLowerConstant p.m M Brel DU +
              2 * M ^ p.γ * fourProfilePowerLinearConstant p.m M) ^ 2 *
            (∫ x : ℝ, capWeight eta R x *
              |fourProfilePerturbationSum a2 b2 a1 b1 x| ^ 2) +
          (fourProfilePowerLinearConstant p.m M * DU) ^ 2 *
            (∫ x : ℝ, capWeight eta R x *
              |deriv (frozenElliptic p a2) x -
                deriv (frozenElliptic p b2) x| ^ 2) +
          (M ^ p.m) ^ 2 *
            ∫ x : ℝ, capWeight eta R x *
              |fourProfileResolverGradient p a2 a1 b2 b1 x / h| ^ 2) := by
  let q : ℝ → ℝ := fourProfilePerturbationQuotient h a2 b2 a1 b1
  let w : ℝ → ℝ := fourProfilePerturbationSum a2 b2 a1 b1
  let d : ℝ → ℝ := fun x => deriv (frozenElliptic p a2) x -
    deriv (frozenElliptic p b2) x
  let g : ℝ → ℝ := fun x =>
    fourProfileResolverGradient p a2 a1 b2 b1 x / h
  let out : ℝ → ℝ := fourProfileFluxQuotient p h a2 b2 a1 b1
  let Cq : ℝ := 3 * M ^ p.γ * fourProfilePowerLinearConstant p.m M
  let Cw : ℝ := 3 * M ^ p.γ *
      fourProfilePowerLowerConstant p.m M Brel DU +
    2 * M ^ p.γ * fourProfilePowerLinearConstant p.m M
  let Cd : ℝ := fourProfilePowerLinearConstant p.m M * DU
  let Cg : ℝ := M ^ p.m
  have hAm : 0 ≤ fourProfilePowerLinearConstant p.m M := by
    exact mul_nonneg (le_trans zero_le_one p.hm) (Real.rpow_nonneg hM _)
  have hCm : 0 ≤ fourProfilePowerLowerConstant p.m M Brel DU := by
    dsimp [fourProfilePowerLowerConstant]
    split_ifs
    · exact mul_nonneg
        (mul_nonneg (le_trans zero_le_one p.hm) hBrel)
        (Real.rpow_nonneg hM _)
    · have hm1 : 0 ≤ p.m - 1 := by linarith [p.hm]
      exact mul_nonneg
        (mul_nonneg
          (mul_nonneg (le_trans zero_le_one p.hm) hm1)
          (Real.rpow_nonneg hM _)) hDU
  have hCq : 0 ≤ Cq := by dsimp [Cq]; positivity
  have hCw : 0 ≤ Cw := by dsimp [Cw]; positivity
  have hCd : 0 ≤ Cd := by dsimp [Cd]; positivity
  have hCg : 0 ≤ Cg := by dsimp [Cg]; positivity
  have hflux (f : ℝ → ℝ) (hf : IsCUnifBdd f)
      (hfmem : ∀ x, f x ∈ Set.Icc (0 : ℝ) M) :
      Continuous (fun x => f x ^ p.m * deriv (frozenElliptic p f) x) := by
    exact (hf.1.rpow_const (fun _ => Or.inr (le_trans zero_le_one p.hm))).mul
      ((frozenElliptic_deriv_lipschitz_of_Icc p hM hf hfmem).continuous)
  have hout : Continuous out := by
    dsimp [out, fourProfileFluxQuotient]
    exact (((hflux a2 ha2 ha2_mem).sub (hflux b2 hb2 hb2_mem)).sub
      ((hflux a1 ha1 ha1_mem).sub (hflux b1 hb1 hb1_mem))).div_const h
  have hpoint : ∀ x, |out x| ≤
      Cq * |q x| + Cw * |w x| + Cd * |d x| + Cg * |g x| := by
    intro x
    have hw0 : 0 ≤ fourProfilePerturbationSum a2 b2 a1 b1 x :=
      add_nonneg (abs_nonneg _) (abs_nonneg _)
    simpa only [out, q, w, d, g, Cq, Cw, Cd, Cg,
      abs_of_nonneg hw0] using
      fourProfileFluxQuotient_abs_le p hM hBrel hDU hh
        ha2 hb2 ha2_mem hb2_mem ha1_mem hb1_mem
        hb2pos hb1pos hbase hbase_resolver hrelative x
  simpa only [out, q, w, d, g, Cq, Cw, Cd, Cg] using
    capWeighted_fourTerm_l2_bounded hCq hCw hCd hCg hout hq hwsum hD2 hG hpoint
/-- The matched power quotient supplies the four-profile resolver quotient
with a perturbation-only cap-square bound. -/
theorem capWeight_fourProfileResolverGradient_quotient_l2_bounded_of_matched_power
    (p : CMParams) {M Brel DU eta R h : ℝ}
    (hM : 0 ≤ M) (hBrel : 0 ≤ Brel) (hDU : 0 ≤ DU)
    (heta0 : 0 ≤ eta) (heta1 : eta < 1) (hh : h ≠ 0)
    {a2 b2 a1 b1 : ℝ → ℝ}
    (ha2 : IsCUnifBdd a2) (hb2 : IsCUnifBdd b2)
    (ha1 : IsCUnifBdd a1) (hb1 : IsCUnifBdd b1)
    (ha2_mem : ∀ x, a2 x ∈ Set.Icc (0 : ℝ) M)
    (hb2_mem : ∀ x, b2 x ∈ Set.Icc (0 : ℝ) M)
    (ha1_mem : ∀ x, a1 x ∈ Set.Icc (0 : ℝ) M)
    (hb1_mem : ∀ x, b1 x ∈ Set.Icc (0 : ℝ) M)
    (hb2pos : ∀ x, 0 < b2 x) (hb1pos : ∀ x, 0 < b1 x)
    (hbase : ∀ x, |(b2 x - b1 x) / h| ≤ DU)
    (hrelative : ∀ x, ∀ tau ∈ Set.Icc (0 : ℝ) 1,
      |(b2 x - b1 x) / h| ≤
        Brel * (tau * b2 x + (1 - tau) * b1 x))
    (hq : Integrable (fun x => capWeight eta R x *
      |fourProfilePerturbationQuotient h a2 b2 a1 b1 x| ^ 2))
    (hwsum : Integrable (fun x => capWeight eta R x *
      |fourProfilePerturbationSum a2 b2 a1 b1 x| ^ 2)) :
    Integrable (fun x => capWeight eta R x *
        |fourProfileResolverGradient p a2 a1 b2 b1 x / h| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x *
          |fourProfileResolverGradient p a2 a1 b2 b1 x / h| ^ 2) ≤
        (1 / (1 - eta)) ^ 2 *
          ((2 * fourProfilePowerLinearConstant p.γ M) ^ 2 *
              (∫ x : ℝ, capWeight eta R x *
                |fourProfilePerturbationQuotient h a2 b2 a1 b1 x| ^ 2) +
            (2 * fourProfilePowerLowerConstant p.γ M Brel DU) ^ 2 *
              ∫ x : ℝ, capWeight eta R x *
                |fourProfilePerturbationSum a2 b2 a1 b1 x| ^ 2) := by
  let q : ℝ → ℝ := fourProfilePerturbationQuotient h a2 b2 a1 b1
  let w : ℝ → ℝ := fourProfilePerturbationSum a2 b2 a1 b1
  let Ag : ℝ := fourProfilePowerLinearConstant p.γ M
  let Cg : ℝ := fourProfilePowerLowerConstant p.γ M Brel DU
  have hAg : 0 ≤ Ag := by
    dsimp [Ag, fourProfilePowerLinearConstant]
    exact mul_nonneg (le_trans zero_le_one p.hγ) (Real.rpow_nonneg hM _)
  have hCg : 0 ≤ Cg := by
    dsimp [Cg, fourProfilePowerLowerConstant]
    split_ifs
    · exact mul_nonneg
        (mul_nonneg (le_trans zero_le_one p.hγ) hBrel)
        (Real.rpow_nonneg hM _)
    · have hg1 : 0 ≤ p.γ - 1 := by linarith [p.hγ]
      exact mul_nonneg
        (mul_nonneg
          (mul_nonneg (le_trans zero_le_one p.hγ) hg1)
          (Real.rpow_nonneg hM _)) hDU
  have hsourcePoint : ∀ x,
      |fourProfilePowerSource p a2 a1 b2 b1 x / h| ^ 2 ≤
        (2 * Ag) ^ 2 * |q x| ^ 2 + (2 * Cg) ^ 2 * |w x| ^ 2 := by
    intro x
    have hp := four_profile_power_quotient_bound_of_one_le
      p.hγ hM hBrel hDU (ha2_mem x) (hb2_mem x)
        (ha1_mem x) (hb1_mem x) (hb2pos x) (hb1pos x)
        (hbase x) (hrelative x)
    have hsrcEq : fourProfilePowerSource p a2 a1 b2 b1 x / h =
        ((a2 x ^ p.γ - b2 x ^ p.γ) -
          (a1 x ^ p.γ - b1 x ^ p.γ)) / h := by
      dsimp [fourProfilePowerSource]
      ring
    have hw0 : 0 ≤ w x := by
      dsimp [w, fourProfilePerturbationSum]
      exact add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hp' : |fourProfilePowerSource p a2 a1 b2 b1 x / h| ≤
        Ag * |q x| + Cg * |w x| := by
      rw [hsrcEq]
      have hsimpa := hp; simp only [Ag, Cg, q, w, abs_of_nonneg hw0,
        fourProfilePowerLinearConstant,
        fourProfilePowerLowerConstant] at hsimpa ⊢; exact hsimpa
    have hrhs0 : 0 ≤ Ag * |q x| + Cg * |w x| :=
      add_nonneg (mul_nonneg hAg (abs_nonneg _))
        (mul_nonneg hCg (abs_nonneg _))
    have hs := (sq_le_sq₀ (abs_nonneg _) hrhs0).2 hp'
    calc
      |fourProfilePowerSource p a2 a1 b2 b1 x / h| ^ 2 ≤
          (Ag * |q x| + Cg * |w x|) ^ 2 := hs
      _ ≤ 2 * ((Ag * |q x|) ^ 2 + (Cg * |w x|) ^ 2) := add_sq_le
      _ ≤ (2 * Ag) ^ 2 * |q x| ^ 2 +
          (2 * Cg) ^ 2 * |w x| ^ 2 := by
        have hq2 : 0 ≤ (Ag * |q x|) ^ 2 := sq_nonneg _
        have hw2 : 0 ≤ (Cg * |w x|) ^ 2 := sq_nonneg _
        rw [mul_pow, mul_pow]
        nlinarith
  simpa only [q, w, Ag, Cg] using
    capWeight_fourProfile_resolverGradient_quotient_l2_bounded
      p heta0 heta1 hh ha2 ha1 hb2 hb1
        ha2_mem ha1_mem hb2_mem hb1_mem hq hwsum hsourcePoint
/-- The genuine shifted four-profile flux quotient is cap-square integrable
from perturbation value and perturbation-quotient data alone.  In particular,
no cap-square integrability of the wave quotient is assumed. -/
theorem capWeighted_shiftedFourProfileFluxQuotient_l2_bounded
    (p : CMParams) {M Brel DU eta R h : ℝ}
    (hM : 0 ≤ M) (hBrel : 0 ≤ Brel) (hDU : 0 ≤ DU)
    (heta0 : 0 ≤ eta) (heta1 : eta < 1) (hh : h ≠ 0)
    {u U : ℝ → ℝ}
    (hu : IsCUnifBdd u) (hU : IsCUnifBdd U)
    (hu_mem : ∀ x, u x ∈ Set.Icc (0 : ℝ) M)
    (hU_mem : ∀ x, U x ∈ Set.Icc (0 : ℝ) M)
    (hUpos : ∀ x, 0 < U x)
    (hbase : ∀ x, |(U (x + h) - U x) / h| ≤ DU)
    (hrelative : ∀ x, ∀ tau ∈ Set.Icc (0 : ℝ) 1,
      |(U (x + h) - U x) / h| ≤
        Brel * (tau * U (x + h) + (1 - tau) * U x))
    (hW : Integrable (fun x => capWeight eta R x * |u x - U x| ^ 2))
    (hQ : Integrable (fun x => capWeight eta R x *
      |fourProfilePerturbationQuotient h
        (fun y => u (y + h)) (fun y => U (y + h)) u U x| ^ 2)) :
    Integrable (fun x => (capWeightSqrt eta R x *
        fourProfileFluxQuotient p h
          (fun y => u (y + h)) (fun y => U (y + h)) u U x) ^ 2) ∧
      (∫ x : ℝ, (capWeightSqrt eta R x *
          fourProfileFluxQuotient p h
            (fun y => u (y + h)) (fun y => U (y + h)) u U x) ^ 2) ≤
        4 * ((3 * M ^ p.γ * fourProfilePowerLinearConstant p.m M) ^ 2 *
            (∫ x : ℝ, capWeight eta R x *
              |fourProfilePerturbationQuotient h
                (fun y => u (y + h)) (fun y => U (y + h)) u U x| ^ 2) +
          (3 * M ^ p.γ * fourProfilePowerLowerConstant p.m M Brel DU +
              2 * M ^ p.γ * fourProfilePowerLinearConstant p.m M) ^ 2 *
            (∫ x : ℝ, capWeight eta R x *
              |fourProfilePerturbationSum
                (fun y => u (y + h)) (fun y => U (y + h)) u U x| ^ 2) +
          (fourProfilePowerLinearConstant p.m M * DU) ^ 2 *
            (∫ x : ℝ, capWeight eta R x *
              |deriv (frozenElliptic p (fun y => u (y + h))) x -
                deriv (frozenElliptic p (fun y => U (y + h))) x| ^ 2) +
          (M ^ p.m) ^ 2 *
            ∫ x : ℝ, capWeight eta R x *
              |fourProfileResolverGradient p
                (fun y => u (y + h)) u (fun y => U (y + h)) U x / h| ^ 2) := by
  let a2 : ℝ → ℝ := fun y => u (y + h)
  let b2 : ℝ → ℝ := fun y => U (y + h)
  let a1 : ℝ → ℝ := u
  let b1 : ℝ → ℝ := U
  let q : ℝ → ℝ := fourProfilePerturbationQuotient h a2 b2 a1 b1
  let w : ℝ → ℝ := fourProfilePerturbationSum a2 b2 a1 b1
  let Ag : ℝ := fourProfilePowerLinearConstant p.γ M
  let Cg : ℝ := fourProfilePowerLowerConstant p.γ M Brel DU
  have ha2 : IsCUnifBdd a2 := isCUnifBdd_comp_add_const hu h
  have hb2 : IsCUnifBdd b2 := isCUnifBdd_comp_add_const hU h
  have ha2_mem : ∀ x, a2 x ∈ Set.Icc (0 : ℝ) M := fun x => hu_mem (x + h)
  have hb2_mem : ∀ x, b2 x ∈ Set.Icc (0 : ℝ) M := fun x => hU_mem (x + h)
  have hWshift := capWeight_shift_sq_integrable_and_integral_le
    (eta := eta) (R := R) (d := h) heta0 (hu.1.sub hU.1) hW
  have hwsum := capWeight_shifted_perturbationSum_l2_bounded
    (eta := eta) (R := R) (h := h) heta0 hu.1 hU.1 hW
  have hD2 := capWeight_frozenElliptic_gradient_difference_l2_bounded
    p hM heta0 heta1 hb2 ha2 hb2_mem ha2_mem
      (by (exact hWshift.1))
  have hAg : 0 ≤ Ag := by
    dsimp [Ag, fourProfilePowerLinearConstant]
    exact mul_nonneg (le_trans zero_le_one p.hγ) (Real.rpow_nonneg hM _)
  have hCg : 0 ≤ Cg := by
    dsimp [Cg, fourProfilePowerLowerConstant]
    split_ifs
    · exact mul_nonneg
        (mul_nonneg (le_trans zero_le_one p.hγ) hBrel)
        (Real.rpow_nonneg hM _)
    · have hg1 : 0 ≤ p.γ - 1 := by linarith [p.hγ]
      exact mul_nonneg
        (mul_nonneg
          (mul_nonneg (le_trans zero_le_one p.hγ) hg1)
          (Real.rpow_nonneg hM _)) hDU
  have hsourcePoint : ∀ x,
      |fourProfilePowerSource p a2 a1 b2 b1 x / h| ^ 2 ≤
        (2 * Ag) ^ 2 * |q x| ^ 2 + (2 * Cg) ^ 2 * |w x| ^ 2 := by
    intro x
    have hp := four_profile_power_quotient_bound_of_one_le
      p.hγ hM hBrel hDU (ha2_mem x) (hb2_mem x)
        (hu_mem x) (hU_mem x) (hUpos (x + h)) (hUpos x)
        (hbase x) (hrelative x)
    have hsrcEq : fourProfilePowerSource p a2 a1 b2 b1 x / h =
        ((a2 x ^ p.γ - b2 x ^ p.γ) -
          (a1 x ^ p.γ - b1 x ^ p.γ)) / h := by
      dsimp [fourProfilePowerSource]
      ring
    have hw0 : 0 ≤ w x := by
      dsimp [w, fourProfilePerturbationSum]
      exact add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hp' : |fourProfilePowerSource p a2 a1 b2 b1 x / h| ≤
        Ag * |q x| + Cg * |w x| := by
      rw [hsrcEq]
      have hsimpa := hp; simp only [Ag, Cg, q, w, abs_of_nonneg hw0,
        fourProfilePowerLinearConstant,
        fourProfilePowerLowerConstant] at hsimpa ⊢; exact hsimpa
    have hrhs0 : 0 ≤ Ag * |q x| + Cg * |w x| :=
      add_nonneg (mul_nonneg hAg (abs_nonneg _))
        (mul_nonneg hCg (abs_nonneg _))
    have hs := (sq_le_sq₀ (abs_nonneg _) hrhs0).2 hp'
    calc
      |fourProfilePowerSource p a2 a1 b2 b1 x / h| ^ 2 ≤
          (Ag * |q x| + Cg * |w x|) ^ 2 := hs
      _ ≤ 2 * ((Ag * |q x|) ^ 2 + (Cg * |w x|) ^ 2) := add_sq_le
      _ ≤ (2 * Ag) ^ 2 * |q x| ^ 2 +
          (2 * Cg) ^ 2 * |w x| ^ 2 := by
        have hq2 : 0 ≤ (Ag * |q x|) ^ 2 := sq_nonneg _
        have hw2 : 0 ≤ (Cg * |w x|) ^ 2 := sq_nonneg _
        rw [mul_pow, mul_pow]
        nlinarith
  have hG := capWeight_fourProfile_resolverGradient_quotient_l2_bounded
    p heta0 heta1 hh ha2 hu hb2 hU ha2_mem hu_mem hb2_mem hU_mem
      (by simpa only [q] using hQ)
      (by simpa only [w, a2, b2, a1, b1] using hwsum.1)
      hsourcePoint
  have hbaseResolver := frozenElliptic_deriv_shift_quotient_abs_le
    p hM hh hU hU_mem
  have hcore := capWeighted_fourProfileFluxQuotient_l2_bounded
    p hM hBrel hDU hh ha2 hb2 hu hU ha2_mem hb2_mem hu_mem hU_mem
      (fun x => hUpos (x + h)) hUpos
      (by simpa only [b2, b1] using hbase)
      (by simpa only [b2, b1] using hbaseResolver)
      (by simpa only [b2, b1] using hrelative)
      (by simpa only [q] using hQ)
      (by simpa only [w, a2, b2, a1, b1] using hwsum.1)
      hD2.1 hG.1
  simpa only [a2, b2, a1, b1] using hcore
/-- The shifted four-profile algebra is exactly the spatial difference
quotient of the genuine flux perturbation. -/
theorem shiftedFourProfileFluxQuotient_eq_genuineFluxDifferenceDQ
    (p : CMParams) {h : ℝ} {u U : ℝ → ℝ}
    (hu : IsCUnifBdd u) (hU : IsCUnifBdd U)
    (hu0 : ∀ x, 0 ≤ u x) (hU0 : ∀ x, 0 ≤ U x) :
    fourProfileFluxQuotient p h
        (fun y => u (y + h)) (fun y => U (y + h)) u U =
      spatialDifferenceQuotient h
        (fun y => wholeLineChemotaxisFlux p u y -
          wholeLineChemotaxisFlux p U y) := by
  funext x
  rw [fourProfileFluxQuotient, spatialDifferenceQuotient,
    frozenElliptic_deriv_comp_add_const p hu hu0 h x,
    frozenElliptic_deriv_comp_add_const p hU hU0 h x]
  unfold wholeLineChemotaxisFlux
  rfl
/-- Final genuine-flux form of the matched cap-`L²` quotient estimate.
Its hypotheses contain only value/perturbation quotient integrability; the
wave increment appears exclusively through finite pointwise coefficients. -/
theorem capWeighted_genuineFluxDifference_matchedSpatialDQ_l2_bounded
    (p : CMParams) {M Brel DU eta R h : ℝ}
    (hM : 0 ≤ M) (hBrel : 0 ≤ Brel) (hDU : 0 ≤ DU)
    (heta0 : 0 ≤ eta) (heta1 : eta < 1) (hh : h ≠ 0)
    {u U : ℝ → ℝ}
    (hu : IsCUnifBdd u) (hU : IsCUnifBdd U)
    (hu_mem : ∀ x, u x ∈ Set.Icc (0 : ℝ) M)
    (hU_mem : ∀ x, U x ∈ Set.Icc (0 : ℝ) M)
    (hUpos : ∀ x, 0 < U x)
    (hbase : ∀ x, |(U (x + h) - U x) / h| ≤ DU)
    (hrelative : ∀ x, ∀ tau ∈ Set.Icc (0 : ℝ) 1,
      |(U (x + h) - U x) / h| ≤
        Brel * (tau * U (x + h) + (1 - tau) * U x))
    (hW : Integrable (fun x => capWeight eta R x * |u x - U x| ^ 2))
    (hQ : Integrable (fun x => capWeight eta R x *
      |spatialDifferenceQuotient h (fun y => u y - U y) x| ^ 2)) :
    Integrable (fun x => (capWeightSqrt eta R x *
        spatialDifferenceQuotient h
          (fun y => wholeLineChemotaxisFlux p u y -
            wholeLineChemotaxisFlux p U y) x) ^ 2) ∧
      (∫ x : ℝ, (capWeightSqrt eta R x *
          spatialDifferenceQuotient h
            (fun y => wholeLineChemotaxisFlux p u y -
              wholeLineChemotaxisFlux p U y) x) ^ 2) ≤
        shiftedFourProfileFluxBoundRHS p M Brel DU eta R h u U := by
  have hQ' : Integrable (fun x => capWeight eta R x *
      |fourProfilePerturbationQuotient h
        (fun y => u (y + h)) (fun y => U (y + h)) u U x| ^ 2) := by
    simpa only [fourProfilePerturbationQuotient,
      spatialDifferenceQuotient] using hQ
  have hcore := capWeighted_shiftedFourProfileFluxQuotient_l2_bounded
    p hM hBrel hDU heta0 heta1 hh hu hU hu_mem hU_mem hUpos
      hbase hrelative hW hQ'
  have heq := shiftedFourProfileFluxQuotient_eq_genuineFluxDifferenceDQ
    (h := h) p hu hU (fun x => (hu_mem x).1) (fun x => (hU_mem x).1)
  rw [heq] at hcore
  simpa only [shiftedFourProfileFluxBoundRHS] using hcore
/-- The explicit four-component majorant collapses to a fixed linear
combination of perturbation quotient and perturbation value energies. -/
theorem shiftedFourProfileFluxBoundRHS_le_perturbation_energies
    (p : CMParams) {M Brel DU eta R h : ℝ}
    (hM : 0 ≤ M) (hBrel : 0 ≤ Brel) (hDU : 0 ≤ DU)
    (heta0 : 0 ≤ eta) (heta1 : eta < 1) (hh : h ≠ 0)
    {u U : ℝ → ℝ}
    (hu : IsCUnifBdd u) (hU : IsCUnifBdd U)
    (hu_mem : ∀ x, u x ∈ Set.Icc (0 : ℝ) M)
    (hU_mem : ∀ x, U x ∈ Set.Icc (0 : ℝ) M)
    (hUpos : ∀ x, 0 < U x)
    (hbase : ∀ x, |(U (x + h) - U x) / h| ≤ DU)
    (hrelative : ∀ x, ∀ tau ∈ Set.Icc (0 : ℝ) 1,
      |(U (x + h) - U x) / h| ≤
        Brel * (tau * U (x + h) + (1 - tau) * U x))
    (hW : Integrable (fun x => capWeight eta R x * |u x - U x| ^ 2))
    (hQ : Integrable (fun x => capWeight eta R x *
      |spatialDifferenceQuotient h (fun y => u y - U y) x| ^ 2)) :
    shiftedFourProfileFluxBoundRHS p M Brel DU eta R h u U ≤
      matchedFluxQuotientQSquareConstant p M eta *
          (∫ x : ℝ, capWeight eta R x *
            |spatialDifferenceQuotient h (fun y => u y - U y) x| ^ 2) +
        matchedFluxQuotientWSquareConstant p M Brel DU eta h *
          ∫ x : ℝ, capWeight eta R x * |u x - U x| ^ 2 := by
  let a2 : ℝ → ℝ := fun y => u (y + h)
  let b2 : ℝ → ℝ := fun y => U (y + h)
  let q : ℝ → ℝ := fourProfilePerturbationQuotient h a2 b2 u U
  let w : ℝ → ℝ := fourProfilePerturbationSum a2 b2 u U
  let IQ : ℝ := ∫ x : ℝ, capWeight eta R x * |q x| ^ 2
  let IW : ℝ := ∫ x : ℝ, capWeight eta R x * |u x - U x| ^ 2
  let Iws : ℝ := ∫ x : ℝ, capWeight eta R x * |w x| ^ 2
  let ID : ℝ := ∫ x : ℝ, capWeight eta R x *
    |deriv (frozenElliptic p a2) x - deriv (frozenElliptic p b2) x| ^ 2
  let IG : ℝ := ∫ x : ℝ, capWeight eta R x *
    |fourProfileResolverGradient p a2 u b2 U x / h| ^ 2
  let Am : ℝ := fourProfilePowerLinearConstant p.m M
  let Cm : ℝ := fourProfilePowerLowerConstant p.m M Brel DU
  let Ag : ℝ := fourProfilePowerLinearConstant p.γ M
  let Cg : ℝ := fourProfilePowerLowerConstant p.γ M Brel DU
  let K : ℝ := 1 / (1 - eta)
  let E : ℝ := Real.exp (2 * eta * |h|)
  let S : ℝ := 2 * (1 + E)
  let Cq : ℝ := 3 * M ^ p.γ * Am
  let Cw : ℝ := 3 * M ^ p.γ * Cm + 2 * M ^ p.γ * Am
  let Cd : ℝ := Am * DU
  let Cf : ℝ := M ^ p.m
  have ha2 : IsCUnifBdd a2 := isCUnifBdd_comp_add_const hu h
  have hb2 : IsCUnifBdd b2 := isCUnifBdd_comp_add_const hU h
  have ha2_mem : ∀ x, a2 x ∈ Set.Icc (0 : ℝ) M := fun x => hu_mem (x + h)
  have hb2_mem : ∀ x, b2 x ∈ Set.Icc (0 : ℝ) M := fun x => hU_mem (x + h)
  have hQ' : Integrable (fun x => capWeight eta R x * |q x| ^ 2) := by
    simpa only [q, a2, b2, fourProfilePerturbationQuotient,
      spatialDifferenceQuotient] using hQ
  have hWshift := capWeight_shift_sq_integrable_and_integral_le
    (eta := eta) (R := R) (d := h) heta0 (hu.1.sub hU.1) hW
  have hws := capWeight_shifted_perturbationSum_l2_bounded
    (eta := eta) (R := R) (h := h) heta0 hu.1 hU.1 hW
  have hD := capWeight_frozenElliptic_gradient_difference_l2_bounded
    p hM heta0 heta1 hb2 ha2 hb2_mem ha2_mem
      (by (exact hWshift.1))
  have hG :=
    capWeight_fourProfileResolverGradient_quotient_l2_bounded_of_matched_power
      p hM hBrel hDU heta0 heta1 hh ha2 hb2 hu hU
        ha2_mem hb2_mem hu_mem hU_mem (fun x => hUpos (x + h)) hUpos
        (by simpa only [b2] using hbase)
        (by simpa only [b2] using hrelative)
        hQ' (by simpa only [w, a2, b2] using hws.1)
  have hws_le : Iws ≤ S * IW := by
    simpa only [Iws, S, IW, w, a2, b2] using hws.2
  have hD_le : ID ≤ (K * Ag) ^ 2 * E * IW := by
    calc
      ID ≤ (K * Ag) ^ 2 *
          (∫ x : ℝ, capWeight eta R x * |u (x + h) - U (x + h)| ^ 2) := by
        simpa only [ID, K, Ag, a2, b2,
          fourProfilePowerLinearConstant] using hD.2
      _ ≤ (K * Ag) ^ 2 * (E * IW) := by
        exact mul_le_mul_of_nonneg_left
          (by (exact hWshift.2)) (sq_nonneg _)
      _ = (K * Ag) ^ 2 * E * IW := by ring
  have hG_le : IG ≤ K ^ 2 *
      ((2 * Ag) ^ 2 * IQ + (2 * Cg) ^ 2 * Iws) := by
    simpa only [IG, K, Ag, Cg, IQ, Iws, q, w] using hG.2
  change 4 * (Cq ^ 2 * IQ + Cw ^ 2 * Iws + Cd ^ 2 * ID + Cf ^ 2 * IG) ≤ _
  calc
    4 * (Cq ^ 2 * IQ + Cw ^ 2 * Iws + Cd ^ 2 * ID + Cf ^ 2 * IG) ≤
        4 * (Cq ^ 2 * IQ + Cw ^ 2 * (S * IW) +
          Cd ^ 2 * ((K * Ag) ^ 2 * E * IW) +
          Cf ^ 2 * (K ^ 2 * ((2 * Ag) ^ 2 * IQ + (2 * Cg) ^ 2 * Iws))) := by
      gcongr
    _ ≤ 4 * (Cq ^ 2 * IQ + Cw ^ 2 * (S * IW) +
          Cd ^ 2 * ((K * Ag) ^ 2 * E * IW) +
          Cf ^ 2 * (K ^ 2 * ((2 * Ag) ^ 2 * IQ +
            (2 * Cg) ^ 2 * (S * IW)))) := by
      gcongr
    _ = matchedFluxQuotientQSquareConstant p M eta * IQ +
        matchedFluxQuotientWSquareConstant p M Brel DU eta h * IW := by
      dsimp [matchedFluxQuotientQSquareConstant,
        matchedFluxQuotientWSquareConstant, Am, Cm, Ag, Cg, K, E, S,
        Cq, Cw, Cd, Cf]
      ring
    _ = _ := by rfl
/-- Fully collapsed genuine-flux estimate.  The right side contains exactly
the perturbation quotient energy and perturbation value energy; there is no
standalone wave-quotient energy. -/
theorem capWeighted_genuineFluxDifference_matchedSpatialDQ_l2_bounded_by_perturbation_energies
    (p : CMParams) {M Brel DU eta R h : ℝ}
    (hM : 0 ≤ M) (hBrel : 0 ≤ Brel) (hDU : 0 ≤ DU)
    (heta0 : 0 ≤ eta) (heta1 : eta < 1) (hh : h ≠ 0)
    {u U : ℝ → ℝ}
    (hu : IsCUnifBdd u) (hU : IsCUnifBdd U)
    (hu_mem : ∀ x, u x ∈ Set.Icc (0 : ℝ) M)
    (hU_mem : ∀ x, U x ∈ Set.Icc (0 : ℝ) M)
    (hUpos : ∀ x, 0 < U x)
    (hbase : ∀ x, |(U (x + h) - U x) / h| ≤ DU)
    (hrelative : ∀ x, ∀ tau ∈ Set.Icc (0 : ℝ) 1,
      |(U (x + h) - U x) / h| ≤
        Brel * (tau * U (x + h) + (1 - tau) * U x))
    (hW : Integrable (fun x => capWeight eta R x * |u x - U x| ^ 2))
    (hQ : Integrable (fun x => capWeight eta R x *
      |spatialDifferenceQuotient h (fun y => u y - U y) x| ^ 2)) :
    Integrable (fun x => (capWeightSqrt eta R x *
        spatialDifferenceQuotient h
          (fun y => wholeLineChemotaxisFlux p u y -
            wholeLineChemotaxisFlux p U y) x) ^ 2) ∧
      (∫ x : ℝ, (capWeightSqrt eta R x *
          spatialDifferenceQuotient h
            (fun y => wholeLineChemotaxisFlux p u y -
              wholeLineChemotaxisFlux p U y) x) ^ 2) ≤
        matchedFluxQuotientQSquareConstant p M eta *
          (∫ x : ℝ, capWeight eta R x *
            |spatialDifferenceQuotient h (fun y => u y - U y) x| ^ 2) +
        matchedFluxQuotientWSquareConstant p M Brel DU eta h *
          ∫ x : ℝ, capWeight eta R x * |u x - U x| ^ 2 := by
  have hraw := capWeighted_genuineFluxDifference_matchedSpatialDQ_l2_bounded
    p hM hBrel hDU heta0 heta1 hh hu hU hu_mem hU_mem hUpos
      hbase hrelative hW hQ
  refine ⟨hraw.1, hraw.2.trans ?_⟩
  exact shiftedFourProfileFluxBoundRHS_le_perturbation_energies
    p hM hBrel hDU heta0 heta1 hh hu hU hu_mem hU_mem hUpos
      hbase hrelative hW hQ
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
/-- Recover the ordinary spatial difference quotient from the conjugated raw
quotient and the value field.  The estimate is uniform in the cap radius. -/
theorem capWeight_spatialDifferenceQuotient_l2_bounded_of_raw
    {eta R h : ℝ} (heta : 0 ≤ eta)
    {w : ℝ → ℝ} (hw : Continuous w)
    (hvalue : Integrable (fun x : ℝ =>
      capWeight eta R x * |w x| ^ 2))
    (hraw : Integrable (fun x : ℝ => capWeight eta R x *
      |eta * w x + spatialDifferenceQuotient h w x| ^ 2)) :
    Integrable (fun x : ℝ => capWeight eta R x *
        |spatialDifferenceQuotient h w x| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x *
          |spatialDifferenceQuotient h w x| ^ 2) ≤
        2 * (∫ x : ℝ, capWeight eta R x *
          |eta * w x + spatialDifferenceQuotient h w x| ^ 2) +
        2 * eta ^ 2 *
          ∫ x : ℝ, capWeight eta R x * |w x| ^ 2 := by
  let q : ℝ → ℝ := fun x =>
    eta * w x + spatialDifferenceQuotient h w x
  let d : ℝ → ℝ := w
  let out : ℝ → ℝ := spatialDifferenceQuotient h w
  have hout_cont : Continuous out := by
    dsimp only [out, spatialDifferenceQuotient]
    exact ((hw.comp (continuous_id.add continuous_const)).sub hw).div_const h
  have hpoint : ∀ x, |out x| ≤ 1 * |q x| + eta * |d x| := by
    intro x
    have heq : out x = q x - eta * d x := by
      dsimp only [out, q, d]
      ring
    rw [heq]
    calc
      |q x - eta * d x| ≤ |q x| + |eta * d x| := abs_sub _ _
      _ = 1 * |q x| + eta * |d x| := by
        rw [abs_mul, abs_of_nonneg heta]
        ring
  have hcore := capWeighted_twoTerm_l2_bounded
    (eta := eta) (R := R) (Cq := (1 : ℝ)) (C0 := eta)
    zero_le_one heta hout_cont
    (by simpa only [q] using hraw)
    (by simpa only [d] using hvalue) hpoint
  have hout_int : Integrable (fun x : ℝ => capWeight eta R x *
      |spatialDifferenceQuotient h w x| ^ 2) := by
    refine hcore.1.congr (Eventually.of_forall fun x => ?_)
    exact capWeightSqrt_mul_sq_eq eta R x
      (spatialDifferenceQuotient h w x)
  refine ⟨hout_int, ?_⟩
  calc
    (∫ x : ℝ, capWeight eta R x *
        |spatialDifferenceQuotient h w x| ^ 2) =
        ∫ x : ℝ, (capWeightSqrt eta R x * out x) ^ 2 := by
          apply integral_congr_ae
          exact Eventually.of_forall fun x =>
            (capWeightSqrt_mul_sq_eq eta R x (out x)).symm
    _ ≤ 2 * 1 ^ 2 *
          (∫ x : ℝ, capWeight eta R x * |q x| ^ 2) +
        2 * eta ^ 2 *
          ∫ x : ℝ, capWeight eta R x * |d x| ^ 2 := hcore.2
    _ = 2 * (∫ x : ℝ, capWeight eta R x *
          |eta * w x + spatialDifferenceQuotient h w x| ^ 2) +
        2 * eta ^ 2 *
          ∫ x : ℝ, capWeight eta R x * |w x| ^ 2 := by
            simp only [q, d, one_pow, mul_one]
theorem matchedFluxQuotientQSquareConstant_nonneg
    (p : CMParams) (M eta : ℝ) :
    0 ≤ matchedFluxQuotientQSquareConstant p M eta := by
  simp only [matchedFluxQuotientQSquareConstant]
  positivity
theorem matchedFluxQuotientWSquareConstant_nonneg
    (p : CMParams) (M Brel DU eta h : ℝ) :
    0 ≤ matchedFluxQuotientWSquareConstant p M Brel DU eta h := by
  simp only [matchedFluxQuotientWSquareConstant]
  positivity
theorem capWeightedFluxSquareConstant_nonneg
    (p : CMParams) (M eta : ℝ) :
    0 ≤ capWeightedFluxSquareConstant p M eta := by
  unfold capWeightedFluxSquareConstant
  positivity
/-- Continuity of the physical flux on a bounded physical strip. -/
theorem wholeLineChemotaxisFlux_continuous_of_Icc
    (p : CMParams) {M : ℝ} (hM : 0 ≤ M) {u : ℝ → ℝ}
    (hu : IsCUnifBdd u) (hu_mem : ∀ x, u x ∈ Set.Icc (0 : ℝ) M) :
    Continuous (wholeLineChemotaxisFlux p u) := by
  unfold wholeLineChemotaxisFlux
  have hm0 : 0 ≤ p.m := le_trans zero_le_one p.hm
  exact (hu.1.rpow_const (fun _ => Or.inr hm0)).mul
    ((frozenElliptic_deriv_lipschitz_of_Icc
      p hM hu hu_mem).continuous)
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter MeasureTheory Set
open Chemotaxis

theorem solution
    (p : CMParams) {M Brel DU eta R h : ℝ}
    (hM : 0 ≤ M) (hBrel : 0 ≤ Brel) (hDU : 0 ≤ DU)
    (heta0 : 0 ≤ eta) (heta1 : eta < 1) (hh : h ≠ 0)
    {u U : ℝ → ℝ}
    (hu : IsCUnifBdd u) (hU : IsCUnifBdd U)
    (hu_mem : ∀ x, u x ∈ Set.Icc (0 : ℝ) M)
    (hU_mem : ∀ x, U x ∈ Set.Icc (0 : ℝ) M)
    (hUpos : ∀ x, 0 < U x)
    (hbase : ∀ x, |(U (x + h) - U x) / h| ≤ DU)
    (hrelative : ∀ x, ∀ tau ∈ Set.Icc (0 : ℝ) 1,
      |(U (x + h) - U x) / h| ≤
        Brel * (tau * U (x + h) + (1 - tau) * U x))
    (hW : Integrable (fun x => capWeight eta R x * |u x - U x| ^ 2))
    (hraw : Integrable (fun x => capWeight eta R x *
      |eta * (u x - U x) +
        spatialDifferenceQuotient h (fun y => u y - U y) x| ^ 2)) :
    let F := fun y => wholeLineChemotaxisFlux p u y -
      wholeLineChemotaxisFlux p U y
    Integrable (fun x => capWeight eta R x *
        |eta * F x + spatialDifferenceQuotient h F x| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x *
          |eta * F x + spatialDifferenceQuotient h F x| ^ 2) ≤
        matchedFluxRawQSquareConstant p M eta *
          (∫ x : ℝ, capWeight eta R x *
            |eta * (u x - U x) +
              spatialDifferenceQuotient h (fun y => u y - U y) x| ^ 2) +
        matchedFluxRawWSquareConstant p M Brel DU eta h *
          ∫ x : ℝ, capWeight eta R x * |u x - U x| ^ 2 := by
  dsimp only
  let w : ℝ → ℝ := fun x => u x - U x
  let q : ℝ → ℝ := fun x => eta * w x + spatialDifferenceQuotient h w x
  let F : ℝ → ℝ := fun y => wholeLineChemotaxisFlux p u y -
    wholeLineChemotaxisFlux p U y
  let D : ℝ → ℝ := spatialDifferenceQuotient h F
  let Fq : ℝ → ℝ := fun x => eta * F x + D x
  let IW : ℝ := ∫ x : ℝ, capWeight eta R x * |w x| ^ 2
  let IQ : ℝ := ∫ x : ℝ, capWeight eta R x * |q x| ^ 2
  let ID : ℝ := ∫ x : ℝ, capWeight eta R x * |D x| ^ 2
  let IDw : ℝ := ∫ x : ℝ, capWeight eta R x *
    |spatialDifferenceQuotient h w x| ^ 2
  let IF : ℝ := ∫ x : ℝ, capWeight eta R x * |F x| ^ 2
  let CQ : ℝ := matchedFluxQuotientQSquareConstant p M eta
  let CW : ℝ := matchedFluxQuotientWSquareConstant p M Brel DU eta h
  let CF : ℝ := capWeightedFluxSquareConstant p M eta
  have hw_cont : Continuous w := hu.1.sub hU.1
  have hDw := capWeight_spatialDifferenceQuotient_l2_bounded_of_raw
    (eta := eta) (R := R) (h := h) heta0 hw_cont
    (by simpa only [w] using hW) (by simpa only [w, q] using hraw)
  have hD :=
    capWeighted_genuineFluxDifference_matchedSpatialDQ_l2_bounded_by_perturbation_energies
      p hM hBrel hDU heta0 heta1 hh hu hU hu_mem hU_mem hUpos
        hbase hrelative hW hDw.1
  have hFbase := capWeighted_flux_difference_l2_bounded
    p hM heta0 heta1 hu hU hu_mem hU_mem hW
  have hDint : Integrable (fun x => capWeight eta R x * |D x| ^ 2) := by
    refine hD.1.congr (Eventually.of_forall fun x => ?_)
    exact capWeightSqrt_mul_sq_eq eta R x (D x)
  have hFint : Integrable (fun x => capWeight eta R x * |F x| ^ 2) := by
    simpa only [F, capWeightedFluxDifference, wholeLineChemotaxisFlux,
      capWeightSqrt_mul_sq_eq] using hFbase.1
  have hF_cont : Continuous F :=
    (wholeLineChemotaxisFlux_continuous_of_Icc p hM hu hu_mem).sub
      (wholeLineChemotaxisFlux_continuous_of_Icc p hM hU hU_mem)
  have hD_cont : Continuous D := by
    dsimp only [D, spatialDifferenceQuotient]
    exact ((hF_cont.comp (continuous_id.add continuous_const)).sub
      hF_cont).div_const h
  have hFq_cont : Continuous Fq :=
    (hF_cont.const_mul eta).add hD_cont
  have hpoint : ∀ x, |Fq x| ≤ 1 * |D x| + eta * |F x| := by
    intro x
    dsimp only [Fq]
    calc
      |eta * F x + D x| ≤ |D x| + |eta * F x| := by
        simpa [add_comm] using abs_add_le (D x) (eta * F x)
      _ = 1 * |D x| + eta * |F x| := by
        rw [abs_mul, abs_of_nonneg heta0]
        ring
  have hcore := capWeighted_twoTerm_l2_bounded
    (eta := eta) (R := R) (Cq := (1 : ℝ)) (C0 := eta)
    zero_le_one heta0 hFq_cont hDint hFint hpoint
  have hout : Integrable (fun x => capWeight eta R x * |Fq x| ^ 2) := by
    refine hcore.1.congr (Eventually.of_forall fun x => ?_)
    exact capWeightSqrt_mul_sq_eq eta R x (Fq x)
  refine ⟨by simpa only [Fq, F, D] using hout, ?_⟩
  have hCQ : 0 ≤ CQ := by
    exact matchedFluxQuotientQSquareConstant_nonneg p M eta
  have hCW : 0 ≤ CW := by
    exact matchedFluxQuotientWSquareConstant_nonneg p M Brel DU eta h
  have hCF : 0 ≤ CF := by
    exact capWeightedFluxSquareConstant_nonneg p M eta
  have hD_eq : ID = ∫ x : ℝ,
      (capWeightSqrt eta R x * D x) ^ 2 := by
    dsimp only [ID]
    apply integral_congr_ae
    exact Eventually.of_forall fun x =>
      (capWeightSqrt_mul_sq_eq eta R x (D x)).symm
  have hD_le : ID ≤ CQ * IDw + CW * IW := by
    rw [hD_eq]
    simpa only [D, CQ, IDw, w, CW, IW] using hD.2
  have hDw_le : IDw ≤ 2 * IQ + 2 * eta ^ 2 * IW := by
    simpa only [IDw, w, IQ, q, IW] using hDw.2
  have hF_le : IF ≤ CF * IW := by
    simpa only [IF, F, CF, IW, w, capWeightedFluxDifference,
      wholeLineChemotaxisFlux, capWeightSqrt_mul_sq_eq] using hFbase.2
  calc
    (∫ x : ℝ, capWeight eta R x * |eta * F x + D x| ^ 2) =
        ∫ x : ℝ, (capWeightSqrt eta R x * Fq x) ^ 2 := by
          apply integral_congr_ae
          exact Eventually.of_forall fun x => by
            change capWeight eta R x * |Fq x| ^ 2 =
              (capWeightSqrt eta R x * Fq x) ^ 2
            exact (capWeightSqrt_mul_sq_eq eta R x (Fq x)).symm
    _ ≤ 2 * 1 ^ 2 * ID + 2 * eta ^ 2 * IF := by
      simpa only [ID, IF, one_pow, mul_one] using hcore.2
    _ = 2 * ID + 2 * eta ^ 2 * IF := by ring
    _ ≤ 2 * (CQ * IDw + CW * IW) +
        2 * eta ^ 2 * (CF * IW) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left hD_le (by norm_num : (0 : ℝ) ≤ 2))
        (mul_le_mul_of_nonneg_left hF_le
          (mul_nonneg (by norm_num) (sq_nonneg eta)))
    _ ≤ 2 * (CQ * (2 * IQ + 2 * eta ^ 2 * IW) + CW * IW) +
        2 * eta ^ 2 * (CF * IW) := by
      have hinner : CQ * IDw + CW * IW ≤
          CQ * (2 * IQ + 2 * eta ^ 2 * IW) + CW * IW :=
        by simpa only [add_comm] using
          (add_le_add_right (mul_le_mul_of_nonneg_left hDw_le hCQ)
            (CW * IW))
      simpa only [add_comm] using
        (add_le_add_right
          (mul_le_mul_of_nonneg_left hinner (by norm_num : (0 : ℝ) ≤ 2))
          (2 * eta ^ 2 * (CF * IW)))
    _ = matchedFluxRawQSquareConstant p M eta * IQ +
        matchedFluxRawWSquareConstant p M Brel DU eta h * IW := by
      dsimp only [matchedFluxRawQSquareConstant,
        matchedFluxRawWSquareConstant, CQ, CW, CF]
      ring
    _ = _ := by rfl
