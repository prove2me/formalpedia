-- Prove2me | solution 1 for EdgeworthCore.lemma_3_3
-- status  : ACCEPTED   (disprove)
-- author  : @fl-39
-- created : 2026-12-13T23:55:59.374043+00:00
-- url     : https://prove2.me/submissions/59c949df-6fd8-4a57-a0cc-59bc099f841c

import Mathlib
import Definitions.hex_c2.hex_cb.Def_EdgeworthCore_Model

open EdgeworthCore
open scoped BigOperators

namespace Disproof33

/-- 1D `C¹` concave quadratic-then-linear building block. -/
noncomputable def ql (α σ M t : ℝ) : ℝ :=
  if t ≤ M then (α * M + σ) * t - (α / 2) * t ^ 2
  else (α / 2) * M ^ 2 + σ * M + σ * (t - M)

/-- Derivative of `ql α σ M`. -/
noncomputable def qlD (α σ M t : ℝ) : ℝ :=
  α * max 0 (M - t) + σ

private lemma qlD_of_le {α σ M t : ℝ} (h : t ≤ M) : qlD α σ M t = α * (M - t) + σ := by
  simp only [qlD, max_eq_right (sub_nonneg.mpr h)]

private lemma qlD_of_gt {α σ M t : ℝ} (h : M < t) : qlD α σ M t = σ := by
  have hlt : M - t ≤ 0 := by linarith
  simp only [qlD, max_eq_left hlt, mul_zero, zero_add]

private lemma qlD_continuous (α σ M : ℝ) : Continuous (qlD α σ M) :=
  (continuous_const.mul (continuous_const.max (continuous_const.sub continuous_id))).add
    continuous_const

private lemma ql_hasDerivAt {α σ M : ℝ} (t : ℝ) : HasDerivAt (ql α σ M) (qlD α σ M t) t := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hbound : ∀ h : ℝ, ‖ql α σ M (t + h) - ql α σ M t - h • qlD α σ M t‖ ≤
      (|α| / 2) * ‖h‖ ^ 2 := by
    intro h
    rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, sq_abs]
    by_cases ht : t ≤ M <;> by_cases hth : t + h ≤ M
    · simp only [ql, ht, hth, ↓reduceIte, qlD_of_le ht]
      have heq : ((α * M + σ) * (t + h) - α / 2 * (t + h) ^ 2) -
          ((α * M + σ) * t - α / 2 * t ^ 2) - h * (α * (M - t) + σ) = -(α / 2) * h ^ 2 := by ring
      rw [heq, abs_mul, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg (sq_nonneg h)]
    · simp only [ql, ht, hth, ↓reduceIte, qlD_of_le ht]
      push Not at hth
      have heq : (α / 2 * M ^ 2 + σ * M + σ * (t + h - M)) -
          ((α * M + σ) * t - α / 2 * t ^ 2) - h * (α * (M - t) + σ) =
          α / 2 * (M - t) ^ 2 - α * (M - t) * h := by ring
      rw [heq]
      have hsub : α / 2 * (M - t) ^ 2 - α * (M - t) * h =
          α * ((M - t) * ((M - t) / 2 - h)) := by ring
      rw [hsub, abs_mul]
      have h0 : 0 ≤ M - t := by linarith
      have h1 : M - t < h := by linarith
      have h2 : |(M - t) * ((M - t) / 2 - h)| ≤ h ^ 2 / 2 := by
        rw [abs_le]
        constructor <;> nlinarith
      have h3 : |α| * |(M - t) * ((M - t) / 2 - h)| ≤ |α| * (h ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left h2 (abs_nonneg α)
      linarith
    · simp only [ql, ht, hth, ↓reduceIte, qlD_of_gt (lt_of_not_ge ht)]
      push Not at ht
      have heq : ((α * M + σ) * (t + h) - α / 2 * (t + h) ^ 2) -
          (α / 2 * M ^ 2 + σ * M + σ * (t - M)) - h * σ = -(α / 2) * (t + h - M) ^ 2 := by ring
      have hsq_abs : |(t + h - M) ^ 2| = (t + h - M) ^ 2 := abs_of_nonneg (sq_nonneg _)
      rw [heq, abs_mul, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), hsq_abs]
      have hsq : (t + h - M) ^ 2 ≤ h ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left hsq (div_nonneg (abs_nonneg α) (by norm_num))
    · simp only [ql, ht, hth, ↓reduceIte, qlD_of_gt (lt_of_not_ge ht)]
      have heq : (α / 2 * M ^ 2 + σ * M + σ * (t + h - M)) -
          (α / 2 * M ^ 2 + σ * M + σ * (t - M)) - h * σ = 0 := by ring
      rw [heq, abs_zero]
      exact mul_nonneg (div_nonneg (abs_nonneg α) (by norm_num)) (sq_nonneg h)
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  rw [Metric.eventually_nhds_iff]
  refine ⟨2 * c / (|α| + 1), div_pos (by linarith) (by linarith [abs_nonneg α]), fun h hh => ?_⟩
  rw [dist_zero_right] at hh
  have h1 : ‖h‖ * (|α| + 1) < 2 * c := (lt_div_iff₀ (by linarith [abs_nonneg α])).mp hh
  have h2 : |α| / 2 * ‖h‖ ^ 2 ≤ c * ‖h‖ := by
    have h3 : |α| / 2 * ‖h‖ ≤ c := by nlinarith [norm_nonneg h, abs_nonneg α]
    nlinarith [norm_nonneg h]
  exact (hbound h).trans h2

private lemma ql_contDiff {α σ M : ℝ} : ContDiff ℝ 1 (ql α σ M) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (ql_hasDerivAt t).differentiableAt, ?_⟩
  have hderiv : deriv (ql α σ M) = qlD α σ M := by
    ext t
    exact (ql_hasDerivAt t).deriv
  rw [hderiv]
  exact qlD_continuous α σ M

private lemma ql_tangent_le (α σ M : ℝ) (hα : 0 ≤ α) (x y : ℝ) :
    ql α σ M y ≤ ql α σ M x + qlD α σ M x * (y - x) := by
  by_cases hx : x ≤ M <;> by_cases hy : y ≤ M
  · simp only [ql, hx, hy, ↓reduceIte, qlD_of_le hx]
    nlinarith [sq_nonneg (y - x)]
  · push Not at hy
    simp only [ql, hx, not_le.mpr hy, ↓reduceIte, qlD_of_le hx]
    have hdiff : ((α * M + σ) * x - α / 2 * x ^ 2 + (α * (M - x) + σ) * (y - x)) -
        (α / 2 * M ^ 2 + σ * M + σ * (y - M)) =
        α / 2 * (M - x) ^ 2 + α * (M - x) * (y - M) := by ring
    have hnn1 : 0 ≤ α / 2 * (M - x) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hnn2 : 0 ≤ α * (M - x) * (y - M) :=
      mul_nonneg (mul_nonneg hα (by linarith)) (by linarith)
    linarith
  · push Not at hx
    simp only [ql, not_le.mpr hx, hy, ↓reduceIte, qlD_of_gt hx]
    nlinarith [sq_nonneg (M - y)]
  · push Not at hx hy
    simp only [ql, not_le.mpr hx, not_le.mpr hy, ↓reduceIte, qlD_of_gt hx]
    linarith

private lemma ql_strong_eq {α σ M x y : ℝ} (hx : x ≤ M) (hy : y ≤ M) :
    ql α σ M y = ql α σ M x + qlD α σ M x * (y - x) - (α / 2) * (y - x) ^ 2 := by
  simp only [ql, hx, hy, ↓reduceIte, qlD_of_le hx]
  ring

private lemma ql_concaveOn {α σ M : ℝ} (hα : 0 ≤ α) : ConcaveOn ℝ Set.univ (ql α σ M) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  set z : ℝ := a * x + b * y
  have h1 := ql_tangent_le α σ M hα z x
  have h2 := ql_tangent_le α σ M hα z y
  have hsum : a * (x - z) + b * (y - z) = 0 := by
    simp only [z]
    have : a * x + b * y - (a + b) * (a * x + b * y) = 0 := by rw [hab, one_mul, sub_self]
    linarith
  have hcomb : a * ql α σ M x + b * ql α σ M y ≤
      (a + b) * ql α σ M z + qlD α σ M z * (a * (x - z) + b * (y - z)) := by
    nlinarith
  rw [hab, one_mul, hsum, mul_zero, add_zero] at hcomb
  simpa [smul_eq_mul, z] using hcomb

private lemma ql_mono {α σ M : ℝ} (hα : 0 ≤ α) (hσ : 0 ≤ σ) {x y : ℝ} (hxy : x ≤ y) :
    ql α σ M x ≤ ql α σ M y := by
  have h := ql_tangent_le α σ M hα y x
  have hd : 0 ≤ qlD α σ M y := by
    simp only [qlD]
    exact add_nonneg (mul_nonneg hα (le_max_left _ _)) hσ
  nlinarith

private lemma ql_strictMono {α σ M : ℝ} (hα : 0 ≤ α) (hσ : 0 < σ) {x y : ℝ} (hxy : x < y) :
    ql α σ M x < ql α σ M y := by
  have h := ql_tangent_le α σ M hα y x
  have hd : σ ≤ qlD α σ M y := by
    simp only [qlD]
    linarith [mul_nonneg hα (le_max_left (0 : ℝ) (M - y))]
  nlinarith

private lemma ql_lipschitz {α σ M : ℝ} (hα : 0 ≤ α) (hσ : 0 ≤ σ) (hM : 0 ≤ M)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |ql α σ M x - ql α σ M y| ≤ (α * M + σ) * |x - y| := by
  have hd_le : ∀ t : ℝ, 0 ≤ t → 0 ≤ qlD α σ M t ∧ qlD α σ M t ≤ α * M + σ := by
    intro t ht
    refine ⟨?_, ?_⟩
    · simp only [qlD]
      exact add_nonneg (mul_nonneg hα (le_max_left _ _)) hσ
    · simp only [qlD]
      have hmax : max 0 (M - t) ≤ M := max_le hM (by linarith)
      nlinarith
  have h1 := ql_tangent_le α σ M hα x y
  have h2 := ql_tangent_le α σ M hα y x
  have hdx := hd_le x hx
  have hdy := hd_le y hy
  rw [abs_le]
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
    constructor <;> nlinarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    constructor <;> nlinarith

-- Concrete parameters for the counterexample (h = 2, ℓ = 3)
private noncomputable def α₀ : ℝ := 2
private noncomputable def lam₀ : ℝ := 10000
private noncomputable def δ₀ : ℝ := (1 : ℝ) / 10 ^ 9
private noncomputable def ε₀ : ℝ := 2 * δ₀
private noncomputable def r₀ : ℝ := (50001 : ℝ) / 50000
private noncomputable def a₀ : ℝ := (413 : ℝ) / 1000
private noncomputable def θ₀ : ℝ := (1 : ℝ) / 10 ^ 6
private noncomputable def σ₀ : ℝ := (1 : ℝ) / 10 ^ 9
private noncomputable def S_ex : ℝ := 5000
private noncomputable def T_ex : ℝ := (1 : ℝ) / 10 ^ 6
private noncomputable def α_ex : ℝ := S_ex / T_ex
private noncomputable def w2_0 : ℝ := δ₀ / (1 - θ₀)
private noncomputable def w2_2 : ℝ := (1 : ℝ) / 10 ^ 6
private noncomputable def y2_1 : ℝ := (4113 : ℝ) / 10 ^ 10
private noncomputable def ηbar₀ : ℝ := (1 : ℝ) / 2000

private noncomputable def mkB (c0 c1 c2 : ℝ) : Bundle 3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![c0, c1, c2]

private lemma mkB_0 (c0 c1 c2 : ℝ) : mkB c0 c1 c2 0 = c0 := rfl
private lemma mkB_1 (c0 c1 c2 : ℝ) : mkB c0 c1 c2 1 = c1 := rfl
private lemma mkB_2 (c0 c1 c2 : ℝ) : mkB c0 c1 c2 2 = c2 := rfl

private noncomputable def ω₁ : Bundle 3 := mkB 0 a₀ 0
private noncomputable def ω₂ : Bundle 3 := mkB w2_0 0 w2_2

private noncomputable def u₁ (x : Bundle 3) : ℝ :=
  ql α₀ σ₀ r₀ (x 0) + ql α₀ σ₀ (a₀ + r₀) (x 1) + ql α₀ σ₀ r₀ (x 2)

private noncomputable def u₂ (x : Bundle 3) : ℝ :=
  ql α₀ σ₀ (w2_0 + r₀) (x 0) + (ql α₀ σ₀ (a₀ + r₀) (x 1) + ql α_ex 0 T_ex (x 1)) +
    ql α₀ σ₀ (w2_2 + r₀) (x 2)

private noncomputable def E₀ : Economy (Fin 2) 3 where
  u := fun i => if i = 0 then u₁ else u₂
  ω := fun i => if i = 0 then ω₁ else ω₂
  ω_mem := by
    intro i k
    fin_cases i <;> fin_cases k <;>
      simp [ω₁, ω₂, mkB_0, mkB_1, mkB_2, a₀, w2_0, w2_2, δ₀, θ₀] <;> norm_num

private lemma orthant_uniqueDiffOn : UniqueDiffOn ℝ (orthant 3) := by
  have hconv : Convex ℝ (orthant 3) := by
    intro x hx y hy a b ha hb _ k
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx k)) (mul_nonneg hb (hy k))
  have hint : (interior (orthant 3)).Nonempty := by
    refine ⟨ones 3, mem_interior.mpr ⟨Metric.ball (ones 3) (1 / 2), ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (by norm_num)⟩⟩
    intro z hz k
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hcoord : |(z - ones 3) k| ≤ ‖z - ones 3‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z - ones 3) k
    have hlt : |z k - 1| < 1 / 2 := by
      have : (z - ones 3) k = z k - 1 := rfl
      rw [← this]
      exact lt_of_le_of_lt hcoord hz
    linarith [(abs_lt.mp hlt).1]
  exact uniqueDiffOn_convex hconv hint

private noncomputable def coordCLM (k : Fin 3) : Bundle 3 →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) k

private lemma coordCLM_apply (k : Fin 3) (v : Bundle 3) : coordCLM k v = v k := rfl

private lemma ql_coord_hasFDerivAt (α σ M : ℝ) (k : Fin 3) (x : Bundle 3) :
    HasFDerivAt (fun v : Bundle 3 => ql α σ M (v k)) ((qlD α σ M (x k)) • coordCLM k) x := by
  have h1 : HasDerivAt (ql α σ M) (qlD α σ M (coordCLM k x)) (coordCLM k x) := ql_hasDerivAt _
  exact h1.comp_hasFDerivAt x (coordCLM k).hasFDerivAt

private lemma u₁_hasFDerivAt (x : Bundle 3) :
    HasFDerivAt u₁
      ((qlD α₀ σ₀ r₀ (x 0)) • coordCLM 0 +
       (qlD α₀ σ₀ (a₀ + r₀) (x 1)) • coordCLM 1 +
       (qlD α₀ σ₀ r₀ (x 2)) • coordCLM 2) x :=
  ((ql_coord_hasFDerivAt α₀ σ₀ r₀ 0 x).add (ql_coord_hasFDerivAt α₀ σ₀ (a₀ + r₀) 1 x)).add
    (ql_coord_hasFDerivAt α₀ σ₀ r₀ 2 x)

private lemma u₂_hasFDerivAt (x : Bundle 3) :
    HasFDerivAt u₂
      ((qlD α₀ σ₀ (w2_0 + r₀) (x 0)) • coordCLM 0 +
       ((qlD α₀ σ₀ (a₀ + r₀) (x 1)) • coordCLM 1 +
        (qlD α_ex 0 T_ex (x 1)) • coordCLM 1) +
       (qlD α₀ σ₀ (w2_2 + r₀) (x 2)) • coordCLM 2) x :=
  ((ql_coord_hasFDerivAt α₀ σ₀ (w2_0 + r₀) 0 x).add
    ((ql_coord_hasFDerivAt α₀ σ₀ (a₀ + r₀) 1 x).add (ql_coord_hasFDerivAt α_ex 0 T_ex 1 x))).add
    (ql_coord_hasFDerivAt α₀ σ₀ (w2_2 + r₀) 2 x)

private lemma bundle_sum_apply_33 {ι : Type*} (s : Finset ι) (f : ι → Bundle 3) (a : Fin 3) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma norm_sq_bundle3 (v : Bundle 3) : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

private lemma E₀_standing : StandingAssumptions E₀ α₀ lam₀ r₀ ε₀ := by
  have hα₀ : (0 : ℝ) ≤ α₀ := by unfold α₀; norm_num
  have hσ₀ : (0 : ℝ) < σ₀ := by unfold σ₀; norm_num
  have hα_ex : (0 : ℝ) ≤ α_ex := by unfold α_ex S_ex T_ex; norm_num
  refine
    { contDiff := ?_
      strictMono := ?_
      concave := ?_
      lam_nonneg := by unfold lam₀; norm_num
      lipschitz := ?_
      alpha_pos := by unfold α₀; norm_num
      r_nonneg := by unfold r₀; norm_num
      strongConcave := ?_
      radius := ?_
      normalized := ?_ }
  · intro i
    fin_cases i
    · change ContDiffOn ℝ 1 u₁ (orthant 3)
      have h0 : ContDiff ℝ 1 (fun v : Bundle 3 => ql α₀ σ₀ r₀ (v 0)) :=
        ql_contDiff.comp (coordCLM 0).contDiff
      have h1 : ContDiff ℝ 1 (fun v : Bundle 3 => ql α₀ σ₀ (a₀ + r₀) (v 1)) :=
        ql_contDiff.comp (coordCLM 1).contDiff
      have h2 : ContDiff ℝ 1 (fun v : Bundle 3 => ql α₀ σ₀ r₀ (v 2)) :=
        ql_contDiff.comp (coordCLM 2).contDiff
      exact ((h0.add h1).add h2).contDiffOn
    · change ContDiffOn ℝ 1 u₂ (orthant 3)
      have h0 : ContDiff ℝ 1 (fun v : Bundle 3 => ql α₀ σ₀ (w2_0 + r₀) (v 0)) :=
        ql_contDiff.comp (coordCLM 0).contDiff
      have h1a : ContDiff ℝ 1 (fun v : Bundle 3 => ql α₀ σ₀ (a₀ + r₀) (v 1)) :=
        ql_contDiff.comp (coordCLM 1).contDiff
      have h1b : ContDiff ℝ 1 (fun v : Bundle 3 => ql α_ex 0 T_ex (v 1)) :=
        ql_contDiff.comp (coordCLM 1).contDiff
      have h2 : ContDiff ℝ 1 (fun v : Bundle 3 => ql α₀ σ₀ (w2_2 + r₀) (v 2)) :=
        ql_contDiff.comp (coordCLM 2).contDiff
      exact ((h0.add (h1a.add h1b)).add h2).contDiffOn
  · intro i x _ y _ hle hne
    have hex : ∃ k : Fin 3, x k < y k := by
      by_contra hall
      push Not at hall
      apply hne
      ext k
      exact le_antisymm (hle k) (hall k)
    rcases hex with ⟨k, hk⟩
    fin_cases i
    · change u₁ x < u₁ y
      unfold u₁
      have h0 := ql_mono hα₀ hσ₀.le (M := r₀) (hle 0)
      have h1 := ql_mono hα₀ hσ₀.le (M := a₀ + r₀) (hle 1)
      have h2 := ql_mono hα₀ hσ₀.le (M := r₀) (hle 2)
      fin_cases k
      · dsimp at hk; linarith [ql_strictMono hα₀ hσ₀ (M := r₀) hk]
      · dsimp at hk; linarith [ql_strictMono hα₀ hσ₀ (M := a₀ + r₀) hk]
      · dsimp at hk; linarith [ql_strictMono hα₀ hσ₀ (M := r₀) hk]
    · change u₂ x < u₂ y
      unfold u₂
      have h0 := ql_mono hα₀ hσ₀.le (M := w2_0 + r₀) (hle 0)
      have h1a := ql_mono hα₀ hσ₀.le (M := a₀ + r₀) (hle 1)
      have h1b := ql_mono hα_ex le_rfl (M := T_ex) (hle 1)
      have h2 := ql_mono hα₀ hσ₀.le (M := w2_2 + r₀) (hle 2)
      fin_cases k
      · dsimp at hk; linarith [ql_strictMono hα₀ hσ₀ (M := w2_0 + r₀) hk]
      · dsimp at hk; linarith [ql_strictMono hα₀ hσ₀ (M := a₀ + r₀) hk]
      · dsimp at hk; linarith [ql_strictMono hα₀ hσ₀ (M := w2_2 + r₀) hk]
  · intro i
    have hconv_orth : Convex ℝ (orthant 3) := by
      intro x hx y hy a b ha hb _ k
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hx k)) (mul_nonneg hb (hy k))
    refine ⟨hconv_orth, fun x _ y _ a b ha hb hab => ?_⟩
    fin_cases i
    · change a * u₁ x + b * u₁ y ≤ u₁ (a • x + b • y)
      unfold u₁
      have h0 := (ql_concaveOn (σ := σ₀) (M := r₀) hα₀).2 (Set.mem_univ (x 0))
        (Set.mem_univ (y 0)) ha hb hab
      have h1 := (ql_concaveOn (σ := σ₀) (M := a₀ + r₀) hα₀).2 (Set.mem_univ (x 1))
        (Set.mem_univ (y 1)) ha hb hab
      have h2 := (ql_concaveOn (σ := σ₀) (M := r₀) hα₀).2 (Set.mem_univ (x 2))
        (Set.mem_univ (y 2)) ha hb hab
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1 h2 ⊢
      linarith
    · change a * u₂ x + b * u₂ y ≤ u₂ (a • x + b • y)
      unfold u₂
      have h0 := (ql_concaveOn (σ := σ₀) (M := w2_0 + r₀) hα₀).2 (Set.mem_univ (x 0))
        (Set.mem_univ (y 0)) ha hb hab
      have h1a := (ql_concaveOn (σ := σ₀) (M := a₀ + r₀) hα₀).2 (Set.mem_univ (x 1))
        (Set.mem_univ (y 1)) ha hb hab
      have h1b := (ql_concaveOn (σ := 0) (M := T_ex) hα_ex).2 (Set.mem_univ (x 1))
        (Set.mem_univ (y 1)) ha hb hab
      have h2 := (ql_concaveOn (σ := σ₀) (M := w2_2 + r₀) hα₀).2 (Set.mem_univ (x 2))
        (Set.mem_univ (y 2)) ha hb hab
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1a h1b h2 ⊢
      linarith
  · intro i x hx y hy
    have hc0 : |x 0 - y 0| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
    have hc1 : |x 1 - y 1| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 1
    have hc2 : |x 2 - y 2| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 2
    fin_cases i
    · change |u₁ x - u₁ y| ≤ lam₀ * ‖x - y‖
      unfold u₁
      have h0 := ql_lipschitz (M := r₀) hα₀ hσ₀.le (by unfold r₀; norm_num) (hx 0) (hy 0)
      have h1 := ql_lipschitz (M := a₀ + r₀) hα₀ hσ₀.le (by unfold a₀ r₀; norm_num) (hx 1) (hy 1)
      have h2 := ql_lipschitz (M := r₀) hα₀ hσ₀.le (by unfold r₀; norm_num) (hx 2) (hy 2)
      have htri : |ql α₀ σ₀ r₀ (x 0) + ql α₀ σ₀ (a₀ + r₀) (x 1) + ql α₀ σ₀ r₀ (x 2) -
          (ql α₀ σ₀ r₀ (y 0) + ql α₀ σ₀ (a₀ + r₀) (y 1) + ql α₀ σ₀ r₀ (y 2))| ≤
          |ql α₀ σ₀ r₀ (x 0) - ql α₀ σ₀ r₀ (y 0)| +
          |ql α₀ σ₀ (a₀ + r₀) (x 1) - ql α₀ σ₀ (a₀ + r₀) (y 1)| +
          |ql α₀ σ₀ r₀ (x 2) - ql α₀ σ₀ r₀ (y 2)| := by
        have heq : ql α₀ σ₀ r₀ (x 0) + ql α₀ σ₀ (a₀ + r₀) (x 1) + ql α₀ σ₀ r₀ (x 2) -
            (ql α₀ σ₀ r₀ (y 0) + ql α₀ σ₀ (a₀ + r₀) (y 1) + ql α₀ σ₀ r₀ (y 2)) =
            (ql α₀ σ₀ r₀ (x 0) - ql α₀ σ₀ r₀ (y 0)) +
            (ql α₀ σ₀ (a₀ + r₀) (x 1) - ql α₀ σ₀ (a₀ + r₀) (y 1)) +
            (ql α₀ σ₀ r₀ (x 2) - ql α₀ σ₀ r₀ (y 2)) := by ring
        rw [heq]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      have hsumL : (α₀ * r₀ + σ₀) + (α₀ * (a₀ + r₀) + σ₀) + (α₀ * r₀ + σ₀) ≤ lam₀ := by
        unfold α₀ σ₀ r₀ a₀ lam₀; norm_num
      have hL0 : 0 ≤ α₀ * r₀ + σ₀ := by unfold α₀ r₀ σ₀; norm_num
      have hL1 : 0 ≤ α₀ * (a₀ + r₀) + σ₀ := by unfold α₀ a₀ r₀ σ₀; norm_num
      nlinarith [norm_nonneg (x - y)]
    · change |u₂ x - u₂ y| ≤ lam₀ * ‖x - y‖
      unfold u₂
      have h0 := ql_lipschitz (M := w2_0 + r₀) hα₀ hσ₀.le (by unfold w2_0 δ₀ θ₀ r₀; norm_num) (hx 0) (hy 0)
      have h1a := ql_lipschitz (M := a₀ + r₀) hα₀ hσ₀.le (by unfold a₀ r₀; norm_num) (hx 1) (hy 1)
      have h1b := ql_lipschitz (M := T_ex) hα_ex le_rfl (by unfold T_ex; norm_num) (hx 1) (hy 1)
      have h2 := ql_lipschitz (M := w2_2 + r₀) hα₀ hσ₀.le (by unfold w2_2 r₀; norm_num) (hx 2) (hy 2)
      have htri : |ql α₀ σ₀ (w2_0 + r₀) (x 0) + (ql α₀ σ₀ (a₀ + r₀) (x 1) + ql α_ex 0 T_ex (x 1)) +
            ql α₀ σ₀ (w2_2 + r₀) (x 2) -
          (ql α₀ σ₀ (w2_0 + r₀) (y 0) + (ql α₀ σ₀ (a₀ + r₀) (y 1) + ql α_ex 0 T_ex (y 1)) +
            ql α₀ σ₀ (w2_2 + r₀) (y 2))| ≤
          |ql α₀ σ₀ (w2_0 + r₀) (x 0) - ql α₀ σ₀ (w2_0 + r₀) (y 0)| +
          (|ql α₀ σ₀ (a₀ + r₀) (x 1) - ql α₀ σ₀ (a₀ + r₀) (y 1)| +
           |ql α_ex 0 T_ex (x 1) - ql α_ex 0 T_ex (y 1)|) +
          |ql α₀ σ₀ (w2_2 + r₀) (x 2) - ql α₀ σ₀ (w2_2 + r₀) (y 2)| := by
        have heq : ql α₀ σ₀ (w2_0 + r₀) (x 0) + (ql α₀ σ₀ (a₀ + r₀) (x 1) + ql α_ex 0 T_ex (x 1)) +
              ql α₀ σ₀ (w2_2 + r₀) (x 2) -
            (ql α₀ σ₀ (w2_0 + r₀) (y 0) + (ql α₀ σ₀ (a₀ + r₀) (y 1) + ql α_ex 0 T_ex (y 1)) +
              ql α₀ σ₀ (w2_2 + r₀) (y 2)) =
            (ql α₀ σ₀ (w2_0 + r₀) (x 0) - ql α₀ σ₀ (w2_0 + r₀) (y 0)) +
            ((ql α₀ σ₀ (a₀ + r₀) (x 1) - ql α₀ σ₀ (a₀ + r₀) (y 1)) +
             (ql α_ex 0 T_ex (x 1) - ql α_ex 0 T_ex (y 1))) +
            (ql α₀ σ₀ (w2_2 + r₀) (x 2) - ql α₀ σ₀ (w2_2 + r₀) (y 2)) := by ring
        rw [heq]
        refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
        exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
      have hsumL : (α₀ * (w2_0 + r₀) + σ₀) + ((α₀ * (a₀ + r₀) + σ₀) + (α_ex * T_ex + 0)) +
          (α₀ * (w2_2 + r₀) + σ₀) ≤ lam₀ := by
        unfold α₀ σ₀ r₀ a₀ w2_0 δ₀ θ₀ w2_2 α_ex S_ex T_ex lam₀; norm_num
      have hL0 : 0 ≤ α₀ * (w2_0 + r₀) + σ₀ := by unfold α₀ w2_0 δ₀ θ₀ r₀ σ₀; norm_num
      have hL1a : 0 ≤ α₀ * (a₀ + r₀) + σ₀ := by unfold α₀ a₀ r₀ σ₀; norm_num
      have hL1b : 0 ≤ α_ex * T_ex + 0 := by unfold α_ex S_ex T_ex; norm_num
      have hL2 : 0 ≤ α₀ * (w2_2 + r₀) + σ₀ := by unfold α₀ w2_2 r₀ σ₀; norm_num
      nlinarith [norm_nonneg (x - y)]
  · intro i x hx y hy
    have hball_le : ∀ v : Bundle 3, ∀ ω : Bundle 3, v ∈ Metric.closedBall ω r₀ →
        ∀ k : Fin 3, v k ≤ ω k + r₀ := by
      intro v ω hv k
      rw [Metric.mem_closedBall, dist_eq_norm] at hv
      have h1 : |v k - ω k| ≤ ‖v - ω‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v - ω) k
      linarith [(abs_le.mp (h1.trans hv)).2]
    fin_cases i
    · change u₁ y ≤ u₁ x + fderivWithin ℝ u₁ (orthant 3) x (y - x) - α₀ / 2 * ‖y - x‖ ^ 2
      have hfd := (u₁_hasFDerivAt x).hasFDerivWithinAt.fderivWithin (orthant_uniqueDiffOn x hx.2)
      rw [hfd]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
        coordCLM_apply, PiLp.sub_apply]
      have hx0 : x 0 ≤ r₀ := by simpa [ω₁, mkB_0] using hball_le x ω₁ hx.1 0
      have hy0 : y 0 ≤ r₀ := by simpa [ω₁, mkB_0] using hball_le y ω₁ hy.1 0
      have hx1 : x 1 ≤ a₀ + r₀ := by simpa [ω₁, mkB_1] using hball_le x ω₁ hx.1 1
      have hy1 : y 1 ≤ a₀ + r₀ := by simpa [ω₁, mkB_1] using hball_le y ω₁ hy.1 1
      have hx2 : x 2 ≤ r₀ := by simpa [ω₁, mkB_2] using hball_le x ω₁ hx.1 2
      have hy2 : y 2 ≤ r₀ := by simpa [ω₁, mkB_2] using hball_le y ω₁ hy.1 2
      have e0 := ql_strong_eq (α := α₀) (σ := σ₀) hx0 hy0
      have e1 := ql_strong_eq (α := α₀) (σ := σ₀) hx1 hy1
      have e2 := ql_strong_eq (α := α₀) (σ := σ₀) hx2 hy2
      have hnsq := norm_sq_bundle3 (y - x)
      simp only [PiLp.sub_apply] at hnsq
      unfold u₁
      rw [hnsq]
      linarith
    · change u₂ y ≤ u₂ x + fderivWithin ℝ u₂ (orthant 3) x (y - x) - α₀ / 2 * ‖y - x‖ ^ 2
      have hfd := (u₂_hasFDerivAt x).hasFDerivWithinAt.fderivWithin (orthant_uniqueDiffOn x hx.2)
      rw [hfd]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
        coordCLM_apply, PiLp.sub_apply]
      have hx0 : x 0 ≤ w2_0 + r₀ := by simpa [ω₂, mkB_0] using hball_le x ω₂ hx.1 0
      have hy0 : y 0 ≤ w2_0 + r₀ := by simpa [ω₂, mkB_0] using hball_le y ω₂ hy.1 0
      have hx1 : x 1 ≤ a₀ + r₀ := by
        have h := hball_le x ω₂ hx.1 1
        simp only [ω₂, mkB_1] at h
        have ha : 0 ≤ a₀ := by unfold a₀; norm_num
        linarith
      have hy1 : y 1 ≤ a₀ + r₀ := by
        have h := hball_le y ω₂ hy.1 1
        simp only [ω₂, mkB_1] at h
        have ha : 0 ≤ a₀ := by unfold a₀; norm_num
        linarith
      have hx2 : x 2 ≤ w2_2 + r₀ := by simpa [ω₂, mkB_2] using hball_le x ω₂ hx.1 2
      have hy2 : y 2 ≤ w2_2 + r₀ := by simpa [ω₂, mkB_2] using hball_le y ω₂ hy.1 2
      have e0 := ql_strong_eq (α := α₀) (σ := σ₀) hx0 hy0
      have e1a := ql_strong_eq (α := α₀) (σ := σ₀) hx1 hy1
      have e1b := ql_tangent_le α_ex 0 T_ex hα_ex (x 1) (y 1)
      have e2 := ql_strong_eq (α := α₀) (σ := σ₀) hx2 hy2
      have hnsq := norm_sq_bundle3 (y - x)
      simp only [PiLp.sub_apply] at hnsq
      unfold u₂
      rw [hnsq]
      linarith
  · rw [Fintype.card_fin]
    unfold ε₀ δ₀ lam₀ α₀ r₀
    norm_num
  · intro alloc halloc i
    have hcoord_le : ∀ j : Fin 2, ∀ k : Fin 3, alloc j k ≤ (ω₁ + ω₂) k := by
      intro j k
      have hsum : (∑ m : Fin 2, alloc m) k = (∑ m : Fin 2, E₀.ω m) k := by rw [halloc.2]
      rw [bundle_sum_apply_33, bundle_sum_apply_33, Fin.sum_univ_two, Fin.sum_univ_two] at hsum
      have h0 : 0 ≤ alloc 0 k := halloc.1 0 k
      have h1 : 0 ≤ alloc 1 k := halloc.1 1 k
      have hωeq : E₀.ω 0 k + E₀.ω 1 k = (ω₁ + ω₂) k := by simp [E₀, PiLp.add_apply]
      fin_cases j
      · change alloc 0 k ≤ (ω₁ + ω₂) k; linarith
      · change alloc 1 k ≤ (ω₁ + ω₂) k; linarith
    have hW0 : (ω₁ + ω₂) 0 = w2_0 := by simp [ω₁, ω₂, mkB_0]
    have hW1 : (ω₁ + ω₂) 1 = a₀ := by simp [ω₁, ω₂, mkB_1]
    have hW2 : (ω₁ + ω₂) 2 = w2_2 := by simp [ω₁, ω₂, mkB_2]
    fin_cases i
    · change 0 ≤ u₁ (alloc 0) ∧ u₁ (alloc 0) < 1
      unfold u₁
      have hl0 := ql_mono hα₀ hσ₀.le (M := r₀) (halloc.1 0 0)
      have hl1 := ql_mono hα₀ hσ₀.le (M := a₀ + r₀) (halloc.1 0 1)
      have hl2 := ql_mono hα₀ hσ₀.le (M := r₀) (halloc.1 0 2)
      have hu0 := ql_mono hα₀ hσ₀.le (M := r₀) (show alloc 0 0 ≤ w2_0 by linarith [hcoord_le 0 0, hW0])
      have hu1 := ql_mono hα₀ hσ₀.le (M := a₀ + r₀) (show alloc 0 1 ≤ a₀ by linarith [hcoord_le 0 1, hW1])
      have hu2 := ql_mono hα₀ hσ₀.le (M := r₀) (show alloc 0 2 ≤ w2_2 by linarith [hcoord_le 0 2, hW2])
      have hzero : ql α₀ σ₀ r₀ 0 + ql α₀ σ₀ (a₀ + r₀) 0 + ql α₀ σ₀ r₀ 0 = 0 := by
        unfold ql α₀ σ₀ r₀ a₀; norm_num
      have htop : ql α₀ σ₀ r₀ w2_0 + ql α₀ σ₀ (a₀ + r₀) a₀ + ql α₀ σ₀ r₀ w2_2 < 1 := by
        unfold ql w2_0 w2_2 α₀ σ₀ r₀ a₀ δ₀ θ₀; norm_num
      exact ⟨by linarith, by linarith⟩
    · change 0 ≤ u₂ (alloc 1) ∧ u₂ (alloc 1) < 1
      unfold u₂
      have hl0 := ql_mono hα₀ hσ₀.le (M := w2_0 + r₀) (halloc.1 1 0)
      have hl1a := ql_mono hα₀ hσ₀.le (M := a₀ + r₀) (halloc.1 1 1)
      have hl1b := ql_mono hα_ex le_rfl (M := T_ex) (halloc.1 1 1)
      have hl2 := ql_mono hα₀ hσ₀.le (M := w2_2 + r₀) (halloc.1 1 2)
      have hu0 := ql_mono hα₀ hσ₀.le (M := w2_0 + r₀) (show alloc 1 0 ≤ w2_0 by linarith [hcoord_le 1 0, hW0])
      have hu1a := ql_mono hα₀ hσ₀.le (M := a₀ + r₀) (show alloc 1 1 ≤ a₀ by linarith [hcoord_le 1 1, hW1])
      have hu1b := ql_mono hα_ex le_rfl (M := T_ex) (show alloc 1 1 ≤ a₀ by linarith [hcoord_le 1 1, hW1])
      have hu2 := ql_mono hα₀ hσ₀.le (M := w2_2 + r₀) (show alloc 1 2 ≤ w2_2 by linarith [hcoord_le 1 2, hW2])
      have hzero : ql α₀ σ₀ (w2_0 + r₀) 0 + (ql α₀ σ₀ (a₀ + r₀) 0 + ql α_ex 0 T_ex 0) +
          ql α₀ σ₀ (w2_2 + r₀) 0 = 0 := by
        unfold ql w2_0 w2_2 α_ex α₀ σ₀ r₀ a₀ δ₀ θ₀ S_ex T_ex; norm_num
      have htop : ql α₀ σ₀ (w2_0 + r₀) w2_0 + (ql α₀ σ₀ (a₀ + r₀) a₀ + ql α_ex 0 T_ex a₀) +
          ql α₀ σ₀ (w2_2 + r₀) w2_2 < 1 := by
        unfold ql w2_0 w2_2 α_ex α₀ σ₀ r₀ a₀ δ₀ θ₀ S_ex T_ex; norm_num
      exact ⟨by linarith, by linarith⟩

private lemma E₀_hnorm :
    ∀ alloc : Fin 2 → Bundle 3, IsAllocation E₀ alloc → ∀ i, E₀.u i (alloc i) < 1 - ηbar₀ := by
  have hα₀ : (0 : ℝ) ≤ α₀ := by unfold α₀; norm_num
  have hσ₀ : (0 : ℝ) < σ₀ := by unfold σ₀; norm_num
  have hα_ex : (0 : ℝ) ≤ α_ex := by unfold α_ex S_ex T_ex; norm_num
  intro alloc halloc i
  have hcoord_le : ∀ j : Fin 2, ∀ k : Fin 3, alloc j k ≤ (ω₁ + ω₂) k := by
    intro j k
    have hsum : (∑ m : Fin 2, alloc m) k = (∑ m : Fin 2, E₀.ω m) k := by rw [halloc.2]
    rw [bundle_sum_apply_33, bundle_sum_apply_33, Fin.sum_univ_two, Fin.sum_univ_two] at hsum
    have h0 : 0 ≤ alloc 0 k := halloc.1 0 k
    have h1 : 0 ≤ alloc 1 k := halloc.1 1 k
    have hωeq : E₀.ω 0 k + E₀.ω 1 k = (ω₁ + ω₂) k := by simp [E₀, PiLp.add_apply]
    fin_cases j
    · change alloc 0 k ≤ (ω₁ + ω₂) k; linarith
    · change alloc 1 k ≤ (ω₁ + ω₂) k; linarith
  have hW0 : (ω₁ + ω₂) 0 = w2_0 := by simp [ω₁, ω₂, mkB_0]
  have hW1 : (ω₁ + ω₂) 1 = a₀ := by simp [ω₁, ω₂, mkB_1]
  have hW2 : (ω₁ + ω₂) 2 = w2_2 := by simp [ω₁, ω₂, mkB_2]
  fin_cases i
  · change u₁ (alloc 0) < 1 - ηbar₀
    unfold u₁
    have hu0 := ql_mono hα₀ hσ₀.le (M := r₀) (show alloc 0 0 ≤ w2_0 by linarith [hcoord_le 0 0, hW0])
    have hu1 := ql_mono hα₀ hσ₀.le (M := a₀ + r₀) (show alloc 0 1 ≤ a₀ by linarith [hcoord_le 0 1, hW1])
    have hu2 := ql_mono hα₀ hσ₀.le (M := r₀) (show alloc 0 2 ≤ w2_2 by linarith [hcoord_le 0 2, hW2])
    have htop : ql α₀ σ₀ r₀ w2_0 + ql α₀ σ₀ (a₀ + r₀) a₀ + ql α₀ σ₀ r₀ w2_2 < 1 - ηbar₀ := by
      unfold ql w2_0 w2_2 α₀ σ₀ r₀ a₀ δ₀ θ₀ ηbar₀; norm_num
    linarith
  · change u₂ (alloc 1) < 1 - ηbar₀
    unfold u₂
    have hu0 := ql_mono hα₀ hσ₀.le (M := w2_0 + r₀) (show alloc 1 0 ≤ w2_0 by linarith [hcoord_le 1 0, hW0])
    have hu1a := ql_mono hα₀ hσ₀.le (M := a₀ + r₀) (show alloc 1 1 ≤ a₀ by linarith [hcoord_le 1 1, hW1])
    have hu1b := ql_mono hα_ex le_rfl (M := T_ex) (show alloc 1 1 ≤ a₀ by linarith [hcoord_le 1 1, hW1])
    have hu2 := ql_mono hα₀ hσ₀.le (M := w2_2 + r₀) (show alloc 1 2 ≤ w2_2 by linarith [hcoord_le 1 2, hW2])
    have htop : ql α₀ σ₀ (w2_0 + r₀) w2_0 + (ql α₀ σ₀ (a₀ + r₀) a₀ + ql α_ex 0 T_ex a₀) +
        ql α₀ σ₀ (w2_2 + r₀) w2_2 < 1 - ηbar₀ := by
      unfold ql w2_0 w2_2 α_ex α₀ σ₀ r₀ a₀ δ₀ θ₀ S_ex T_ex ηbar₀; norm_num
    linarith

private noncomputable def y₀ : Fin 2 → Bundle 3 :=
  fun i => if i = 0 then mkB 0 (a₀ - y2_1) 0 else mkB w2_0 y2_1 w2_2

private lemma y₀_isAllocation : IsAllocation E₀ y₀ := by
  refine ⟨?_, ?_⟩
  · intro i k
    fin_cases i <;> fin_cases k <;>
      simp [y₀, mkB_0, mkB_1, mkB_2, a₀, y2_1, w2_0, w2_2, δ₀, θ₀] <;> norm_num
  · rw [Fin.sum_univ_two, Fin.sum_univ_two]
    ext k
    simp only [PiLp.add_apply, y₀, E₀, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
    fin_cases k <;> simp [ω₁, ω₂, mkB_0, mkB_1, mkB_2]

-- Witness trades z₁ ∈ Q₁⁰, z₂ ∈ Q₂⁰ with θ₀ • z₁ + (1 - θ₀) • z₂ = (-δ₀) • ones 3
private noncomputable def z₁ : Bundle 3 := mkB 0 (-a₀) (19 / 20)
private noncomputable def z₂ : Bundle 3 :=
  mkB (-w2_0) ((-δ₀ + θ₀ * a₀) / (1 - θ₀)) ((-δ₀ - θ₀ * (19 / 20)) / (1 - θ₀))

private lemma witness_lhs :
    (-(ε₀ / (2 : ℕ))) • ones 3 ∈ convexHull ℝ (⋃ i, tradeSet E₀ y₀ 0 i) := by
  have hz1_mem : z₁ ∈ tradeSet E₀ y₀ 0 0 := by
    refine ⟨?_, ?_⟩
    · intro k
      simp only [PiLp.add_apply, E₀, ↓reduceIte]
      fin_cases k <;> simp [z₁, ω₁, mkB_0, mkB_1, mkB_2] <;> norm_num
    · change u₁ (y₀ 0) + 0 ≤ u₁ (z₁ + ω₁)
      have hz1w : z₁ + ω₁ = mkB 0 0 (19 / 20) := by
        ext k; simp only [PiLp.add_apply]
        fin_cases k <;> simp [z₁, ω₁, mkB_0, mkB_1, mkB_2]
      rw [hz1w]
      unfold u₁ y₀ ql α₀ σ₀ r₀ a₀ y2_1
      simp only [↓reduceIte, mkB_0, mkB_1, mkB_2]
      norm_num
  have hz2_mem : z₂ ∈ tradeSet E₀ y₀ 0 1 := by
    refine ⟨?_, ?_⟩
    · intro k
      simp only [PiLp.add_apply, E₀, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
      fin_cases k <;> simp [z₂, ω₂, mkB_0, mkB_1, mkB_2, w2_0, w2_2, δ₀, θ₀, a₀] <;> norm_num
    · change u₂ (y₀ 1) + 0 ≤ u₂ (z₂ + ω₂)
      have hz2w : z₂ + ω₂ = mkB 0 ((-δ₀ + θ₀ * a₀) / (1 - θ₀))
          (w2_2 + (-δ₀ - θ₀ * (19 / 20)) / (1 - θ₀)) := by
        ext k; simp only [PiLp.add_apply]
        fin_cases k <;> simp [z₂, ω₂, mkB_0, mkB_1, mkB_2] <;> ring
      rw [hz2w]
      unfold u₂ y₀ ql α₀ σ₀ r₀ a₀ w2_0 w2_2 y2_1 δ₀ θ₀ α_ex S_ex T_ex
      simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, mkB_0, mkB_1, mkB_2]
      norm_num
  have hcomb : θ₀ • z₁ + (1 - θ₀) • z₂ = (-(ε₀ / (2 : ℕ))) • ones 3 := by
    ext k
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hones : (ones 3) k = 1 := rfl
    rw [hones]
    fin_cases k <;> simp [z₁, z₂, mkB_0, mkB_1, mkB_2, ε₀, δ₀, θ₀, a₀, w2_0] <;> norm_num
  rw [← hcomb]
  have h1 : z₁ ∈ convexHull ℝ (⋃ i, tradeSet E₀ y₀ 0 i) :=
    subset_convexHull ℝ _ (Set.mem_iUnion.mpr ⟨0, hz1_mem⟩)
  have h2 : z₂ ∈ convexHull ℝ (⋃ i, tradeSet E₀ y₀ 0 i) :=
    subset_convexHull ℝ _ (Set.mem_iUnion.mpr ⟨1, hz2_mem⟩)
  exact (convex_convexHull ℝ _) h1 h2 (by unfold θ₀; norm_num) (by unfold θ₀; norm_num) (by ring)

-- Separating hyperplane showing (-δ₀) • ones 3 ∉ convexHull ℝ (⋃ i, Q̂_i)
private lemma not_mem_rhs :
    (-(ε₀ / (2 : ℕ))) • ones 3 ∉ convexHull ℝ (⋃ i, tradeSet E₀ y₀ 0 i ∩
      Metric.closedBall 0 (Real.sqrt (2 * (lam₀ * (3 : ℕ) * (ε₀ / (2 : ℕ)) + 1) / α₀))) := by
  set γ : ℝ := Real.sqrt (2 * (lam₀ * (3 : ℕ) * (ε₀ / (2 : ℕ)) + 1) / α₀) with hγ_def
  have hγ_sq : γ ^ 2 = 1 + 3 / 10 ^ 5 := by
    rw [hγ_def, Real.sq_sqrt]
    · unfold lam₀ ε₀ δ₀ α₀; norm_num
    · unfold lam₀ ε₀ δ₀ α₀; norm_num
  -- Explicit separating vector p = (p0, p1, p2) with p0 + p1 + p2 = 1
  let c_sep : ℝ := (33 : ℝ) / (4 * 10 ^ 13)
  let x2_1 : ℝ := (-δ₀ + θ₀ * a₀) / (1 - θ₀)
  let x2_2 : ℝ := w2_2 + (-δ₀ - θ₀ * (19 / 20)) / (1 - θ₀)
  let g2_val : ℝ := qlD α₀ σ₀ (a₀ + r₀) x2_1 + qlD α_ex 0 T_ex x2_1
  let g3_val : ℝ := qlD α₀ σ₀ (w2_2 + r₀) x2_2
  let p1 : ℝ := c_sep * g2_val
  let p2 : ℝ := c_sep * g3_val
  let p0 : ℝ := 1 - p1 - p2
  let p : Bundle 3 := mkB p0 p1 p2
  have hg2_eq : g2_val = α₀ * (a₀ + r₀ - x2_1) + σ₀ + α_ex * (T_ex - x2_1) := by
    simp only [g2_val]
    rw [qlD_of_le (by unfold x2_1 δ₀ θ₀ a₀ r₀; norm_num),
        qlD_of_le (by unfold x2_1 δ₀ θ₀ a₀ T_ex; norm_num)]
    ring
  have hg3_eq : g3_val = α₀ * (w2_2 + r₀ - x2_2) + σ₀ := by
    simp only [g3_val]
    rw [qlD_of_le (by unfold x2_2 w2_2 δ₀ θ₀ r₀; norm_num)]
  have hp0_pos : 0 < p0 := by
    simp only [p0, p1, p2, hg2_eq, hg3_eq]
    unfold c_sep x2_1 x2_2 α₀ σ₀ a₀ r₀ δ₀ θ₀ α_ex S_ex T_ex w2_2; norm_num
  have hp1_pos : 0 < p1 := by
    simp only [p1, hg2_eq]
    unfold c_sep x2_1 α₀ σ₀ a₀ r₀ δ₀ θ₀ α_ex S_ex T_ex; norm_num
  have hp2_pos : 0 < p2 := by
    simp only [p2, hg3_eq]
    unfold c_sep x2_2 α₀ σ₀ w2_2 r₀ δ₀ θ₀; norm_num
  -- Show value p z > -δ₀ for EVERY z ∈ Q̂_0 ∪ Q̂_1
  have hsep_all : ∀ z ∈ ⋃ i, tradeSet E₀ y₀ 0 i ∩ Metric.closedBall 0 γ, -δ₀ < value p z := by
    intro z hz
    rcases Set.mem_iUnion.mp hz with ⟨i, hi_trade, hi_ball⟩
    have hval_z : value p z = p0 * z 0 + p1 * z 1 + p2 * z 2 := by
      simp only [value, Fin.sum_univ_three, p, mkB_0, mkB_1, mkB_2]
    rw [hval_z]
    fin_cases i
    · -- Consumer 0 (bounded by ‖z‖ ≤ γ): 3-case arithmetic check
      have hz0_nn : 0 ≤ z 0 := by
        have h := hi_trade.1 0; simp [E₀, ω₁, mkB_0] at h; exact h
      have hz1_ge : -a₀ ≤ z 1 := by
        have h := hi_trade.1 1; simp [E₀, ω₁, mkB_1] at h; linarith
      have hz2_nn : 0 ≤ z 2 := by
        have h := hi_trade.1 2; simp [E₀, ω₁, mkB_2] at h; exact h
      by_cases hA : (2 : ℝ) / 10 ^ 9 ≤ z 0
      · -- Case A: z 0 ≥ 2e-9
        have hnum : -δ₀ < p0 * ((2 : ℝ) / 10 ^ 9) + p1 * (-a₀) := by
          simp only [p0, p1, p2, hg2_eq, hg3_eq]
          unfold c_sep x2_1 x2_2 α₀ σ₀ a₀ r₀ δ₀ θ₀ α_ex S_ex T_ex w2_2; norm_num
        nlinarith
      · push Not at hA
        by_cases hB : -((4116 : ℝ) / 10000) ≤ z 1
        · -- Case B: z 1 ≥ -0.4116
          have hnum : -δ₀ < p1 * (-((4116 : ℝ) / 10000)) := by
            simp only [p1, hg2_eq]
            unfold c_sep x2_1 α₀ σ₀ a₀ r₀ δ₀ θ₀ α_ex S_ex T_ex; norm_num
          nlinarith
        · -- Case C: z 0 < 2e-9, z 1 < -0.4116, ‖z‖ ≤ γ ⇒ u₁(z + ω₁) < u₁(y₀ 0), contradiction!
          push Not at hB
          exfalso
          rw [Metric.mem_closedBall, dist_zero_right] at hi_ball
          have hnsq : (z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2 ≤ γ ^ 2 := by
            rw [← norm_sq_bundle3 z]
            exact pow_le_pow_left₀ (norm_nonneg z) hi_ball 2
          have hz2_le : z 2 ≤ (9114 : ℝ) / 10000 := by
            have hsq : (z 2) ^ 2 ≤ ((9114 : ℝ) / 10000) ^ 2 := by
              rw [hγ_sq] at hnsq
              nlinarith [sq_nonneg (z 0)]
            nlinarith
          have hα₀ : (0 : ℝ) ≤ α₀ := by unfold α₀; norm_num
          have hσ₀ : (0 : ℝ) ≤ σ₀ := by unfold σ₀; norm_num
          have hu_le : u₁ (z + ω₁) ≤ ql α₀ σ₀ r₀ ((2 : ℝ) / 10 ^ 9) +
              ql α₀ σ₀ (a₀ + r₀) (a₀ - (4116 : ℝ) / 10000) +
              ql α₀ σ₀ r₀ ((9114 : ℝ) / 10000) := by
            unfold u₁
            simp only [PiLp.add_apply, ω₁, mkB_0, mkB_1, mkB_2, add_zero]
            have h0 := ql_mono hα₀ hσ₀ (M := r₀) hA.le
            have h1 := ql_mono hα₀ hσ₀ (M := a₀ + r₀) (by linarith : z 1 + a₀ ≤ a₀ - (4116 : ℝ) / 10000)
            have h2 := ql_mono hα₀ hσ₀ (M := r₀) hz2_le
            linarith
          have hu_lt : ql α₀ σ₀ r₀ ((2 : ℝ) / 10 ^ 9) +
              ql α₀ σ₀ (a₀ + r₀) (a₀ - (4116 : ℝ) / 10000) +
              ql α₀ σ₀ r₀ ((9114 : ℝ) / 10000) < u₁ (y₀ 0) := by
            unfold u₁ y₀ ql α₀ σ₀ r₀ a₀ y2_1
            simp only [↓reduceIte, mkB_0, mkB_1, mkB_2]
            norm_num
          have hu_ge : u₁ (y₀ 0) + 0 ≤ u₁ (z + ω₁) := hi_trade.2
          linarith
    · -- Consumer 1: global concavity certificate at x₂ = (0, x2_1, x2_2)
      dsimp at hi_trade
      have hα₀ : (0 : ℝ) ≤ α₀ := by unfold α₀; norm_num
      have hα_ex : (0 : ℝ) ≤ α_ex := by unfold α_ex S_ex T_ex; norm_num
      have hx0_nn : 0 ≤ (z + ω₂) 0 := hi_trade.1 0
      have ht0 := ql_tangent_le α₀ σ₀ (w2_0 + r₀) hα₀ 0 ((z + ω₂) 0)
      have ht1a := ql_tangent_le α₀ σ₀ (a₀ + r₀) hα₀ x2_1 ((z + ω₂) 1)
      have ht1b := ql_tangent_le α_ex 0 T_ex hα_ex x2_1 ((z + ω₂) 1)
      have ht2 := ql_tangent_le α₀ σ₀ (w2_2 + r₀) hα₀ x2_2 ((z + ω₂) 2)
      have hu_ge : u₂ (y₀ 1) ≤ u₂ (z + ω₂) := by
        have h := hi_trade.2
        change u₂ (y₀ 1) + 0 ≤ u₂ (z + ω₂) at h
        linarith
      have hconc_ineq : u₂ (y₀ 1) - (ql α₀ σ₀ (w2_0 + r₀) 0 +
            (ql α₀ σ₀ (a₀ + r₀) x2_1 + ql α_ex 0 T_ex x2_1) + ql α₀ σ₀ (w2_2 + r₀) x2_2) ≤
          qlD α₀ σ₀ (w2_0 + r₀) 0 * ((z + ω₂) 0 - 0) +
          g2_val * ((z + ω₂) 1 - x2_1) + g3_val * ((z + ω₂) 2 - x2_2) := by
        have hu_ge' : u₂ (y₀ 1) ≤ ql α₀ σ₀ (w2_0 + r₀) ((z + ω₂) 0) +
            (ql α₀ σ₀ (a₀ + r₀) ((z + ω₂) 1) + ql α_ex 0 T_ex ((z + ω₂) 1)) +
            ql α₀ σ₀ (w2_2 + r₀) ((z + ω₂) 2) := hu_ge
        simp only [g2_val, g3_val]
        linarith
      have hc_pos : 0 < c_sep := by unfold c_sep; norm_num
      have hmul := mul_le_mul_of_nonneg_left hconc_ineq hc_pos.le
      have hp0_ge : c_sep * qlD α₀ σ₀ (w2_0 + r₀) 0 ≤ p0 := by
        rw [qlD_of_le (by unfold w2_0 δ₀ θ₀ r₀; norm_num)]
        simp only [p0, p1, p2, hg2_eq, hg3_eq]
        unfold c_sep x2_1 x2_2 w2_0 w2_2 α_ex S_ex T_ex α₀ σ₀ a₀ r₀ δ₀ θ₀; norm_num
      have hstep : c_sep * (u₂ (y₀ 1) - (ql α₀ σ₀ (w2_0 + r₀) 0 +
            (ql α₀ σ₀ (a₀ + r₀) x2_1 + ql α_ex 0 T_ex x2_1) + ql α₀ σ₀ (w2_2 + r₀) x2_2)) ≤
          p0 * (z 0 + w2_0) + p1 * (z 1 - x2_1) + p2 * (z 2 + w2_2 - x2_2) := by
        have hz0 : (z + ω₂) 0 = z 0 + w2_0 := by simp [ω₂, mkB_0]
        have hz1 : (z + ω₂) 1 = z 1 := by simp [ω₂, mkB_1]
        have hz2 : (z + ω₂) 2 = z 2 + w2_2 := by simp [ω₂, mkB_2]
        rw [hz0, hz1, hz2] at hmul
        rw [hz0] at hx0_nn
        have h0_le : c_sep * qlD α₀ σ₀ (w2_0 + r₀) 0 * (z 0 + w2_0) ≤ p0 * (z 0 + w2_0) :=
          mul_le_mul_of_nonneg_right hp0_ge hx0_nn
        simp only [p1, p2]
        linarith
      have hfinal_num : -δ₀ <
          c_sep * (u₂ (y₀ 1) - (ql α₀ σ₀ (w2_0 + r₀) 0 +
            (ql α₀ σ₀ (a₀ + r₀) x2_1 + ql α_ex 0 T_ex x2_1) + ql α₀ σ₀ (w2_2 + r₀) x2_2)) -
          (p0 * w2_0 - p1 * x2_1 + p2 * (w2_2 - x2_2)) := by
        simp only [p0, p1, p2, hg2_eq, hg3_eq]
        unfold u₂ y₀ ql c_sep x2_1 x2_2 w2_0 w2_2 y2_1 α_ex S_ex T_ex α₀ σ₀ a₀ r₀ δ₀ θ₀
        simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, mkB_0, mkB_1, mkB_2]
        norm_num
      linarith
  -- Deduce value p v > -δ₀ for every v in the convex hull, contradicting value p ((-δ₀) • ones 3) = -δ₀
  intro hmem
  rw [convexHull_eq] at hmem
  rcases hmem with ⟨ι, s, w, pt, hw0, hw1, hpt_mem, hcomb⟩
  have hval_comb : -δ₀ < value p (s.centerMass w pt) := by
    have hcm : value p (s.centerMass w pt) = ∑ k ∈ s, w k * value p (pt k) := by
      simp only [Finset.centerMass, hw1, inv_one, one_smul, value]
      have h1 : ∀ a : Fin 3, (∑ k ∈ s, w k • pt k) a = ∑ k ∈ s, w k * pt k a := by
        intro a
        rw [bundle_sum_apply_33]
        simp [PiLp.smul_apply, smul_eq_mul]
      simp_rw [h1, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hcm]
    have hgt : ∑ k ∈ s, w k * (-δ₀) < ∑ k ∈ s, w k * value p (pt k) := by
      have hex : ∃ k ∈ s, 0 < w k := by
        by_contra hall
        push Not at hall
        have h0 : ∑ k ∈ s, w k = 0 :=
          Finset.sum_eq_zero fun k hk => le_antisymm (hall k hk) (hw0 k hk)
        linarith
      rcases hex with ⟨k₀, hk₀, hwk₀⟩
      exact Finset.sum_lt_sum
        (fun k hk => mul_le_mul_of_nonneg_left (hsep_all (pt k) (hpt_mem k hk)).le (hw0 k hk))
        ⟨k₀, hk₀, mul_lt_mul_of_pos_left (hsep_all (pt k₀) (hpt_mem k₀ hk₀)) hwk₀⟩
    rw [← Finset.sum_mul, hw1, one_mul] at hgt
    exact hgt
  rw [hcomb] at hval_comb
  have hval_lhs : value p ((-(ε₀ / (2 : ℕ))) • ones 3) = -δ₀ := by
    simp only [value, Fin.sum_univ_three, PiLp.smul_apply, smul_eq_mul, p, mkB_0, mkB_1, mkB_2]
    have h0 : (ones 3) 0 = 1 := rfl
    have h1 : (ones 3) 1 = 1 := rfl
    have h2 : (ones 3) 2 = 1 := rfl
    rw [h0, h1, h2]
    simp only [p0, ε₀]
    ring
  linarith

end Disproof33

theorem solution : ¬ (∀ {h ℓ : ℕ} (hh : 0 < h) (hℓ : 0 < ℓ) (E : Economy (Fin h) ℓ)
    (α lam r ε : ℝ) (hε : 0 < ε) (hE : StandingAssumptions E α lam r ε)
    (ηbar : ℝ) (hηbar_pos : 0 < ηbar) (hηbar_lt : ηbar < 1)
    (hnorm : ∀ x : Fin h → Bundle ℓ, IsAllocation E x → ∀ i, E.u i (x i) < 1 - ηbar)
    (y : Fin h → Bundle ℓ) (hy : IsAllocation E y) (η : ℝ) (hη_nonneg : 0 ≤ η)
    (hη_lt : η < ηbar),
    (-(ε / h)) • ones ℓ ∈ convexHull ℝ (⋃ i, tradeSet E y η i) ↔
      (-(ε / h)) • ones ℓ ∈ convexHull ℝ (⋃ i, tradeSet E y η i ∩
        Metric.closedBall 0 (Real.sqrt (2 * (lam * ℓ * (ε / h) + 1) / α)))) := by
  intro H
  have hiff := H (h := 2) (ℓ := 3) (by norm_num) (by norm_num) Disproof33.E₀
    Disproof33.α₀ Disproof33.lam₀ Disproof33.r₀ Disproof33.ε₀
    (by unfold Disproof33.ε₀ Disproof33.δ₀; norm_num) Disproof33.E₀_standing
    Disproof33.ηbar₀ (by unfold Disproof33.ηbar₀; norm_num) (by unfold Disproof33.ηbar₀; norm_num)
    Disproof33.E₀_hnorm Disproof33.y₀ Disproof33.y₀_isAllocation 0 le_rfl
    (by unfold Disproof33.ηbar₀; norm_num)
  exact Disproof33.not_mem_rhs (hiff.mp Disproof33.witness_lhs)
