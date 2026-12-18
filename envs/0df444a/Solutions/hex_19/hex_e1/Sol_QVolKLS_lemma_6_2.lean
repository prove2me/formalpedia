-- Prove2me | solution 1 for QVolKLS.lemma_6_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:25:58.517489+00:00
-- url     : https://prove2.me/submissions/d6c09775-45c9-4532-b12a-3e2ed96216e2

import Definitions.hex_77.hex_7e.Def_QVolKLS_pencil
import Definitions.hex_a0.hex_de.Def_QVolKLS_logAffineZ
import Theorems.hex_4c.hex_7b.Thm_ConvexOptimization_prekopa_leindler
import Theorems.hex_6c.hex_c6.Thm_QVolKLS_lemma_B_2

set_option autoImplicit false

open QVolKLS
open MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace LemmaSixTwo

/-! ### The cooling schedule -/

lemma ceil_sqrt_ge_one {d : ℕ} (hd : 2 ≤ d) : (1 : ℝ) ≤ (Nat.ceil (Real.sqrt d) : ℝ) := by
  have h1 : (1 : ℝ) ≤ Real.sqrt d := by
    rw [Real.one_le_sqrt]; exact_mod_cast (by omega : 1 ≤ d)
  exact h1.trans (Nat.le_ceil _)

lemma ceil_sqrt_sq_ge {d : ℕ} : (d : ℝ) ≤ (Nat.ceil (Real.sqrt d) : ℝ) ^ 2 := by
  have h1 : Real.sqrt d ≤ (Nat.ceil (Real.sqrt d) : ℝ) := Nat.le_ceil _
  have h2 : (Real.sqrt d) ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
  nlinarith [Real.sqrt_nonneg (d : ℝ)]

lemma coolingRatio_pos {d : ℕ} (hd : 2 ≤ d) : 0 < coolingRatio d := by
  unfold coolingRatio
  have hc := ceil_sqrt_ge_one hd
  rw [sub_pos, div_lt_one (by linarith)]
  linarith

lemma coolingRatio_le_one (d : ℕ) : coolingRatio d ≤ 1 := by
  unfold coolingRatio
  have : 0 ≤ 1 / (16 * (Nat.ceil (Real.sqrt d) : ℝ)) := by positivity
  linarith

lemma coolingA_pos {d : ℕ} (hd : 2 ≤ d) (i : ℕ) : 0 < coolingA d i := by
  unfold coolingA
  have := coolingRatio_pos hd
  positivity

lemma coolingA_le {d : ℕ} (hd : 2 ≤ d) (i : ℕ) : coolingA d i ≤ 4 * ((d : ℝ) + 1) := by
  unfold coolingA
  have h1 := coolingRatio_pos hd
  have h2 := coolingRatio_le_one d
  have : coolingRatio d ^ i ≤ 1 := pow_le_one₀ h1.le h2
  have h4 : (0 : ℝ) ≤ 4 * ((d : ℝ) + 1) := by positivity
  nlinarith

lemma coolingA_succ (d i : ℕ) : coolingA d (i + 1) = coolingA d i - coolingDelta d i := by
  unfold coolingDelta
  unfold coolingA coolingRatio
  rw [pow_succ]
  ring

lemma coolingDelta_eq (d i : ℕ) :
    coolingDelta d i = coolingA d i / (16 * (Nat.ceil (Real.sqrt d) : ℝ)) := rfl

lemma coolingDelta_pos {d : ℕ} (hd : 2 ≤ d) (i : ℕ) : 0 < coolingDelta d i := by
  rw [coolingDelta_eq]
  have := coolingA_pos hd i
  have hc := ceil_sqrt_ge_one hd
  positivity

lemma coolingDelta_le {d : ℕ} (hd : 2 ≤ d) (i : ℕ) : coolingDelta d i ≤ coolingA d i / 16 := by
  rw [coolingDelta_eq]
  have := coolingA_pos hd i
  have hc := ceil_sqrt_ge_one hd
  apply div_le_div_of_nonneg_left this.le (by norm_num) (by linarith)

/-- `100 D Δ² ≤ u²` at `u = a_i` and `u = a_i - Δ`. -/
lemma schedule_small {d : ℕ} (hd : 2 ≤ d) (i : ℕ) :
    100 * ((d : ℝ) + 1) * coolingDelta d i ^ 2 ≤ coolingA d i ^ 2 ∧
    100 * ((d : ℝ) + 1) * coolingDelta d i ^ 2 ≤ (coolingA d i - coolingDelta d i) ^ 2 := by
  set c : ℝ := (Nat.ceil (Real.sqrt d) : ℝ) with hc_def
  have hc1 : 1 ≤ c := ceil_sqrt_ge_one hd
  have hc2 : (d : ℝ) ≤ c ^ 2 := ceil_sqrt_sq_ge
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  set a := coolingA d i with ha_def
  have ha : 0 < a := coolingA_pos hd i
  have hΔ : coolingDelta d i = a / (16 * c) := rfl
  rw [hΔ]
  have hc0 : 0 < c := by linarith
  constructor
  · rw [div_pow, mul_pow]
    rw [show 100 * ((d : ℝ) + 1) * (a ^ 2 / (16 ^ 2 * c ^ 2)) =
        a ^ 2 * (100 * ((d : ℝ) + 1) / (256 * c ^ 2)) by field_simp; ring]
    have : 100 * ((d : ℝ) + 1) / (256 * c ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    nlinarith [sq_nonneg a]
  · have heq : a - a / (16 * c) = a * ((16 * c - 1) / (16 * c)) := by field_simp
    rw [heq, mul_pow, div_pow, div_pow, mul_pow]
    rw [show 100 * ((d : ℝ) + 1) * (a ^ 2 / (16 ^ 2 * c ^ 2)) =
        a ^ 2 * (100 * ((d : ℝ) + 1) / (256 * c ^ 2)) by field_simp; ring]
    rw [show a ^ 2 * ((16 * c - 1) ^ 2 / (16 ^ 2 * c ^ 2)) =
        a ^ 2 * ((16 * c - 1) ^ 2 / (256 * c ^ 2)) by norm_num]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg a)
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith


/-! ### Geometry of the pencil -/

variable {d : ℕ}

lemma tailE_apply (x : Euc (d + 1)) (j : Fin d) : tailE x j = x (Fin.succ j) := rfl

lemma tailE_add (x y : Euc (d + 1)) : tailE (x + y) = tailE x + tailE y := by
  ext j; simp [tailE_apply]

lemma tailE_smul (c : ℝ) (x : Euc (d + 1)) : tailE (c • x) = c • tailE x := by
  ext j; simp [tailE_apply]

lemma tailE_sub (x y : Euc (d + 1)) : tailE (x - y) = tailE x - tailE y := by
  ext j; simp [tailE_apply]

lemma continuous_tailE : Continuous (tailE : Euc (d + 1) → Euc d) := by
  unfold tailE; fun_prop

lemma norm_sq_split (x : Euc (d + 1)) : ‖x‖ ^ 2 = x 0 ^ 2 + ‖tailE x‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), Fin.sum_univ_succ]
  simp [tailE_apply, Real.norm_eq_abs, sq_abs]

lemma abs_coord_zero_le (x : Euc (d + 1)) : |x 0| ≤ ‖x‖ := by
  have h := norm_sq_split x
  rw [← pow_le_pow_iff_left₀ (abs_nonneg _) (norm_nonneg _) (by norm_num : (2:ℕ) ≠ 0), sq_abs]
  nlinarith [sq_nonneg ‖tailE x‖]

lemma norm_tailE_le (x : Euc (d + 1)) : ‖tailE x‖ ≤ ‖x‖ := by
  have h := norm_sq_split x
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num : (2:ℕ) ≠ 0)]
  nlinarith [sq_nonneg (x 0)]

lemma pencil_convex {K : Set (Euc d)} (hK : Convex ℝ K) (κ : ℝ) : Convex ℝ (pencil K κ) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx0, hx1, hx2, hx3⟩ := hx
  obtain ⟨hy0, hy1, hy2, hy3⟩ := hy
  have h0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := by simp
  have ht : tailE (a • x + b • y) = a • tailE x + b • tailE y := by
    rw [tailE_add, tailE_smul, tailE_smul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h0]; positivity
  · rw [h0]; nlinarith
  · rw [ht]; exact hK hx2 hy2 ha hb hab
  · rw [ht, h0]
    calc ‖a • tailE x + b • tailE y‖ ≤ ‖a • tailE x‖ + ‖b • tailE y‖ := norm_add_le _ _
      _ = a * ‖tailE x‖ + b * ‖tailE y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * x 0 + b * y 0 := by nlinarith

lemma pencil_isClosed {K : Set (Euc d)} (hK : IsClosed K) (κ : ℝ) : IsClosed (pencil K κ) := by
  have hc0 : Continuous fun x : Euc (d + 1) => x 0 :=
    (EuclideanSpace.proj (0 : Fin (d + 1)) : Euc (d + 1) →L[ℝ] ℝ).continuous
  have : pencil K κ = {x : Euc (d + 1) | 0 ≤ x 0} ∩ ({x | x 0 ≤ 2 * κ} ∩
      (tailE ⁻¹' K ∩ {x | ‖tailE x‖ ≤ x 0})) := by
    ext x; simp [pencil]
  rw [this]
  exact (isClosed_le continuous_const hc0).inter ((isClosed_le hc0 continuous_const).inter
    ((hK.preimage continuous_tailE).inter (isClosed_le (continuous_norm.comp continuous_tailE) hc0)))

lemma pencil_subset_ball {K : Set (Euc d)} {κ : ℝ} (hκ : 0 ≤ κ) :
    pencil K κ ⊆ Metric.closedBall 0 (3 * κ) := by
  intro x hx
  obtain ⟨hx0, hx1, _, hx3⟩ := hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have h := norm_sq_split x
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num : (2:ℕ) ≠ 0)]
  have h2 : ‖tailE x‖ ^ 2 ≤ x 0 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx3 2
  nlinarith

/-- The centre `x_c = (1/2, 0)` of a ball inside every pencil. -/
noncomputable def ctr (d : ℕ) : Euc (d + 1) := EuclideanSpace.single 0 (1 / 2 : ℝ)

lemma ctr_zero : ctr d 0 = 1 / 2 := by simp [ctr]

lemma tailE_ctr : tailE (ctr d) = 0 := by
  ext j; simp [tailE_apply, ctr]

lemma norm_ctr : ‖ctr d‖ = 1 / 2 := by
  rw [ctr, PiLp.norm_single]; norm_num

lemma half_le_kappa (hd : 1 ≤ d) {K : Set (Euc d)} {κ : ℝ} (hball : Metric.ball 0 1 ⊆ K)
    (hKκ : K ⊆ Metric.closedBall 0 κ) : 1 / 2 ≤ κ := by
  set p : Euc d := EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 / 2 : ℝ)
  have hp : ‖p‖ = 1 / 2 := by rw [PiLp.norm_single]; norm_num
  have hpK : p ∈ K := hball (by rw [Metric.mem_ball, dist_zero_right, hp]; norm_num)
  have := hKκ hpK
  rwa [Metric.mem_closedBall, dist_zero_right, hp] at this

lemma ball_subset_pencil {K : Set (Euc d)} {κ : ℝ} (hκ : 1 / 2 ≤ κ)
    (hball : Metric.ball 0 1 ⊆ K) : Metric.ball (ctr d) (1 / 8) ⊆ pencil K κ := by
  intro y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have h1 : |y 0 - 1 / 2| < 1 / 8 := by
    have := abs_coord_zero_le (y - ctr d)
    simp only [PiLp.sub_apply, ctr_zero] at this
    linarith
  have h2 : ‖tailE y‖ < 1 / 8 := by
    have := norm_tailE_le (y - ctr d)
    rw [tailE_sub, tailE_ctr, sub_zero] at this
    linarith
  rw [abs_lt] at h1
  refine ⟨by linarith, by linarith, hball ?_, by linarith⟩
  rw [Metric.mem_ball, dist_zero_right]; linarith

lemma pencil_isConvexBody (hd : 1 ≤ d) {K : Set (Euc d)} {κ : ℝ} (hK : IsConvexBody K)
    (hball : Metric.ball 0 1 ⊆ K) (hKκ : K ⊆ Metric.closedBall 0 κ) :
    IsConvexBody (pencil K κ) := by
  have hκ := half_le_kappa hd hball hKκ
  refine ⟨?_, pencil_convex hK.2.1 κ, ?_⟩
  · exact Metric.isCompact_of_isClosed_isBounded (pencil_isClosed hK.1.isClosed κ)
      (Metric.isBounded_closedBall.subset (pencil_subset_ball (by linarith)))
  · refine ⟨ctr d, ?_⟩
    rw [mem_interior]
    exact ⟨Metric.ball (ctr d) (1 / 8), ball_subset_pencil hκ hball, Metric.isOpen_ball,
      Metric.mem_ball_self (by norm_num)⟩


/-! ### Normalizing constants of the pencil laws -/

section Integrals

variable {K : Set (Euc d)} {κ : ℝ}

lemma continuous_expCoord (a : ℝ) : Continuous fun x : Euc (d + 1) => Real.exp (-a * x 0) := by
  have hc0 : Continuous fun x : Euc (d + 1) => x 0 :=
    (EuclideanSpace.proj (0 : Fin (d + 1)) : Euc (d + 1) →L[ℝ] ℝ).continuous
  exact Real.continuous_exp.comp (continuous_const.mul hc0)

lemma pencilZ_pos (hd : 1 ≤ d) (hK : IsConvexBody K) (hball : Metric.ball 0 1 ⊆ K)
    (hKκ : K ⊆ Metric.closedBall 0 κ) (a : ℝ) : 0 < pencilZ K κ a := by
  have hκ := half_le_kappa hd hball hKκ
  have hP := pencil_isConvexBody hd hK hball hKκ
  unfold pencilZ
  have hvol : volume (pencil K κ) ≠ 0 :=
    (lt_of_lt_of_le (Metric.measure_ball_pos volume (ctr d) (by norm_num : (0:ℝ) < 1 / 8))
      (measure_mono (ball_subset_pencil hκ hball))).ne'
  have : NeZero (volume.restrict (pencil K κ)) := ⟨by rwa [Ne, Measure.restrict_eq_zero]⟩
  have hint : IntegrableOn (fun x : Euc (d + 1) => Real.exp (-a * x 0)) (pencil K κ) volume :=
    (continuous_expCoord a).continuousOn.integrableOn_compact hP.1
  exact integral_exp_pos (f := fun x : Euc (d + 1) => -a * x 0) hint

lemma contRelMoment_eq (a a' : ℝ) (hZa : 0 < pencilZ K κ a) (hZa' : 0 < pencilZ K κ a') :
    contRelMoment K κ a a' = pencilZ K κ a * pencilZ K κ (2 * a' - a) / pencilZ K κ a' ^ 2 := by
  unfold contRelMoment pencilDensity
  have hpt : ∀ x : Euc (d + 1), (Real.exp (-a' * x 0) / pencilZ K κ a') ^ 2 /
      (Real.exp (-a * x 0) / pencilZ K κ a) =
      Real.exp (-(2 * a' - a) * x 0) * (pencilZ K κ a / pencilZ K κ a' ^ 2) := by
    intro x
    have hE : Real.exp (-(2 * a' - a) * x 0) * Real.exp (-a * x 0) = Real.exp (-a' * x 0) ^ 2 := by
      rw [← Real.exp_add, sq, ← Real.exp_add]; ring_nf
    have h1 := Real.exp_pos (-a * x 0)
    rw [div_pow, ← hE]
    field_simp
  simp_rw [hpt]
  rw [integral_mul_const]
  unfold pencilZ
  ring

lemma integral_smul_image {D : ℕ} {a : ℝ} (ha : 0 < a) {S : Set (Euc D)} (hS : MeasurableSet S)
    (hSa : MeasurableSet ((fun x => a • x) '' S)) (f : Euc D → ℝ) :
    ∫ y in (fun x => a • x) '' S, f y = a ^ D * ∫ x in S, f (a • x) := by
  rw [← integral_indicator hSa, ← integral_indicator hS]
  set F := ((fun x => a • x) '' S).indicator f with hF
  have h1 := Measure.integral_comp_smul (volume : Measure (Euc D)) F a
  rw [finrank_euclideanSpace_fin] at h1
  have h2 : ∀ x, F (a • x) = S.indicator (fun x => f (a • x)) x := by
    intro x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, hF, Set.indicator_of_mem (show a • x ∈ (fun x => a • x) '' S
        from ⟨x, hx, rfl⟩)]
    · rw [Set.indicator_of_notMem hx, hF, Set.indicator_of_notMem]
      rintro ⟨x', hx', hxx'⟩
      have : x' = x := smul_right_injective (Euc D) ha.ne' hxx'
      exact hx (this ▸ hx')
  simp_rw [h2] at h1
  rw [h1, smul_eq_mul, abs_inv, abs_of_pos (pow_pos ha D), ← mul_assoc,
    mul_inv_cancel₀ (pow_pos ha D).ne', one_mul]

/-- `G(a) = ∫_{a K₀} e^{-y₀} dy = a^D Z(a)`. -/
noncomputable def Gfun (K : Set (Euc d)) (κ a : ℝ) : ℝ :=
  ∫ y in (fun x => a • x) '' pencil K κ, Real.exp (-1 * y 0)

lemma Gfun_eq (hK : IsCompact (pencil K κ)) {a : ℝ} (ha : 0 < a) :
    Gfun K κ a = a ^ (d + 1) * pencilZ K κ a := by
  unfold Gfun pencilZ
  rw [integral_smul_image ha hK.isClosed.measurableSet
    (hK.image (continuous_const_smul a)).isClosed.measurableSet]
  congr 1
  refine setIntegral_congr_fun hK.isClosed.measurableSet fun x _ => ?_
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring_nf


/-- Midpoint log-concavity of `G(a) = a^D Z(a)`, from the Prékopa–Leindler inequality. -/
lemma G_midpoint (hd : 1 ≤ d) (hK : IsConvexBody K) (hball : Metric.ball 0 1 ⊆ K)
    (hKκ : K ⊆ Metric.closedBall 0 κ) {u Δ : ℝ} (hΔ : 0 < Δ) (hu : Δ < u) :
    Gfun K κ (u - Δ) * Gfun K κ (u + Δ) ≤ Gfun K κ u ^ 2 := by
  have hP := pencil_isConvexBody hd hK hball hKκ
  have hPc : IsCompact (pencil K κ) := hP.1
  have hPconv : Convex ℝ (pencil K κ) := hP.2.1
  have hu0 : 0 < u := lt_trans hΔ hu
  set S : ℝ → Set (Euc (d + 1)) := fun s => (fun x => s • x) '' pencil K κ with hS
  have hSc : ∀ s, IsCompact (S s) := fun s => hPc.image (continuous_const_smul s)
  have hSm : ∀ s, MeasurableSet (S s) := fun s => (hSc s).isClosed.measurableSet
  set w : Euc (d + 1) → ℝ := fun y => Real.exp (-1 * y 0) with hw_def
  have hw : Continuous w := continuous_expCoord 1
  set F : ℝ → Euc (d + 1) → ℝ≥0∞ := fun s y => ENNReal.ofReal ((S s).indicator w y) with hF
  have hFm : ∀ s, Measurable (F s) := fun s =>
    (hw.measurable.indicator (hSm s)).ennreal_ofReal
  have hG : ∀ s, 0 ≤ Gfun K κ s := fun s =>
    setIntegral_nonneg (hSm s) (fun y _ => (Real.exp_pos _).le)
  have hFint : ∀ s, ∫⁻ y, F s y = ENNReal.ofReal (Gfun K κ s) := by
    intro s
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · unfold Gfun; rw [integral_indicator (hSm s)]
    · exact (integrable_indicator_iff (hSm s)).2 (hw.continuousOn.integrableOn_compact (hSc s))
    · exact Filter.Eventually.of_forall fun y =>
        Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) y
  have hple : ∀ x y : Euc (d + 1), F (u - Δ) x ^ (1 - (1 / 2 : ℝ)) * F (u + Δ) y ^ (1 / 2 : ℝ) ≤
      F u ((1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y) := by
    intro x y
    by_cases hx : x ∈ S (u - Δ)
    · by_cases hy : y ∈ S (u + Δ)
      · obtain ⟨p, hp, rfl⟩ := hx
        obtain ⟨q, hq, rfl⟩ := hy
        have hmid : (1 - (1 / 2 : ℝ)) • ((u - Δ) • p) + (1 / 2 : ℝ) • ((u + Δ) • q) ∈ S u := by
          refine ⟨((u - Δ) / (2 * u)) • p + ((u + Δ) / (2 * u)) • q,
            hPconv hp hq (div_nonneg (by linarith) (by linarith))
              (div_nonneg (by linarith) (by linarith)) (by field_simp; ring), ?_⟩
          simp only [smul_add, smul_smul]
          congr 1
          · congr 1; field_simp; ring
          · congr 1; field_simp
        simp only [hF]
        rw [Set.indicator_of_mem (show (u - Δ) • p ∈ S (u - Δ) from ⟨p, hp, rfl⟩),
          Set.indicator_of_mem (show (u + Δ) • q ∈ S (u + Δ) from ⟨q, hq, rfl⟩),
          Set.indicator_of_mem hmid,
          ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num),
          ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal (le_of_eq _)
        simp only [hw_def]
        rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
        congr 1
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      · simp only [hF]
        rw [Set.indicator_of_notMem hy, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (by norm_num),
          mul_zero]
        exact bot_le
    · simp only [hF]
      rw [Set.indicator_of_notMem hx, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (by norm_num),
        zero_mul]
      exact bot_le
  have hPL := ConvexOptimization.prekopa_leindler (1 / 2) (by norm_num) (by norm_num)
    (F (u - Δ)) (F (u + Δ)) (F u) (hFm _) (hFm _) (hFm _) hple
  rw [hFint, hFint, hFint, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num,
    ENNReal.ofReal_rpow_of_nonneg (hG _) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (hG _) (by norm_num),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (hG _) _), ENNReal.ofReal_le_ofReal_iff (hG _),
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (hG _)] at hPL
  have h2 := mul_self_le_mul_self (Real.sqrt_nonneg _) hPL
  rw [Real.mul_self_sqrt (mul_nonneg (hG _) (hG _))] at h2
  nlinarith [h2]

/-- Second differences of `log Z`: `Z(u-Δ) Z(u+Δ) ≤ (100/99) Z(u)²` when `100 D Δ² ≤ u²`. -/
lemma second_diff (hd : 1 ≤ d) (hK : IsConvexBody K) (hball : Metric.ball 0 1 ⊆ K)
    (hKκ : K ⊆ Metric.closedBall 0 κ) {u Δ : ℝ} (hΔ : 0 < Δ) (hu : Δ < u)
    (hsmall : 100 * ((d : ℝ) + 1) * Δ ^ 2 ≤ u ^ 2) :
    pencilZ K κ (u - Δ) * pencilZ K κ (u + Δ) ≤ 100 / 99 * pencilZ K κ u ^ 2 := by
  have hP := pencil_isConvexBody hd hK hball hKκ
  have hu0 : 0 < u := lt_trans hΔ hu
  have hmid := G_midpoint hd hK hball hKκ hΔ hu
  rw [Gfun_eq hP.1 (by linarith), Gfun_eq hP.1 (by linarith), Gfun_eq hP.1 hu0] at hmid
  have hZ1 := pencilZ_pos hd hK hball hKκ (u - Δ)
  have hZ2 := pencilZ_pos hd hK hball hKκ (u + Δ)
  -- `(u-Δ)^D (u+Δ)^D = (u² - Δ²)^D ≥ (99/100) u^{2D}`
  set D := d + 1 with hD
  have hx : Δ ^ 2 / u ^ 2 ≤ 1 / (100 * ((d : ℝ) + 1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hbern : 1 + (D : ℝ) * (-(Δ ^ 2 / u ^ 2)) ≤ (1 + -(Δ ^ 2 / u ^ 2)) ^ D := by
    apply one_add_mul_le_pow
    have : Δ ^ 2 / u ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    linarith
  have hDx : (D : ℝ) * (Δ ^ 2 / u ^ 2) ≤ 1 / 100 := by
    have hD' : (D : ℝ) = (d : ℝ) + 1 := by rw [hD]; push_cast; ring
    rw [hD']
    calc ((d : ℝ) + 1) * (Δ ^ 2 / u ^ 2) ≤ ((d : ℝ) + 1) * (1 / (100 * ((d : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hx (by positivity)
      _ = 1 / 100 := by field_simp
  have hpow : 99 / 100 * (u ^ 2) ^ D ≤ ((u - Δ) * (u + Δ)) ^ D := by
    have h1 : (u - Δ) * (u + Δ) = u ^ 2 * (1 + -(Δ ^ 2 / u ^ 2)) := by field_simp; ring
    rw [h1, mul_pow]
    have h2 : 99 / 100 ≤ (1 + -(Δ ^ 2 / u ^ 2)) ^ D := by linarith
    nlinarith [pow_pos (pow_pos hu0 2) D]
  have hprod : ((u - Δ) * (u + Δ)) ^ D * (pencilZ K κ (u - Δ) * pencilZ K κ (u + Δ)) ≤
      (u ^ 2) ^ D * pencilZ K κ u ^ 2 := by
    have : ((u - Δ) * (u + Δ)) ^ D * (pencilZ K κ (u - Δ) * pencilZ K κ (u + Δ)) =
        (u - Δ) ^ D * pencilZ K κ (u - Δ) * ((u + Δ) ^ D * pencilZ K κ (u + Δ)) := by
      rw [mul_pow]; ring
    rw [this]
    calc (u - Δ) ^ D * pencilZ K κ (u - Δ) * ((u + Δ) ^ D * pencilZ K κ (u + Δ))
        ≤ (u ^ D * pencilZ K κ u) ^ 2 := hmid
      _ = (u ^ 2) ^ D * pencilZ K κ u ^ 2 := by rw [← pow_mul, mul_pow, ← pow_mul]; ring_nf
  have hU : 0 < (u ^ 2) ^ D := by positivity
  have hZZ : 0 < pencilZ K κ (u - Δ) * pencilZ K κ (u + Δ) := mul_pos hZ1 hZ2
  have key : 99 / 100 * (u ^ 2) ^ D * (pencilZ K κ (u - Δ) * pencilZ K κ (u + Δ)) ≤
      (u ^ 2) ^ D * pencilZ K κ u ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_right hpow hZZ.le) hprod
  have key2 : (u ^ 2) ^ D * (99 / 100 * (pencilZ K κ (u - Δ) * pencilZ K κ (u + Δ))) ≤
      (u ^ 2) ^ D * pencilZ K κ u ^ 2 := by linarith
  have key3 := le_of_mul_le_mul_left key2 hU
  linarith


/-- Part 1 of Lemma 6.2: both continuous relative second moments are at most `2`. -/
lemma part1 (hd : 2 ≤ d) (hK : IsConvexBody K) (hball : Metric.ball 0 1 ⊆ K)
    (hKκ : K ⊆ Metric.closedBall 0 κ) (i : ℕ) :
    contRelMoment K κ (coolingA d i) (coolingA d (i + 1)) ≤ 2 ∧
      contRelMoment K κ (coolingA d (i + 1)) (coolingA d i) ≤ 2 := by
  have hd1 : 1 ≤ d := by omega
  set a := coolingA d i with ha_def
  set Δ := coolingDelta d i with hΔ_def
  have ha : 0 < a := coolingA_pos hd i
  have hΔ : 0 < Δ := coolingDelta_pos hd i
  have hΔa : Δ ≤ a / 16 := coolingDelta_le hd i
  have hsucc : coolingA d (i + 1) = a - Δ := coolingA_succ d i
  obtain ⟨hs1, hs2⟩ := schedule_small hd i
  have hZ : ∀ t, 0 < pencilZ K κ t := pencilZ_pos hd1 hK hball hKκ
  rw [hsucc]
  constructor
  · rw [contRelMoment_eq _ _ (hZ _) (hZ _)]
    have key := second_diff hd1 hK hball hKκ (u := a - Δ) (Δ := Δ) hΔ (by linarith) hs2
    rw [show a - Δ - Δ = 2 * (a - Δ) - a by ring, show a - Δ + Δ = a by ring] at key
    rw [div_le_iff₀ (pow_pos (hZ _) 2)]
    nlinarith [hZ (a - Δ), hZ a, hZ (2 * (a - Δ) - a), sq_nonneg (pencilZ K κ (a - Δ))]
  · rw [contRelMoment_eq _ _ (hZ _) (hZ _)]
    have key := second_diff hd1 hK hball hKκ (u := a) (Δ := Δ) hΔ (by linarith) hs1
    rw [show a + Δ = 2 * a - (a - Δ) by ring] at key
    rw [div_le_iff₀ (pow_pos (hZ _) 2)]
    nlinarith [hZ (a - Δ), hZ a, hZ (2 * a - (a - Δ)), sq_nonneg (pencilZ K κ a)]

lemma latSum_mul_const {D : ℕ} (S : Set (Euc D)) (h : ℝ) (f : Euc D → ℝ) (c : ℝ) :
    latSum S h (fun z => f z * c) = latSum S h f * c := by
  unfold latSum
  exact tsum_mul_right

/-- The lattice relative second moment as a ratio of lattice normalizations. -/
lemma finRelMoment_eq {h : ℝ} (hh : 0 < h) (a a' : ℝ) (hZl : 0 < pencilZLat K κ h a)
    (hZl' : 0 < pencilZLat K κ h a') :
    finRelMoment K κ h a a' =
      pencilZLat K κ h a * pencilZLat K κ h (2 * a' - a) / pencilZLat K κ h a' ^ 2 := by
  unfold finRelMoment pencilLatLaw
  have hpt : ∀ z : Euc (d + 1),
      (h ^ (d + 1) * Real.exp (-a' * z 0) / pencilZLat K κ h a') ^ 2 /
        (h ^ (d + 1) * Real.exp (-a * z 0) / pencilZLat K κ h a) =
      Real.exp (-(2 * a' - a) * z 0) *
        (h ^ (d + 1) * pencilZLat K κ h a / pencilZLat K κ h a' ^ 2) := by
    intro z
    have hE : Real.exp (-(2 * a' - a) * z 0) * Real.exp (-a * z 0) =
        Real.exp (-a' * z 0) ^ 2 := by
      rw [← Real.exp_add, sq, ← Real.exp_add]; ring_nf
    have h1 := Real.exp_pos (-a * z 0)
    have h2 : 0 < h ^ (d + 1) := pow_pos hh _
    rw [div_pow, mul_pow, ← hE]
    field_simp
  simp_rw [hpt]
  rw [latSum_mul_const]
  unfold pencilZLat
  field_simp


/-- From `Z_Λ ∈ [0.99 Z, 1.01 Z]` at three points and the second-difference bound, the lattice
ratio `Z_Λ(u-Δ) Z_Λ(u+Δ)/Z_Λ(u)²` is at most `4`. -/
lemma lattice_ratio_le {Zm Z0 Zp Lm L0 Lp : ℝ} (hZm : 0 < Zm) (hZ0 : 0 < Z0) (hZp : 0 < Zp)
    (hkey : Zm * Zp ≤ 100 / 99 * Z0 ^ 2)
    (hm : 99 / 100 * Zm ≤ Lm ∧ Lm ≤ 101 / 100 * Zm) (h0 : 99 / 100 * Z0 ≤ L0 ∧ L0 ≤ 101 / 100 * Z0)
    (hp : 99 / 100 * Zp ≤ Lp ∧ Lp ≤ 101 / 100 * Zp) : Lm * Lp / L0 ^ 2 ≤ 4 := by
  have hL0 : 0 < L0 := lt_of_lt_of_le (by positivity) h0.1
  have hLm : 0 < Lm := lt_of_lt_of_le (by positivity) hm.1
  rw [div_le_iff₀ (pow_pos hL0 2)]
  have e1 : Lm * Lp ≤ (101 / 100 * Zm) * (101 / 100 * Zp) :=
    mul_le_mul hm.2 hp.2 (lt_of_lt_of_le (by positivity) hp.1).le (by positivity)
  have e2 : Z0 ≤ 100 / 99 * L0 := by linarith [h0.1]
  have e3 : Z0 ^ 2 ≤ (100 / 99 * L0) ^ 2 := pow_le_pow_left₀ hZ0.le e2 2
  have e4 : (101 / 100 * Zm) * (101 / 100 * Zp) = (101 / 100) ^ 2 * (Zm * Zp) := by ring
  calc Lm * Lp ≤ (101 / 100) ^ 2 * (Zm * Zp) := e1.trans (le_of_eq e4)
    _ ≤ (101 / 100) ^ 2 * (100 / 99 * Z0 ^ 2) := mul_le_mul_of_nonneg_left hkey (by positivity)
    _ ≤ (101 / 100) ^ 2 * (100 / 99 * (100 / 99 * L0) ^ 2) := by gcongr
    _ ≤ 4 * L0 ^ 2 := by nlinarith [sq_nonneg L0]

/-- Part 2 of Lemma 6.2: both lattice relative second moments are at most `4`. -/
lemma part2 (hd : 2 ≤ d) (hK : IsConvexBody K) (hball : Metric.ball 0 1 ⊆ K)
    (hKκ : K ⊆ Metric.closedBall 0 κ) {h : ℝ} (hh : 0 < h) (i : ℕ)
    (happrox : ∀ a ∈ ({coolingA d i - 2 * coolingDelta d i, coolingA d i - coolingDelta d i,
        coolingA d i, coolingA d i + coolingDelta d i} : Set ℝ),
      99 / 100 * pencilZ K κ a ≤ pencilZLat K κ h a ∧
        pencilZLat K κ h a ≤ 101 / 100 * pencilZ K κ a) :
    finRelMoment K κ h (coolingA d i) (coolingA d (i + 1)) ≤ 4 ∧
      finRelMoment K κ h (coolingA d (i + 1)) (coolingA d i) ≤ 4 := by
  have hd1 : 1 ≤ d := by omega
  set a := coolingA d i with ha_def
  set Δ := coolingDelta d i with hΔ_def
  have ha : 0 < a := coolingA_pos hd i
  have hΔ : 0 < Δ := coolingDelta_pos hd i
  have hΔa : Δ ≤ a / 16 := coolingDelta_le hd i
  have hsucc : coolingA d (i + 1) = a - Δ := coolingA_succ d i
  obtain ⟨hs1, hs2⟩ := schedule_small hd i
  have hZ : ∀ t, 0 < pencilZ K κ t := pencilZ_pos hd1 hK hball hKκ
  have h1 := happrox (a - 2 * Δ) (by simp)
  have h2 := happrox (a - Δ) (by simp)
  have h3 := happrox a (by simp)
  have h4 := happrox (a + Δ) (by simp)
  have hL : ∀ t, (99 / 100 * pencilZ K κ t ≤ pencilZLat K κ h t ∧
      pencilZLat K κ h t ≤ 101 / 100 * pencilZ K κ t) → 0 < pencilZLat K κ h t :=
    fun t ht => lt_of_lt_of_le (by have := hZ t; positivity) ht.1
  rw [hsucc]
  constructor
  · rw [finRelMoment_eq hh _ _ (hL _ h3) (hL _ h2), show 2 * (a - Δ) - a = a - 2 * Δ by ring]
    have key := second_diff hd1 hK hball hKκ (u := a - Δ) (Δ := Δ) hΔ (by linarith) hs2
    rw [show a - Δ - Δ = a - 2 * Δ by ring, show a - Δ + Δ = a by ring] at key
    have := lattice_ratio_le (hZ _) (hZ _) (hZ _) key h1 h2 h3
    calc pencilZLat K κ h a * pencilZLat K κ h (a - 2 * Δ) / pencilZLat K κ h (a - Δ) ^ 2
        = pencilZLat K κ h (a - 2 * Δ) * pencilZLat K κ h a / pencilZLat K κ h (a - Δ) ^ 2 := by
          ring
      _ ≤ 4 := this
  · rw [finRelMoment_eq hh _ _ (hL _ h2) (hL _ h3), show 2 * a - (a - Δ) = a + Δ by ring]
    have key := second_diff hd1 hK hball hKκ (u := a) (Δ := Δ) hΔ (by linarith) hs1
    exact lattice_ratio_le (hZ _) (hZ _) (hZ _) key h2 h3 h4


lemma latticeZ_single {h : ℝ} (a : ℝ) :
    latticeZ (pencil K κ) h (EuclideanSpace.single 0 a) = pencilZLat K κ h a := by
  unfold latticeZ pencilZLat latSum
  congr 1
  refine tsum_congr fun k => ?_
  show Real.exp (-⟪EuclideanSpace.single (0 : Fin (d + 1)) a, latticePt h k.1⟫) =
    Real.exp (-a * (latticePt h k.1) 0)
  rw [EuclideanSpace.inner_single_left]
  simp [neg_mul]

lemma logAffineZ_single (a : ℝ) :
    logAffineZ (pencil K κ) (EuclideanSpace.single 0 a) = pencilZ K κ a := by
  unfold logAffineZ pencilZ
  congr 1
  funext x
  rw [EuclideanSpace.inner_single_left]
  simp [neg_mul]

end Integrals

lemma abs_le_of_mem_four (hd : 2 ≤ d) (i : ℕ) {a : ℝ}
    (ha : a ∈ ({coolingA d i - 2 * coolingDelta d i, coolingA d i - coolingDelta d i,
        coolingA d i, coolingA d i + coolingDelta d i} : Set ℝ)) :
    |a| ≤ 16 * ((d : ℝ) + 1) := by
  have hai := coolingA_pos hd i
  have hai' := coolingA_le hd i
  have hΔ := coolingDelta_pos hd i
  have hΔ' := coolingDelta_le hd i
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rw [abs_le]
  rcases ha with h | h | h | h <;> rw [h] <;> constructor <;> linarith

/-- The lattice approximation for one body and one tilt, from Lemma B.2. -/
lemma pencil_approx (hd : 1 ≤ d) {K : Set (Euc d)} {κ : ℝ} (hK : IsConvexBody K)
    (hball : Metric.ball 0 1 ⊆ K) (hKκ : K ⊆ Metric.closedBall 0 κ) {C : ℝ}
    (hB2 : ∀ (D : ℕ), 1 ≤ D → ∀ (K : Set (Euc D)) (xc : Euc D) (r0 R0 : ℝ),
        IsConvexBody K → 0 < r0 → Metric.ball xc r0 ⊆ K → K ⊆ Metric.closedBall xc R0 →
        ∀ (k : ℕ) (bs : Fin k → Euc D) (β : ℝ), (∀ j, ‖bs j‖ ≤ β) →
        ∀ (h ϱ : ℝ), 0 < h → h * Real.sqrt D / 2 ≤ ϱ → ϱ ≤ h * Real.sqrt D → ϱ ≤ r0 / 4 →
          C * (((D : ℝ) + β * R0) * ϱ / r0 + β * ϱ) ≤ 1 →
          ∀ j,
            |latticeZ K h (bs j) - logAffineZ K (bs j)| ≤
                C * (((D : ℝ) + β * R0) * ϱ / r0 + β * ϱ) * logAffineZ K (bs j) ∧
            measTV (smoothedLatticeMeasure K h (bs j)) (logAffineMeasure K (bs j)) ≤
                C * (((D : ℝ) + β * R0) * ϱ / r0 + β * ϱ))
    {β R0 h a : ℝ} (hR0 : 3 * κ + 1 / 2 ≤ R0) (habs : |a| ≤ β) (hh : 0 < h)
    (hϱ1 : h * Real.sqrt ((d + 1 : ℕ) : ℝ) ≤ 1 / 8 / 4)
    (hCε : C * (((((d + 1 : ℕ) : ℝ)) + β * R0) * (h * Real.sqrt ((d + 1 : ℕ) : ℝ)) / (1 / 8) +
      β * (h * Real.sqrt ((d + 1 : ℕ) : ℝ))) ≤ 1 / 100) :
    99 / 100 * pencilZ K κ a ≤ pencilZLat K κ h a ∧
      pencilZLat K κ h a ≤ 101 / 100 * pencilZ K κ a := by
  have hκ := half_le_kappa hd hball hKκ
  have hP := pencil_isConvexBody hd hK hball hKκ
  have hballP : Metric.ball (ctr d) (1 / 8) ⊆ pencil K κ := ball_subset_pencil hκ hball
  have hPR : pencil K κ ⊆ Metric.closedBall (ctr d) R0 := by
    intro y hy
    have h1 := pencil_subset_ball (K := K) (by linarith : (0 : ℝ) ≤ κ) hy
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h2 := norm_sub_le y (ctr d)
    rw [norm_ctr] at h2
    linarith
  have hb : ‖(EuclideanSpace.single 0 a : Euc (d + 1))‖ ≤ β := by
    rw [PiLp.norm_single, Real.norm_eq_abs]; exact habs
  have hB := hB2 (d + 1) (by omega) (pencil K κ) (ctr d) (1 / 8) R0 hP (by norm_num) hballP hPR
    1 (fun _ => EuclideanSpace.single 0 a) β (fun _ => hb) h (h * Real.sqrt ((d + 1 : ℕ) : ℝ)) hh
    (by have := Real.sqrt_nonneg ((d + 1 : ℕ) : ℝ); nlinarith) le_rfl hϱ1 (by linarith) 0
  obtain ⟨hZ, _⟩ := hB
  rw [latticeZ_single, logAffineZ_single] at hZ
  have hZpos := pencilZ_pos hd hK hball hKκ a
  have hbound := mul_le_mul_of_nonneg_right hCε hZpos.le
  rw [abs_le] at hZ
  constructor <;> linarith [hZ.1, hZ.2]

/-- Part 3 of Lemma 6.2: one dyadic lattice works for every body, from Lemma B.2. -/
lemma part3 (hd : 2 ≤ d) (κ : ℝ) :
    ∃ h : ℝ, 0 < h ∧ IsDyadic h ∧
      ∀ K : Set (Euc d), IsConvexBody K → Metric.ball 0 1 ⊆ K → K ⊆ Metric.closedBall 0 κ →
        ∀ i < coolingLength d κ,
          ∀ a ∈ ({coolingA d i - 2 * coolingDelta d i, coolingA d i - coolingDelta d i,
              coolingA d i, coolingA d i + coolingDelta d i} : Set ℝ),
            99 / 100 * pencilZ K κ a ≤ pencilZLat K κ h a ∧
              pencilZLat K κ h a ≤ 101 / 100 * pencilZ K κ a := by
  obtain ⟨C, hC, hB2⟩ := QVolKLS.lemma_B_2
  have hd1 : 1 ≤ d := by omega
  obtain ⟨β, hβ_def⟩ : ∃ β : ℝ, β = 16 * ((d : ℝ) + 1) := ⟨_, rfl⟩
  obtain ⟨R0, hR0_def⟩ : ∃ R0 : ℝ, R0 = 3 * |κ| + 1 := ⟨_, rfl⟩
  have hβ : 0 < β := by rw [hβ_def]; positivity
  have hR0 : 0 < R0 := by rw [hR0_def]; positivity
  obtain ⟨X, hX_def⟩ : ∃ X : ℝ, X = ((((d + 1 : ℕ) : ℝ)) + β * R0) * 8 + β := ⟨_, rfl⟩
  have hX : 0 < X := by rw [hX_def]; positivity
  obtain ⟨sD, hsD_def⟩ : ∃ sD : ℝ, sD = Real.sqrt ((d + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hsD : 0 < sD := by rw [hsD_def]; exact Real.sqrt_pos.2 (by positivity)
  have hM : 0 < sD * (32 + 100 * C * X) := by positivity
  obtain ⟨p, hp⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (sD * (32 + 100 * C * X)) by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨(1 / 2 : ℝ) ^ p, by positivity, ⟨1, p, by rw [div_pow, one_pow]; push_cast; ring⟩, ?_⟩
  intro K hK hball hKκ i _ a ha
  have hh : (0 : ℝ) < (1 / 2) ^ p := by positivity
  have hhM : (1 / 2 : ℝ) ^ p * (sD * (32 + 100 * C * X)) < 1 := (lt_div_iff₀ hM).1 hp
  have hϱ0 : 0 < (1 / 2 : ℝ) ^ p * sD := by positivity
  have hϱsmall : ((1 / 2 : ℝ) ^ p * sD) * (32 + 100 * C * X) ≤ 1 := by
    have : ((1 / 2 : ℝ) ^ p * sD) * (32 + 100 * C * X) =
      (1 / 2 : ℝ) ^ p * (sD * (32 + 100 * C * X)) := by ring
    linarith
  have hCX : 0 ≤ ((1 / 2 : ℝ) ^ p * sD) * (100 * C * X) := by positivity
  refine pencil_approx hd1 hK hball hKκ hB2 (β := β) (R0 := R0)
    (by rw [hR0_def]; have := le_abs_self κ; linarith)
    (by rw [hβ_def]; exact abs_le_of_mem_four hd i ha) hh ?_ ?_
  · rw [← hsD_def]; nlinarith
  · rw [← hsD_def]
    have hε : ((((d + 1 : ℕ) : ℝ)) + β * R0) * ((1 / 2 : ℝ) ^ p * sD) / (1 / 8) +
        β * ((1 / 2 : ℝ) ^ p * sD) = ((1 / 2 : ℝ) ^ p * sD) * X := by
      rw [hX_def]; field_simp
    rw [hε]
    nlinarith

end LemmaSixTwo

theorem solution (d : ℕ) (hd : 2 ≤ d) (κ : ℝ) :
    (∀ K : Set (Euc d), IsConvexBody K → Metric.ball 0 1 ⊆ K → K ⊆ Metric.closedBall 0 κ →
      ∀ i < coolingLength d κ,
        contRelMoment K κ (coolingA d i) (coolingA d (i + 1)) ≤ 2 ∧
        contRelMoment K κ (coolingA d (i + 1)) (coolingA d i) ≤ 2) ∧
    (∀ K : Set (Euc d), IsConvexBody K → Metric.ball 0 1 ⊆ K → K ⊆ Metric.closedBall 0 κ →
      ∀ h : ℝ, 0 < h → ∀ i < coolingLength d κ,
        (∀ a ∈ ({coolingA d i - 2 * coolingDelta d i, coolingA d i - coolingDelta d i,
            coolingA d i, coolingA d i + coolingDelta d i} : Set ℝ),
          99 / 100 * pencilZ K κ a ≤ pencilZLat K κ h a ∧
            pencilZLat K κ h a ≤ 101 / 100 * pencilZ K κ a) →
        finRelMoment K κ h (coolingA d i) (coolingA d (i + 1)) ≤ 4 ∧
        finRelMoment K κ h (coolingA d (i + 1)) (coolingA d i) ≤ 4) ∧
    (∃ h : ℝ, 0 < h ∧ IsDyadic h ∧
      ∀ K : Set (Euc d), IsConvexBody K → Metric.ball 0 1 ⊆ K → K ⊆ Metric.closedBall 0 κ →
        ∀ i < coolingLength d κ,
          ∀ a ∈ ({coolingA d i - 2 * coolingDelta d i, coolingA d i - coolingDelta d i,
              coolingA d i, coolingA d i + coolingDelta d i} : Set ℝ),
            99 / 100 * pencilZ K κ a ≤ pencilZLat K κ h a ∧
              pencilZLat K κ h a ≤ 101 / 100 * pencilZ K κ a) := by
  refine ⟨fun K hK hball hKκ i _ => LemmaSixTwo.part1 hd hK hball hKκ i,
    fun K hK hball hKκ h hh i _ happrox => LemmaSixTwo.part2 hd hK hball hKκ hh i happrox,
    LemmaSixTwo.part3 hd κ⟩
