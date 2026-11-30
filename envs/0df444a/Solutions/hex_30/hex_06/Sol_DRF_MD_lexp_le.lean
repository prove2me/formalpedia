-- Prove2me | solution 1 for DRF.MD.lexp_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:59:46.563213+00:00
-- url     : https://prove2.me/submissions/6137517e-46cb-4bd0-a2d3-8dd89f3d72d5

import Mathlib
import Definitions.hex_8a.hex_aa.Def_DRF_MartingaleData

section Pack_LexpLe
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace DRF
lemma lle_exp_quad_neg {y : ℝ} (hy : y ≤ 0) : Real.exp y ≤ 1 + y + y ^ 2 / 2 := by
  let h : ℝ → ℝ := fun y => 1 + y + y ^ 2 / 2 - Real.exp y
  have hd : ∀ x, HasDerivAt h (1 + x - Real.exp x) x := by
    intro x
    have := ((((hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id' x)).add
      ((hasDerivAt_pow 2 x).div_const 2)).sub (Real.hasDerivAt_exp x))
    exact this.congr_deriv (by push_cast; ring)
  have hanti : Antitone h := by
    apply antitone_of_deriv_nonpos
    · intro x; exact (hd x).differentiableAt
    · intro x
      rw [(hd x).deriv]
      linarith [Real.add_one_le_exp x]
  have := hanti hy
  simp only [h] at this
  norm_num at this
  linarith
lemma lle_exp_quad {y b : ℝ} (hb : 0 ≤ b) (hy : y ≤ b) :
    Real.exp y ≤ 1 + y + y ^ 2 / 2 * Real.exp b := by
  rcases le_total y 0 with hy0 | hy0
  · have h1 := lle_exp_quad_neg hy0
    have h2 : 1 ≤ Real.exp b := Real.one_le_exp hb
    nlinarith [sq_nonneg y]
  · let h : ℝ → ℝ := fun y => 1 + y + y ^ 2 / 2 * Real.exp b - Real.exp y
    have hd : ∀ x, HasDerivAt h (1 + x * Real.exp b - Real.exp x) x := by
      intro x
      have := ((((hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id' x)).add
        (((hasDerivAt_pow 2 x).div_const 2).mul_const (Real.exp b))).sub (Real.hasDerivAt_exp x))
      exact this.congr_deriv (by push_cast; ring)
    have hmono : MonotoneOn h (Set.Icc 0 b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 b)
      · exact fun x _ => (hd x).continuousAt.continuousWithinAt
      · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hd x).deriv]
        have e1 : Real.exp x * (1 - x) ≤ 1 := by
          have := Real.add_one_le_exp (-x)
          have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
          nlinarith [Real.exp_pos x]
        have e2 : Real.exp x ≤ Real.exp b := Real.exp_le_exp.2 hx.2.le
        nlinarith [hx.1]
    have := hmono ⟨le_rfl, hb⟩ ⟨hy0, hy⟩ hy0
    simp only [h] at this
    norm_num at this
    linarith
lemma lle_poly {c β x α Δ S : ℝ} (hc : 0 ≤ c) (hβ : 0 ≤ β) (hα0 : 0 ≤ α) (hα : α ≤ S * Δ) :
    (1 + c * x + β * x ^ 2) * (1 - β * α + β ^ 2 * α ^ 2 / 2) ≤
      1 + c * x + β * (x ^ 2 - α) + (c * β * S * Δ + c * β ^ 2 * (S * Δ) ^ 2 / 2) * |x|
        + β ^ 2 * (S * Δ) ^ 2 / 2 + β ^ 3 * (S * Δ) ^ 2 / 2 * x ^ 2 := by
  have hSD : 0 ≤ S * Δ := hα0.trans hα
  have hxa : -(x * α) ≤ |x| * (S * Δ) := by
    have : |x * α| ≤ |x| * (S * Δ) := by
      rw [abs_mul, abs_of_nonneg hα0]; exact mul_le_mul_of_nonneg_left hα (abs_nonneg _)
    linarith [neg_abs_le (x * α)]
  have ha2 : α ^ 2 ≤ (S * Δ) ^ 2 := pow_le_pow_left₀ hα0 hα 2
  have hxa2 : x * α ^ 2 ≤ |x| * (S * Δ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right (le_abs_self x) (sq_nonneg α)
    nlinarith [abs_nonneg x]
  have t1 : 0 ≤ c * β * (|x| * (S * Δ) + x * α) := mul_nonneg (mul_nonneg hc hβ) (by linarith)
  have t2 : 0 ≤ β ^ 2 * x ^ 2 * α := by positivity
  have t3 : 0 ≤ c * β ^ 2 / 2 * (|x| * (S * Δ) ^ 2 - x * α ^ 2) :=
    mul_nonneg (by positivity) (by linarith)
  have t4 : 0 ≤ β ^ 2 / 2 * ((S * Δ) ^ 2 - α ^ 2) := mul_nonneg (by positivity) (by linarith)
  have t5 : 0 ≤ β ^ 3 * x ^ 2 / 2 * ((S * Δ) ^ 2 - α ^ 2) :=
    mul_nonneg (by positivity) (by linarith)
  nlinarith [t1, t2, t3, t4, t5]
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
namespace MD
variable {T : ℝ} {𝓕 : Filtration (Set.Icc (0 : ℝ) T) mΩ} {Q : Measure Ω}
lemma lle_S_nonneg [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) : 0 ≤ D.S := by
  obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure Q
  exact (D.a_nonneg D.t0 ω).trans (D.a_le _ _)
lemma lle_A_zero (D : MD T 𝓕 Q) (ω : Ω) : D.A 0 ω = 0 := by simp [A]
lemma lle_A_bdd [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) (v : Set.Icc (0 : ℝ) T) (ω : Ω) :
    0 ≤ D.A v ω ∧ D.A v ω ≤ D.S * T := by
  have h1 := lexp_A_mono D ω v.2.1
  have h2 := lexp_A_lip D ω v.2.1
  rw [lle_A_zero] at h1 h2
  have hS := lle_S_nonneg D
  refine ⟨h1, ?_⟩
  have : D.S * ((v : ℝ) - 0) ≤ D.S * T := mul_le_mul_of_nonneg_left (by linarith [v.2.2]) hS
  linarith
lemma lle_A_meas (D : MD T 𝓕 Q) (v : Set.Icc (0 : ℝ) T) : Measurable (D.A v) :=
  ((lexp_A_meas D v).mono (𝓕.le v)).measurable
lemma lle_M_meas (D : MD T 𝓕 Q) (v : Set.Icc (0 : ℝ) T) : Measurable (D.M v) :=
  ((lexp_M_meas D v).mono (𝓕.le v)).measurable
lemma lle_A_int [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) (v : Set.Icc (0 : ℝ) T) :
    Integrable (D.A v) Q := by
  refine Integrable.of_bound (lle_A_meas D v).aestronglyMeasurable (D.S * T) (ae_of_all _ ?_)
  intro ω
  rw [Real.norm_eq_abs, abs_of_nonneg (lle_A_bdd D v ω).1]
  exact (lle_A_bdd D v ω).2
lemma lle_N_int (D : MD T 𝓕 Q) (v : Set.Icc (0 : ℝ) T) :
    Integrable (fun ω => D.M v ω ^ 2 - D.A v ω) Q :=
  D.mart2.integrable v
lemma lle_M_sq_int [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) (v : Set.Icc (0 : ℝ) T) :
    Integrable (fun ω => D.M v ω ^ 2) Q := by
  have := (lle_N_int D v).add (lle_A_int D v)
  refine this.congr (ae_of_all _ fun ω => ?_)
  simp only [Pi.add_apply]; ring
lemma lle_M_L2 [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) (v : Set.Icc (0 : ℝ) T) :
    MemLp (D.M v) 2 Q :=
  (memLp_two_iff_integrable_sq (lle_M_meas D v).aestronglyMeasurable).2 (lle_M_sq_int D v)
lemma lle_int_W {W g : Ω → ℝ} (hWm : Measurable W) {B : ℝ} (hWB : ∀ ω, |W ω| ≤ B)
    (hg : Integrable g Q) : Integrable (fun ω => W ω * g ω) Q :=
  hg.bdd_mul hWm.aestronglyMeasurable (ae_of_all _ fun ω => by
    simpa [Real.norm_eq_abs] using hWB ω)
lemma lle_MM_int [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) (u v : Set.Icc (0 : ℝ) T) :
    Integrable (fun ω => D.M u ω * D.M v ω) Q :=
  (lle_M_L2 D u).integrable_mul (lle_M_L2 D v)
lemma lle_x_L2 [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) (u v : Set.Icc (0 : ℝ) T) :
    MemLp (fun ω => D.M v ω - D.M u ω) 2 Q := (lle_M_L2 D v).sub (lle_M_L2 D u)
noncomputable def lleβ (c η : ℝ) : ℝ := c ^ 2 * Real.exp (c * η) / 2
lemma lleβ_nonneg (c η : ℝ) : 0 ≤ lleβ c η := by unfold lleβ; positivity
noncomputable def lleErr (c η S Δ : ℝ) : ℝ :=
  (c * lleβ c η * S * Δ + c * lleβ c η ^ 2 * (S * Δ) ^ 2 / 2) * ((1 + S) * Real.sqrt Δ / 2)
    + lleβ c η ^ 2 * (S * Δ) ^ 2 / 2 + lleβ c η ^ 3 * (S * Δ) ^ 2 / 2 * (S * Δ)
lemma lle_F_le {c η x α Δ S : ℝ} (hc : 0 ≤ c) (hη : 0 < η) (hα0 : 0 ≤ α) (hα : α ≤ S * Δ) :
    Real.exp (c * min x η - lleβ c η * α) ≤
      1 + c * x + lleβ c η * (x ^ 2 - α) +
        (c * lleβ c η * S * Δ + c * lleβ c η ^ 2 * (S * Δ) ^ 2 / 2) * |x|
        + lleβ c η ^ 2 * (S * Δ) ^ 2 / 2 + lleβ c η ^ 3 * (S * Δ) ^ 2 / 2 * x ^ 2 := by
  set β := lleβ c η with hβdef
  have hβ : 0 ≤ β := lleβ_nonneg c η
  have hmin : min x η ≤ x := min_le_left _ _
  have hmin2 : (min x η) ^ 2 ≤ x ^ 2 := by
    rcases le_total x η with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h]; nlinarith
  have h1 : Real.exp (c * min x η) ≤ 1 + c * x + β * x ^ 2 := by
    have := lle_exp_quad (y := c * min x η) (b := c * η) (by positivity)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hc)
    have e1 : c * min x η ≤ c * x := mul_le_mul_of_nonneg_left hmin hc
    have e2 : (c * min x η) ^ 2 / 2 * Real.exp (c * η) ≤ β * x ^ 2 := by
      rw [hβdef, lleβ, mul_pow]
      have := mul_le_mul_of_nonneg_left hmin2 (sq_nonneg c)
      have hE := Real.exp_pos (c * η)
      nlinarith
    linarith
  have h2 : Real.exp (-(β * α)) ≤ 1 - β * α + β ^ 2 * α ^ 2 / 2 := by
    have := lle_exp_quad_neg (y := -(β * α)) (by nlinarith)
    nlinarith
  have hL : 0 ≤ 1 + c * x + β * x ^ 2 := (Real.exp_pos _).le.trans h1
  have h3 : Real.exp (c * min x η - β * α) ≤
      (1 + c * x + β * x ^ 2) * (1 - β * α + β ^ 2 * α ^ 2 / 2) := by
    rw [sub_eq_add_neg, Real.exp_add]
    exact mul_le_mul h1 h2 (Real.exp_pos _).le hL
  exact h3.trans (lle_poly hc hβ hα0 hα)
section step
variable [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) {u v : Set.Icc (0 : ℝ) T} (huv : u ≤ v)
  {W : Ω → ℝ} (hWm : StronglyMeasurable[𝓕 u] W) {B : ℝ} (hWB : ∀ ω, |W ω| ≤ B)
include huv hWm hWB
lemma lle_Wx : ∫ ω, W ω * (D.M v ω - D.M u ω) ∂Q = 0 := by
  have hWm' : Measurable W := (hWm.mono (𝓕.le u)).measurable
  have iv := lle_int_W hWm' hWB (D.mart.integrable v)
  have iu := lle_int_W hWm' hWB (D.mart.integrable u)
  have h := lexp_mart_weight D.mart huv hWm iv
  simp only [Pi.mul_apply] at h
  simp_rw [mul_sub]
  rw [integral_sub iv iu, h, sub_self]
lemma lle_Wq : ∫ ω, W ω * ((D.M v ω - D.M u ω) ^ 2 - (D.A v ω - D.A u ω)) ∂Q = 0 := by
  have hWm' : Measurable W := (hWm.mono (𝓕.le u)).measurable
  have iNv := lle_int_W hWm' hWB (lle_N_int D v)
  have iNu := lle_int_W hWm' hWB (lle_N_int D u)
  have hN := lexp_mart_weight D.mart2 huv hWm iNv
  simp only [Pi.mul_apply] at hN
  have hWMm : StronglyMeasurable[𝓕 u] (W * D.M u) := hWm.mul (lexp_M_meas D u)
  have iMv : Integrable (W * D.M u * D.M v) Q := by
    have := lle_int_W hWm' hWB (lle_MM_int D u v)
    refine this.congr (ae_of_all _ fun ω => ?_)
    simp only [Pi.mul_apply]; ring
  have iMu : Integrable (W * D.M u * D.M u) Q := by
    have := lle_int_W hWm' hWB (lle_MM_int D u u)
    refine this.congr (ae_of_all _ fun ω => ?_)
    simp only [Pi.mul_apply]; ring
  have hM := lexp_mart_weight D.mart huv hWMm iMv
  have e : (fun ω => W ω * ((D.M v ω - D.M u ω) ^ 2 - (D.A v ω - D.A u ω))) =
      fun ω => (W ω * (D.M v ω ^ 2 - D.A v ω) - W ω * (D.M u ω ^ 2 - D.A u ω)) -
        2 * ((W * D.M u * D.M v) ω - (W * D.M u * D.M u) ω) := by
    funext ω; simp only [Pi.mul_apply]; ring
  have hN' : ∫ ω, W ω * (D.M v ω ^ 2 - D.A v ω) ∂Q = ∫ ω, W ω * (D.M u ω ^ 2 - D.A u ω) ∂Q := hN
  have I1 : Integrable (fun ω => W ω * (D.M v ω ^ 2 - D.A v ω) -
      W ω * (D.M u ω ^ 2 - D.A u ω)) Q := iNv.sub iNu
  have I2 : Integrable (fun ω => 2 * ((W * D.M u * D.M v) ω - (W * D.M u * D.M u) ω)) Q :=
    (iMv.sub iMu).const_mul 2
  have I3 : Integrable (fun ω => (W * D.M u * D.M v) ω - (W * D.M u * D.M u) ω) Q := iMv.sub iMu
  rw [e, integral_sub I1 I2, integral_sub iNv iNu, integral_const_mul, integral_sub iMv iMu,
    hN', hM]; ring
lemma lle_Wx2_eq : ∫ ω, W ω * (D.M v ω - D.M u ω) ^ 2 ∂Q =
    ∫ ω, W ω * (D.A v ω - D.A u ω) ∂Q := by
  have hWm' : Measurable W := (hWm.mono (𝓕.le u)).measurable
  have i1 := lle_int_W hWm' hWB (lle_x_L2 D u v).integrable_sq
  have i2 : Integrable (fun ω => W ω * (D.A v ω - D.A u ω)) Q :=
    lle_int_W hWm' hWB ((lle_A_int D v).sub (lle_A_int D u))
  have h := lle_Wq D huv hWm hWB
  have h' : ∫ ω, (W ω * (D.M v ω - D.M u ω) ^ 2 - W ω * (D.A v ω - D.A u ω)) ∂Q = 0 := by
    refine Eq.trans ?_ h; congr 1; funext ω; ring
  rw [integral_sub i1 i2] at h'
  linarith
lemma lle_Wα_le (hW0 : ∀ ω, 0 ≤ W ω) {Δ : ℝ} (hΔ : (v : ℝ) - u = Δ) :
    ∫ ω, W ω * (D.A v ω - D.A u ω) ∂Q ≤ D.S * Δ * ∫ ω, W ω ∂Q := by
  have hWm' : Measurable W := (hWm.mono (𝓕.le u)).measurable
  have iW : Integrable W Q := by
    have := lle_int_W hWm' hWB (integrable_const (1 : ℝ) (μ := Q))
    simpa using this
  have i2 : Integrable (fun ω => W ω * (D.A v ω - D.A u ω)) Q :=
    lle_int_W hWm' hWB ((lle_A_int D v).sub (lle_A_int D u))
  rw [← integral_const_mul]
  refine integral_mono i2 (iW.const_mul _) fun ω => ?_
  have h := lexp_A_lip D ω (show (u : ℝ) ≤ v from huv)
  rw [hΔ] at h
  simp only
  nlinarith [hW0 ω]
lemma lle_Wx2_le (hW0 : ∀ ω, 0 ≤ W ω) {Δ : ℝ} (hΔ : (v : ℝ) - u = Δ) :
    ∫ ω, W ω * (D.M v ω - D.M u ω) ^ 2 ∂Q ≤ D.S * Δ * ∫ ω, W ω ∂Q := by
  rw [lle_Wx2_eq D huv hWm hWB]; exact lle_Wα_le D huv hWm hWB hW0 hΔ
lemma lle_Wabs_le (hW0 : ∀ ω, 0 ≤ W ω) {Δ : ℝ} (hΔpos : 0 < Δ) (hΔ : (v : ℝ) - u = Δ) :
    ∫ ω, W ω * |D.M v ω - D.M u ω| ∂Q ≤ (1 + D.S) * Real.sqrt Δ / 2 * ∫ ω, W ω ∂Q := by
  have hWm' : Measurable W := (hWm.mono (𝓕.le u)).measurable
  have iW : Integrable W Q := by
    have := lle_int_W hWm' hWB (integrable_const (1 : ℝ) (μ := Q))
    simpa using this
  have i1 := lle_int_W hWm' hWB (lle_x_L2 D u v).integrable_sq
  have i3 := lle_int_W hWm' hWB ((lle_x_L2 D u v).integrable one_le_two).abs
  have hs : 0 < Real.sqrt Δ := Real.sqrt_pos.2 hΔpos
  have hss : Real.sqrt Δ * Real.sqrt Δ = Δ := Real.mul_self_sqrt hΔpos.le
  have key : ∫ ω, W ω * |D.M v ω - D.M u ω| ∂Q ≤
      ∫ ω, (1 / (2 * Real.sqrt Δ)) * (Δ * W ω + W ω * (D.M v ω - D.M u ω) ^ 2) ∂Q := by
    refine integral_mono i3
      (((iW.const_mul Δ).add i1).const_mul _) fun ω => ?_
    simp only
    set x := D.M v ω - D.M u ω
    have h1 : 2 * Real.sqrt Δ * |x| ≤ Δ + x ^ 2 := by
      nlinarith [sq_nonneg (Real.sqrt Δ - |x|), sq_abs x]
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    nlinarith [hW0 ω]
  rw [integral_const_mul, integral_add (iW.const_mul Δ) i1, integral_const_mul] at key
  have h2 := lle_Wx2_le D huv hWm hWB hW0 hΔ
  have hI : 0 ≤ ∫ ω, W ω ∂Q := integral_nonneg hW0
  refine key.trans ?_
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  have hS := lle_S_nonneg D
  have : Δ * ∫ ω, W ω ∂Q + D.S * Δ * ∫ ω, W ω ∂Q = (1 + D.S) * (Real.sqrt Δ * Real.sqrt Δ) / 2 * (∫ ω, W ω ∂Q) * 2 := by
    rw [hss]; ring
  nlinarith
lemma lle_step (hW0 : ∀ ω, 0 ≤ W ω) {c η : ℝ} (hc : 0 ≤ c) (hη : 0 < η) {Δ : ℝ}
    (hΔpos : 0 < Δ) (hΔ : (v : ℝ) - u = Δ) :
    ∫ ω, W ω * Real.exp (c * min (D.M v ω - D.M u ω) η - lleβ c η * (D.A v ω - D.A u ω)) ∂Q ≤
      (1 + lleErr c η D.S Δ) * ∫ ω, W ω ∂Q := by
  have hWm' : Measurable W := (hWm.mono (𝓕.le u)).measurable
  have iW : Integrable W Q := by
    have := lle_int_W hWm' hWB (integrable_const (1 : ℝ) (μ := Q))
    simpa using this
  set β := lleβ c η with hβdef
  have hβ : 0 ≤ β := lleβ_nonneg c η
  have hS := lle_S_nonneg D
  set k1 := c * β * D.S * Δ + c * β ^ 2 * (D.S * Δ) ^ 2 / 2 with hk1
  set k2 := β ^ 2 * (D.S * Δ) ^ 2 / 2 with hk2
  set k3 := β ^ 3 * (D.S * Δ) ^ 2 / 2 with hk3
  have hk1n : 0 ≤ k1 := by positivity
  have hk3n : 0 ≤ k3 := by positivity
  have hMv := lle_M_meas D v
  have hMu := lle_M_meas D u
  have hAv := lle_A_meas D v
  have hAu := lle_A_meas D u
  have iX : Integrable (fun ω => W ω * (D.M v ω - D.M u ω)) Q :=
    lle_int_W hWm' hWB ((D.mart.integrable v).sub (D.mart.integrable u))
  have iQ : Integrable (fun ω => W ω * ((D.M v ω - D.M u ω) ^ 2 - (D.A v ω - D.A u ω))) Q :=
    lle_int_W hWm' hWB ((lle_x_L2 D u v).integrable_sq.sub
      ((lle_A_int D v).sub (lle_A_int D u)))
  have iAbs : Integrable (fun ω => W ω * |D.M v ω - D.M u ω|) Q :=
    lle_int_W hWm' hWB ((lle_x_L2 D u v).integrable one_le_two).abs
  have iX2 : Integrable (fun ω => W ω * (D.M v ω - D.M u ω) ^ 2) Q :=
    lle_int_W hWm' hWB (lle_x_L2 D u v).integrable_sq
  have hFm : Measurable (fun ω => Real.exp (c * min (D.M v ω - D.M u ω) η -
      β * (D.A v ω - D.A u ω))) := by fun_prop
  have iF : Integrable (fun ω => W ω * Real.exp (c * min (D.M v ω - D.M u ω) η -
      β * (D.A v ω - D.A u ω))) Q := by
    refine Integrable.bdd_mul (c := Real.exp (c * η)) ?_ hFm.aestronglyMeasurable
      (ae_of_all _ fun ω => ?_) |>.congr (ae_of_all _ fun ω => mul_comm _ _)
    · exact iW
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.2
      have h1 : c * min (D.M v ω - D.M u ω) η ≤ c * η :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hc
      have h2 : 0 ≤ β * (D.A v ω - D.A u ω) :=
        mul_nonneg hβ (by linarith [lexp_A_mono D ω (show (u : ℝ) ≤ v from huv)])
      linarith
  have iR : Integrable (fun ω => ((1 + k2) * W ω + c * (W ω * (D.M v ω - D.M u ω))) +
      (β * (W ω * ((D.M v ω - D.M u ω) ^ 2 - (D.A v ω - D.A u ω))) +
        (k1 * (W ω * |D.M v ω - D.M u ω|) + k3 * (W ω * (D.M v ω - D.M u ω) ^ 2)))) Q :=
    ((iW.const_mul _).add (iX.const_mul _)).add ((iQ.const_mul _).add
      ((iAbs.const_mul _).add (iX2.const_mul _)))
  have hmono := integral_mono iF iR (fun ω => by
    simp only
    have hα0 : 0 ≤ D.A v ω - D.A u ω := by
      linarith [lexp_A_mono D ω (show (u : ℝ) ≤ v from huv)]
    have hα : D.A v ω - D.A u ω ≤ D.S * Δ := by
      have := lexp_A_lip D ω (show (u : ℝ) ≤ v from huv); rw [hΔ] at this; exact this
    have := lle_F_le (x := D.M v ω - D.M u ω) hc hη hα0 hα
    have h := mul_le_mul_of_nonneg_left this (hW0 ω)
    calc W ω * Real.exp (c * min (D.M v ω - D.M u ω) η - β * (D.A v ω - D.A u ω))
        ≤ W ω * _ := h
      _ = _ := by ring)
  have A1 : Integrable (fun ω => (1 + k2) * W ω) Q := iW.const_mul _
  have A2 : Integrable (fun ω => c * (W ω * (D.M v ω - D.M u ω))) Q := iX.const_mul _
  have A3 : Integrable (fun ω =>
      β * (W ω * ((D.M v ω - D.M u ω) ^ 2 - (D.A v ω - D.A u ω)))) Q := iQ.const_mul _
  have A4 : Integrable (fun ω => k1 * (W ω * |D.M v ω - D.M u ω|)) Q := iAbs.const_mul _
  have A5 : Integrable (fun ω => k3 * (W ω * (D.M v ω - D.M u ω) ^ 2)) Q := iX2.const_mul _
  have A12 : Integrable (fun ω => (1 + k2) * W ω + c * (W ω * (D.M v ω - D.M u ω))) Q :=
    A1.add A2
  have A45 : Integrable (fun ω => k1 * (W ω * |D.M v ω - D.M u ω|) +
      k3 * (W ω * (D.M v ω - D.M u ω) ^ 2)) Q := A4.add A5
  have A345 : Integrable (fun ω =>
      β * (W ω * ((D.M v ω - D.M u ω) ^ 2 - (D.A v ω - D.A u ω))) +
      (k1 * (W ω * |D.M v ω - D.M u ω|) + k3 * (W ω * (D.M v ω - D.M u ω) ^ 2))) Q :=
    A3.add A45
  rw [integral_add A12 A345, integral_add A1 A2, integral_add A3 A45, integral_add A4 A5,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, lle_Wx D huv hWm hWB, lle_Wq D huv hWm hWB] at hmono
  have hJ := lle_Wabs_le D huv hWm hWB hW0 hΔpos hΔ
  have hK := lle_Wx2_le D huv hWm hWB hW0 hΔ
  have hJ' := mul_le_mul_of_nonneg_left hJ hk1n
  have hK' := mul_le_mul_of_nonneg_left hK hk3n
  refine hmono.trans ?_
  have : (1 + lleErr c η D.S Δ) * ∫ ω, W ω ∂Q =
      (1 + k2) * ∫ ω, W ω ∂Q + k1 * ((1 + D.S) * Real.sqrt Δ / 2 * ∫ ω, W ω ∂Q) +
        k3 * (D.S * Δ * ∫ ω, W ω ∂Q) := by
    rw [lleErr]; ring
  rw [this]
  nlinarith
end step
noncomputable def lleQ (D : MD T 𝓕 Q) (s t : ℝ) (n k : ℕ) : Set.Icc (0 : ℝ) T :=
  D.pr (s + k * (t - s) / 2 ^ n)
lemma lleQ_coe (D : MD T 𝓕 Q) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (n k : ℕ)
    (hk : k ≤ 2 ^ n) : (lleQ D s t n k : ℝ) = s + k * (t - s) / 2 ^ n := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hk' : (k : ℝ) ≤ 2 ^ n := by exact_mod_cast hk
  have h3 : (k : ℝ) * (t - s) / 2 ^ n ≤ t - s := by
    rw [div_le_iff₀ h2]; nlinarith
  have h4 : 0 ≤ (k : ℝ) * (t - s) / 2 ^ n := by
    apply div_nonneg _ h2.le; exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  unfold lleQ pr
  rw [Set.projIcc_of_mem]
  constructor <;> linarith
lemma lleQ_mono (D : MD T 𝓕 Q) {s t : ℝ} (hst : s ≤ t) (n : ℕ) : Monotone (lleQ D s t n) := by
  intro i j hij
  apply lexp_pr_mono
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have : (i : ℝ) * (t - s) / 2 ^ n ≤ j * (t - s) / 2 ^ n :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this (by linarith)) h2.le
  linarith
lemma lleQ_zero (D : MD T 𝓕 Q) (s : Set.Icc (0 : ℝ) T) (t : ℝ) (n : ℕ) :
    lleQ D s t n 0 = s := by
  simp [lleQ, lexp_pr_coe]
lemma lleQ_top (D : MD T 𝓕 Q) (s t : Set.Icc (0 : ℝ) T) (n : ℕ) :
    lleQ D s t n (2 ^ n) = t := by
  have : ((s : ℝ) + ((2 ^ n : ℕ) : ℝ) * ((t : ℝ) - s) / 2 ^ n) = t := by
    push_cast; field_simp; ring
  simp only [lleQ]
  rw [this, lexp_pr_coe]
noncomputable def lleF (D : MD T 𝓕 Q) (s t c η : ℝ) (n k : ℕ) (ω : Ω) : ℝ :=
  Real.exp (c * min (D.M (lleQ D s t n (k + 1)) ω - D.M (lleQ D s t n k) ω) η -
    lleβ c η * (D.A (lleQ D s t n (k + 1)) ω - D.A (lleQ D s t n k) ω))
lemma lleF_bd (D : MD T 𝓕 Q) {s t c η : ℝ} (hst : s ≤ t) (hc : 0 ≤ c) (n k : ℕ) (ω : Ω) :
    0 ≤ lleF D s t c η n k ω ∧ lleF D s t c η n k ω ≤ Real.exp (c * η) := by
  refine ⟨(Real.exp_pos _).le, Real.exp_le_exp.2 ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (min_le_right
    (D.M (lleQ D s t n (k + 1)) ω - D.M (lleQ D s t n k) ω) η) hc
  have h2 := lexp_A_mono D ω (show (lleQ D s t n k : ℝ) ≤ lleQ D s t n (k + 1) from
    lleQ_mono D hst n (Nat.le_succ k))
  have h3 := mul_nonneg (lleβ_nonneg c η) (sub_nonneg.2 h2)
  linarith
lemma lleF_meas (D : MD T 𝓕 Q) {s t c η : ℝ} (hst : s ≤ t) (n k m : ℕ) (hkm : k + 1 ≤ m) :
    Measurable[𝓕 (lleQ D s t n m)] (lleF D s t c η n k) := by
  have hm1 := lleQ_mono D hst n hkm
  have hm0 := lleQ_mono D hst n (show k ≤ m by omega)
  have h1 : Measurable[𝓕 (lleQ D s t n m)] (D.M (lleQ D s t n (k + 1))) :=
    ((lexp_M_meas D _).mono (𝓕.mono hm1)).measurable
  have h2 : Measurable[𝓕 (lleQ D s t n m)] (D.M (lleQ D s t n k)) :=
    ((lexp_M_meas D _).mono (𝓕.mono hm0)).measurable
  have h3 : Measurable[𝓕 (lleQ D s t n m)] (D.A (lleQ D s t n (k + 1))) :=
    ((lexp_A_meas D _).mono (𝓕.mono hm1)).measurable
  have h4 : Measurable[𝓕 (lleQ D s t n m)] (D.A (lleQ D s t n k)) :=
    ((lexp_A_meas D _).mono (𝓕.mono hm0)).measurable
  unfold lleF
  exact Real.measurable_exp.comp ((measurable_const.mul ((h1.sub h2).min measurable_const)).sub
    (measurable_const.mul (h3.sub h4)))
lemma lleErr_nonneg {c η S Δ : ℝ} (hc : 0 ≤ c) (hS : 0 ≤ S) (hΔ : 0 ≤ Δ) :
    0 ≤ lleErr c η S Δ := by
  have := lleβ_nonneg c η
  unfold lleErr; positivity
lemma lle_iter [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) (s t : Set.Icc (0 : ℝ) T)
    (hst : (s : ℝ) < t) {c η : ℝ} (hc : 0 ≤ c) (hη : 0 < η) (G : Set Ω)
    (hG : MeasurableSet[𝓕 s] G) (n : ℕ) : ∀ m, m ≤ 2 ^ n →
    ∫ ω, G.indicator (fun _ => (1 : ℝ)) ω * ∏ k ∈ Finset.range m, lleF D s t c η n k ω ∂Q ≤
      (1 + lleErr c η D.S (((t : ℝ) - s) / 2 ^ n)) ^ m * Q.real G := by
  have hG' : MeasurableSet G := 𝓕.le s G hG
  have hst' : (s : ℝ) ≤ t := hst.le
  intro m
  induction m with
  | zero =>
    intro _
    simp only [Finset.range_zero, Finset.prod_empty, mul_one, pow_zero, one_mul]
    rw [integral_indicator hG']
    simp
  | succ m ih =>
    intro hm
    have hm' : m ≤ 2 ^ n := by omega
    set W : Ω → ℝ := fun ω => G.indicator (fun _ => (1 : ℝ)) ω *
      ∏ k ∈ Finset.range m, lleF D s t c η n k ω with hWdef
    have hsQ : s ≤ lleQ D s t n m := by
      have := lleQ_mono D hst' n (Nat.zero_le m); rwa [lleQ_zero] at this
    have hWm : Measurable[𝓕 (lleQ D s t n m)] W := by
      refine (measurable_const.indicator (𝓕.mono hsQ G hG)).mul ?_
      exact Finset.measurable_prod _ fun k hk =>
        lleF_meas D hst' n k m (by simp at hk; omega)
    have hW0 : ∀ ω, 0 ≤ W ω := fun ω =>
      mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
        (Finset.prod_nonneg fun k _ => (lleF_bd (η := η) D hst' hc n k ω).1)
    have hWB : ∀ ω, |W ω| ≤ Real.exp (c * η) ^ m := by
      intro ω
      rw [abs_of_nonneg (hW0 ω)]
      have hp : ∏ k ∈ Finset.range m, lleF D s t c η n k ω ≤ Real.exp (c * η) ^ m := by
        have := Finset.prod_le_prod (s := Finset.range m)
          (fun k _ => (lleF_bd (η := η) D hst' hc n k ω).1)
          (fun k _ => (lleF_bd (η := η) D hst' hc n k ω).2)
        simpa using this
      have hi : G.indicator (fun _ => (1 : ℝ)) ω ≤ 1 :=
        Set.indicator_le_self' (fun _ _ => zero_le_one) ω
      have hp0 : 0 ≤ ∏ k ∈ Finset.range m, lleF D s t c η n k ω :=
        Finset.prod_nonneg fun k _ => (lleF_bd (η := η) D hst' hc n k ω).1
      calc W ω ≤ 1 * ∏ k ∈ Finset.range m, lleF D s t c η n k ω :=
            mul_le_mul_of_nonneg_right hi hp0
        _ ≤ _ := by rw [one_mul]; exact hp
    have hΔpos : 0 < ((t : ℝ) - s) / 2 ^ n := by
      apply div_pos (by linarith); positivity
    have hΔ : (lleQ D s t n (m + 1) : ℝ) - lleQ D s t n m = ((t : ℝ) - s) / 2 ^ n := by
      rw [lleQ_coe D s.2.1 hst' t.2.2 n _ hm, lleQ_coe D s.2.1 hst' t.2.2 n _ hm']
      push_cast; ring
    have hstep := lle_step D (lleQ_mono D hst' n (Nat.le_succ m)) hWm.stronglyMeasurable hWB hW0
      hc hη hΔpos hΔ
    have heq : (fun ω => G.indicator (fun _ => (1 : ℝ)) ω *
        ∏ k ∈ Finset.range (m + 1), lleF D s t c η n k ω) =
        fun ω => W ω * Real.exp (c * min (D.M (lleQ D s t n (m + 1)) ω -
          D.M (lleQ D s t n m) ω) η - lleβ c η * (D.A (lleQ D s t n (m + 1)) ω -
            D.A (lleQ D s t n m) ω)) := by
      funext ω; rw [Finset.prod_range_succ, hWdef]; simp only [lleF]; ring
    rw [heq]
    refine hstep.trans ?_
    have hE := lleErr_nonneg (η := η) hc (lle_S_nonneg D) hΔpos.le
    rw [pow_succ]
    have := ih hm'
    calc (1 + lleErr c η D.S (((t : ℝ) - s) / 2 ^ n)) * ∫ ω, W ω ∂Q
        ≤ (1 + lleErr c η D.S (((t : ℝ) - s) / 2 ^ n)) *
          ((1 + lleErr c η D.S (((t : ℝ) - s) / 2 ^ n)) ^ m * Q.real G) :=
          mul_le_mul_of_nonneg_left this (by linarith)
      _ = _ := by ring
lemma lle_err_tendsto {c η S L : ℝ} (hc : 0 ≤ c) (hS : 0 ≤ S) (hL : 0 < L) :
    Tendsto (fun n : ℕ => (1 + lleErr c η S (L / 2 ^ n)) ^ (2 ^ n)) atTop (𝓝 1) := by
  set β := lleβ c η
  let g : ℝ → ℝ := fun Δ => (c * β * S + c * β ^ 2 * S ^ 2 * Δ / 2) * ((1 + S) * Real.sqrt Δ / 2)
    + β ^ 2 * S ^ 2 * Δ / 2 + β ^ 3 * S ^ 3 * Δ ^ 2 / 2
  have hg : Continuous g := by fun_prop
  have hΔ : Tendsto (fun n : ℕ => L / 2 ^ n) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul L
    simp only [mul_zero] at this
    refine this.congr fun n => ?_
    rw [one_div, inv_pow]; ring
  have hg0 : g 0 = 0 := by simp [g]
  have hlin : Tendsto (fun n : ℕ => (2 : ℝ) ^ n * lleErr c η S (L / 2 ^ n)) atTop (𝓝 0) := by
    have := (hg.tendsto 0).comp hΔ
    rw [hg0] at this
    have h2 := this.const_mul L
    rw [mul_zero] at h2
    refine h2.congr fun n => ?_
    simp only [Function.comp, g, lleErr]
    field_simp
    ring
  have hup : Tendsto (fun n : ℕ => Real.exp ((2 : ℝ) ^ n * lleErr c η S (L / 2 ^ n))) atTop
      (𝓝 1) := by
    have := (Real.continuous_exp.tendsto 0).comp hlin
    rw [Real.exp_zero] at this
    exact this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun n => ?_)
    (fun n => ?_)
  · have : 0 ≤ lleErr c η S (L / 2 ^ n) := lleErr_nonneg hc hS (by positivity)
    exact one_le_pow₀ (by linarith)
  · have : 0 ≤ lleErr c η S (L / 2 ^ n) := lleErr_nonneg hc hS (by positivity)
    have h1 := Real.add_one_le_exp (lleErr c η S (L / 2 ^ n))
    calc (1 + lleErr c η S (L / 2 ^ n)) ^ (2 ^ n)
        ≤ Real.exp (lleErr c η S (L / 2 ^ n)) ^ (2 ^ n) :=
          pow_le_pow_left₀ (by linarith) (by linarith) _
      _ = _ := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
lemma lle_path (D : MD T 𝓕 Q) (s t : Set.Icc (0 : ℝ) T) (hst : (s : ℝ) < t) (c : ℝ)
    {η : ℝ} (hη : 0 < η) (ω : Ω) :
    ∀ᶠ n in atTop, ∏ k ∈ Finset.range (2 ^ n), lleF D s t c η n k ω =
      Real.exp (c * (D.M t ω - D.M s ω) - lleβ c η * (D.A t ω - D.A s ω)) := by
  have hst' : (s : ℝ) ≤ t := hst.le
  have huc := CompactSpace.uniformContinuous_of_continuous (D.cont ω)
  obtain ⟨δ, hδ, hδc⟩ := Metric.uniformContinuous_iff.1 huc η hη
  have hΔ : Tendsto (fun n : ℕ => ((t : ℝ) - s) / 2 ^ n) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul ((t : ℝ) - s)
    simp only [mul_zero] at this
    refine this.congr fun n => ?_
    rw [one_div, inv_pow]; ring
  filter_upwards [hΔ.eventually (gt_mem_nhds hδ)] with n hn
  have hmin : ∀ k ∈ Finset.range (2 ^ n), min (D.M (lleQ D s t n (k + 1)) ω -
      D.M (lleQ D s t n k) ω) η = D.M (lleQ D s t n (k + 1)) ω - D.M (lleQ D s t n k) ω := by
    intro k hk
    simp only [Finset.mem_range] at hk
    apply min_eq_left
    have hd : dist (lleQ D s t n (k + 1)) (lleQ D s t n k) < δ := by
      rw [Subtype.dist_eq, Real.dist_eq, lleQ_coe D s.2.1 hst' t.2.2 n _ (by omega),
        lleQ_coe D s.2.1 hst' t.2.2 n _ hk.le]
      have : (s : ℝ) + ((k + 1 : ℕ) : ℝ) * ((t : ℝ) - s) / 2 ^ n -
          ((s : ℝ) + (k : ℝ) * ((t : ℝ) - s) / 2 ^ n) = ((t : ℝ) - s) / 2 ^ n := by
        push_cast; ring
      rw [this, abs_of_pos (div_pos (by linarith) (by positivity))]
      exact hn
    have := hδc hd
    rw [Real.dist_eq] at this
    exact (le_abs_self _).trans this.le
  have hprod : ∏ k ∈ Finset.range (2 ^ n), lleF D s t c η n k ω =
      ∏ k ∈ Finset.range (2 ^ n), Real.exp
        ((c * D.M (lleQ D s t n (k + 1)) ω - lleβ c η * D.A (lleQ D s t n (k + 1)) ω) -
          (c * D.M (lleQ D s t n k) ω - lleβ c η * D.A (lleQ D s t n k) ω)) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    unfold lleF
    rw [hmin k hk]; congr 1; ring
  rw [hprod, ← Real.exp_sum, Finset.sum_range_sub (fun k =>
    c * D.M (lleQ D s t n k) ω - lleβ c η * D.A (lleQ D s t n k) ω), lleQ_top, lleQ_zero]
  congr 1; ring
lemma lle_eta [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) (s t : Set.Icc (0 : ℝ) T)
    (hst : (s : ℝ) < t) {c η : ℝ} (hc : 0 ≤ c) (hη : 0 < η) (G : Set Ω)
    (hG : MeasurableSet[𝓕 s] G) :
    ∫⁻ ω in G, ENNReal.ofReal (Real.exp (c * (D.M t ω - D.M s ω) -
      lleβ c η * (D.A t ω - D.A s ω))) ∂Q ≤ Q G := by
  have hG' : MeasurableSet G := 𝓕.le s G hG
  have hst' : (s : ℝ) ≤ t := hst.le
  set g : ℕ → Ω → ℝ := fun n ω => G.indicator (fun _ => (1 : ℝ)) ω *
    ∏ k ∈ Finset.range (2 ^ n), lleF D s t c η n k ω with hg
  have hgm : ∀ n, Measurable (g n) := by
    intro n
    have hsQ : s ≤ lleQ D s t n (2 ^ n) := by
      have := lleQ_mono D hst' n (Nat.zero_le (2 ^ n)); rwa [lleQ_zero] at this
    have h1 : Measurable[𝓕 (lleQ D s t n (2 ^ n))] (g n) :=
      (measurable_const.indicator (𝓕.mono hsQ G hG)).mul
        (Finset.measurable_prod _ fun k hk => lleF_meas D hst' n k _ (by simp at hk; omega))
    exact h1.mono (𝓕.le _) le_rfl
  have hg0 : ∀ n ω, 0 ≤ g n ω := fun n ω =>
    mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      (Finset.prod_nonneg fun k _ => (lleF_bd (η := η) D hst' hc n k ω).1)
  have hgB : ∀ n ω, g n ω ≤ Real.exp (c * η) ^ (2 ^ n) := by
    intro n ω
    have hp : ∏ k ∈ Finset.range (2 ^ n), lleF D s t c η n k ω ≤ Real.exp (c * η) ^ (2 ^ n) := by
      have := Finset.prod_le_prod (s := Finset.range (2 ^ n))
        (fun k _ => (lleF_bd (η := η) D hst' hc n k ω).1)
        (fun k _ => (lleF_bd (η := η) D hst' hc n k ω).2)
      simpa using this
    have hi : G.indicator (fun _ => (1 : ℝ)) ω ≤ 1 :=
      Set.indicator_le_self' (fun _ _ => zero_le_one) ω
    have hp0 : 0 ≤ ∏ k ∈ Finset.range (2 ^ n), lleF D s t c η n k ω :=
      Finset.prod_nonneg fun k _ => (lleF_bd (η := η) D hst' hc n k ω).1
    calc g n ω ≤ 1 * ∏ k ∈ Finset.range (2 ^ n), lleF D s t c η n k ω :=
          mul_le_mul_of_nonneg_right hi hp0
      _ ≤ _ := by rw [one_mul]; exact hp
  have hfm : ∀ n, Measurable (fun ω => ENNReal.ofReal (g n ω)) :=
    fun n => ENNReal.measurable_ofReal.comp (hgm n)
  have hlim : ∀ ω, Filter.liminf (fun n => ENNReal.ofReal (g n ω)) atTop =
      G.indicator (fun ω => ENNReal.ofReal (Real.exp (c * (D.M t ω - D.M s ω) -
        lleβ c η * (D.A t ω - D.A s ω)))) ω := by
    intro ω
    apply Tendsto.liminf_eq
    apply tendsto_const_nhds.congr'
    filter_upwards [lle_path D s t hst c hη ω] with n hn
    simp only [hg, hn]
    by_cases hω : ω ∈ G <;> simp [hω]
  have hbound : ∀ n, ∫⁻ ω, ENNReal.ofReal (g n ω) ∂Q ≤
      ENNReal.ofReal ((1 + lleErr c η D.S (((t : ℝ) - s) / 2 ^ n)) ^ (2 ^ n) * Q.real G) := by
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · exact ENNReal.ofReal_le_ofReal (lle_iter D s t hst hc hη G hG n (2 ^ n) le_rfl)
    · refine Integrable.of_bound (hgm n).aestronglyMeasurable (Real.exp (c * η) ^ (2 ^ n))
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hg0 n ω)]; exact hgB n ω
    · exact ae_of_all _ (hg0 n)
  have hT : Tendsto (fun n : ℕ => ENNReal.ofReal
      ((1 + lleErr c η D.S (((t : ℝ) - s) / 2 ^ n)) ^ (2 ^ n) * Q.real G)) atTop (𝓝 (Q G)) := by
    have h1 := (lle_err_tendsto (η := η) hc (lle_S_nonneg D) (sub_pos.2 hst)).mul_const (Q.real G)
    rw [one_mul] at h1
    have h2 := (ENNReal.continuous_ofReal.tendsto _).comp h1
    rwa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top Q G)] at h2
  rw [← lintegral_indicator hG']
  calc ∫⁻ ω, G.indicator (fun ω => ENNReal.ofReal (Real.exp (c * (D.M t ω - D.M s ω) -
        lleβ c η * (D.A t ω - D.A s ω)))) ω ∂Q
      = ∫⁻ ω, Filter.liminf (fun n => ENNReal.ofReal (g n ω)) atTop ∂Q := by
        congr 1; funext ω; rw [hlim]
    _ ≤ Filter.liminf (fun n => ∫⁻ ω, ENNReal.ofReal (g n ω) ∂Q) atTop := lintegral_liminf_le hfm
    _ ≤ Filter.liminf (fun n : ℕ => ENNReal.ofReal
        ((1 + lleErr c η D.S (((t : ℝ) - s) / 2 ^ n)) ^ (2 ^ n) * Q.real G)) atTop :=
        Filter.liminf_le_liminf (Eventually.of_forall hbound)
    _ = Q G := hT.liminf_eq
lemma lle_core [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) (s t : Set.Icc (0 : ℝ) T)
    (hst : s ≤ t) {c : ℝ} (hc : 0 ≤ c) (G : Set Ω) (hG : MeasurableSet[𝓕 s] G) :
    ∫⁻ ω in G, ENNReal.ofReal (Real.exp (c * (D.M t ω - D.M s ω) -
      c ^ 2 / 2 * (D.A t ω - D.A s ω))) ∂Q ≤ Q G := by
  have hst' : (s : ℝ) ≤ t := hst
  rcases eq_or_lt_of_le hst' with heq | hlt
  · have : s = t := Subtype.ext heq
    subst this
    simp
  · have key : ∀ η > 0, ∫⁻ ω in G, ENNReal.ofReal (Real.exp (c * (D.M t ω - D.M s ω) -
        c ^ 2 / 2 * (D.A t ω - D.A s ω))) ∂Q ≤
        ENNReal.ofReal (Real.exp ((lleβ c η - c ^ 2 / 2) * (D.S * ((t : ℝ) - s)))) * Q G := by
      intro η hη
      have hβ : c ^ 2 / 2 ≤ lleβ c η := by
        unfold lleβ
        have := Real.one_le_exp (show 0 ≤ c * η by positivity)
        nlinarith [sq_nonneg c]
      calc ∫⁻ ω in G, ENNReal.ofReal (Real.exp (c * (D.M t ω - D.M s ω) -
            c ^ 2 / 2 * (D.A t ω - D.A s ω))) ∂Q
          ≤ ∫⁻ ω in G, ENNReal.ofReal (Real.exp (c * (D.M t ω - D.M s ω) -
            lleβ c η * (D.A t ω - D.A s ω))) *
              ENNReal.ofReal (Real.exp ((lleβ c η - c ^ 2 / 2) * (D.S * ((t : ℝ) - s)))) ∂Q := by
            apply lintegral_mono; intro ω
            dsimp only
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            apply ENNReal.ofReal_le_ofReal; apply Real.exp_le_exp.2
            have hα := lexp_A_lip D ω hst'
            have hα0 := lexp_A_mono D ω hst'
            have : (lleβ c η - c ^ 2 / 2) * (D.A t ω - D.A s ω) ≤
                (lleβ c η - c ^ 2 / 2) * (D.S * ((t : ℝ) - s)) :=
              mul_le_mul_of_nonneg_left hα (by linarith)
            linarith
        _ = (∫⁻ ω in G, ENNReal.ofReal (Real.exp (c * (D.M t ω - D.M s ω) -
            lleβ c η * (D.A t ω - D.A s ω))) ∂Q) *
              ENNReal.ofReal (Real.exp ((lleβ c η - c ^ 2 / 2) * (D.S * ((t : ℝ) - s)))) :=
            lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
        _ ≤ Q G * ENNReal.ofReal (Real.exp ((lleβ c η - c ^ 2 / 2) * (D.S * ((t : ℝ) - s)))) :=
            mul_le_mul_left (lle_eta D s t hlt hc hη G hG) _
        _ = _ := mul_comm _ _
    have hT : Tendsto (fun m : ℕ => ENNReal.ofReal (Real.exp ((lleβ c (1 / ((m : ℝ) + 1)) -
        c ^ 2 / 2) * (D.S * ((t : ℝ) - s)))) * Q G) atTop (𝓝 (Q G)) := by
      have hcont : Continuous (fun η => lleβ c η) := by unfold lleβ; fun_prop
      have h1 := (hcont.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      have hb0 : lleβ c 0 = c ^ 2 / 2 := by simp [lleβ]
      rw [hb0] at h1
      have h2 := (h1.sub_const (c ^ 2 / 2)).mul_const (D.S * ((t : ℝ) - s))
      rw [sub_self, zero_mul] at h2
      have h3 := (ENNReal.continuous_ofReal.tendsto _).comp
        ((Real.continuous_exp.tendsto _).comp h2)
      rw [Real.exp_zero, ENNReal.ofReal_one] at h3
      have h4 := ENNReal.Tendsto.mul_const h3 (Or.inr (measure_ne_top Q G))
      rw [one_mul] at h4
      exact h4
    exact ge_of_tendsto' hT (fun m => key _ (by positivity))
noncomputable def lleNeg (D : MD T 𝓕 Q) : MD T 𝓕 Q where
  hT := D.hT
  M := fun t ω => -D.M t ω
  a := D.a
  S := D.S
  cont := fun ω => (D.cont ω).neg
  a_nonneg := D.a_nonneg
  a_le := D.a_le
  a_prog := D.a_prog
  mart := D.mart.neg
  mart2 := by
    have e : (fun (t : Set.Icc (0 : ℝ) T) ω => (-D.M t ω) ^ 2 -
        ∫ s in (0 : ℝ)..(t : ℝ), D.a (Set.projIcc 0 T D.hT.le s) ω) =
        fun t ω => D.M t ω ^ 2 - ∫ s in (0 : ℝ)..(t : ℝ), D.a (Set.projIcc 0 T D.hT.le s) ω := by
      funext t ω; ring
    rw [e]; exact D.mart2
lemma lleNeg_M (D : MD T 𝓕 Q) (t : Set.Icc (0 : ℝ) T) (ω : Ω) :
    (lleNeg D).M t ω = -D.M t ω := rfl
lemma lleNeg_A (D : MD T 𝓕 Q) : (lleNeg D).A = D.A := rfl
theorem lexp_le [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) (s t : Set.Icc (0 : ℝ) T) (hst : s ≤ t)
    (c : ℝ) (G : Set Ω) (hG : MeasurableSet[𝓕 s] G) :
    ∫⁻ ω in G, ENNReal.ofReal (Real.exp (c * (D.M t ω - D.M s ω) -
      c ^ 2 / 2 * (D.A t ω - D.A s ω))) ∂Q ≤ Q G := by
  rcases le_total 0 c with hc | hc
  · exact lle_core D s t hst hc G hG
  · have h := lle_core (lleNeg D) s t hst (c := -c) (by linarith) G hG
    refine le_trans (le_of_eq ?_) h
    refine lintegral_congr fun ω => ?_
    rw [lleNeg_M, lleNeg_M, lleNeg_A]
    congr 2; ring
end MD
end DRF
end Pack_LexpLe

open MeasureTheory in
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {T : ℝ}
    {𝓕 : Filtration (Set.Icc (0 : ℝ) T) mΩ} {Q : Measure Ω} [IsProbabilityMeasure Q]
    (D : DRF.MD T 𝓕 Q) (s t : Set.Icc (0 : ℝ) T) (hst : s ≤ t)
    (c : ℝ) (G : Set Ω) (hG : MeasurableSet[𝓕 s] G) :
    ∫⁻ ω in G, ENNReal.ofReal (Real.exp (c * (D.M t ω - D.M s ω) -
      c ^ 2 / 2 * (D.A t ω - D.A s ω))) ∂Q ≤ Q G :=
  DRF.MD.lexp_le D s t hst c G hG
