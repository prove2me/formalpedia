-- Prove2me | solution 1 for StochLinOpt.ConfBall2.theorem_5_confidence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:39:11.146046+00:00
-- url     : https://prove2.me/submissions/e02e6d10-399d-4460-84f1-6db0d92182eb

import Mathlib
import Definitions.hex_61.hex_e4.Def_StochLinOpt_ConfBall2_IsBarycentricSpanner
import Definitions.hex_6e.hex_57.Def_StochLinOpt_ConfBall2_gram
import Definitions.hex_c5.hex_9c.Def_StochLinOpt_ConfBall2_width
import Definitions.hex_62.hex_39.Def_StochLinOpt_ConfBall2_beta
import Theorems.hex_bd.hex_58.Thm_StochLinOpt_ConfBall2_lemma_12_Z_growth
import Theorems.hex_8d.hex_95.Thm_StochLinOpt_ConfBall2_lemma_11_det_le_pow
import Theorems.hex_54.hex_17.Thm_StochLinOpt_ConfBall2_predictable_hoeffding_tail
import Definitions.hex_dd.hex_8f.Def_StochLinOpt_ConfBall2_IsStochLinEnv
import Definitions.hex_a6.hex_72.Def_StochLinOpt_ConfBall2_IsConfBall2Run
open Matrix

namespace StochLinOpt.ConfBall2.Cmn

lemma span_range_b_top {n : ℕ} {D : Set (Fin n → ℝ)} (hfull : Submodule.span ℝ D = ⊤)
    {b : Fin n → Fin n → ℝ} (hb : IsBarycentricSpanner D b) :
    Submodule.span ℝ (Set.range b) = ⊤ := by
  rw [eq_top_iff, ← hfull]
  refine Submodule.span_le.mpr (fun y hy => ?_)
  obtain ⟨c, -, rfl⟩ := hb.2 y hy
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

lemma quad_vecMulVec {n : ℕ} (u v : Fin n → ℝ) : v ⬝ᵥ (vecMulVec u u *ᵥ v) = (u ⬝ᵥ v) ^ 2 := by
  simp [mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, sq, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

lemma posSemidef_vecMulVec {n : ℕ} (u : Fin n → ℝ) : (vecMulVec u u).PosSemidef := by
  simpa using Matrix.posSemidef_vecMulVec_self_star u

lemma gram1_posDef {n : ℕ} {D : Set (Fin n → ℝ)} (hfull : Submodule.span ℝ D = ⊤)
    {b : Fin n → Fin n → ℝ} (hb : IsBarycentricSpanner D b) :
    (∑ i, vecMulVec (b i) (b i)).PosDef := by
  have hpsd : (∑ i, vecMulVec (b i) (b i)).PosSemidef :=
    Matrix.posSemidef_sum _ (fun i _ => posSemidef_vecMulVec (b i))
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian (fun v hv => ?_)
  simp only [star_trivial]
  rw [Matrix.sum_mulVec, dotProduct_sum]
  simp only [quad_vecMulVec]
  by_contra hle
  push Not at hle
  have h0 : ∀ i, b i ⬝ᵥ v = 0 := by
    intro i
    have hs : ∑ j, (b j ⬝ᵥ v) ^ 2 = 0 :=
      le_antisymm hle (Finset.sum_nonneg (fun j _ => sq_nonneg _))
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (b j ⬝ᵥ v))).mp hs i
      (Finset.mem_univ _)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  have hall : ∀ y ∈ Submodule.span ℝ (Set.range b), y ⬝ᵥ v = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz => obtain ⟨i, rfl⟩ := hz; exact h0 i
    | zero => simp
    | add y z _ _ hy hz => rw [add_dotProduct, hy, hz, add_zero]
    | smul c y _ hy => rw [smul_dotProduct, hy, smul_zero]
  rw [span_range_b_top hfull hb] at hall
  apply hv
  have := hall v Submodule.mem_top
  exact dotProduct_self_eq_zero.mp this

lemma gram_posDef {n : ℕ} {D : Set (Fin n → ℝ)} (hfull : Submodule.span ℝ D = ⊤)
    {b : Fin n → Fin n → ℝ} (hb : IsBarycentricSpanner D b) (x : ℕ → Fin n → ℝ) (t : ℕ) :
    (gram b x t).PosDef := by
  unfold gram
  exact (gram1_posDef hfull hb).add_posSemidef
    (Matrix.posSemidef_sum _ (fun τ _ => posSemidef_vecMulVec (x τ)))

lemma gram_succ {n : ℕ} (b : Fin n → Fin n → ℝ) (x : ℕ → Fin n → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    gram b x (t+1) = gram b x t + vecMulVec (x t) (x t) := by
  unfold gram
  rw [Finset.sum_Ico_succ_top ht, add_assoc]

lemma gram_one {n : ℕ} (b : Fin n → Fin n → ℝ) (x : ℕ → Fin n → ℝ) :
    gram b x 1 = ∑ i, vecMulVec (b i) (b i) := by
  simp [gram]

lemma quad_inv_nonneg {n : ℕ} {D : Set (Fin n → ℝ)} (hfull : Submodule.span ℝ D = ⊤)
    {b : Fin n → Fin n → ℝ} (hb : IsBarycentricSpanner D b) (x : ℕ → Fin n → ℝ) (t : ℕ)
    (y : Fin n → ℝ) : 0 ≤ y ⬝ᵥ ((gram b x t)⁻¹ *ᵥ y) := by
  simpa using (gram_posDef hfull hb x t).inv.posSemidef.dotProduct_mulVec_nonneg y

lemma width_sq {n : ℕ} {D : Set (Fin n → ℝ)} (hfull : Submodule.span ℝ D = ⊤)
    {b : Fin n → Fin n → ℝ} (hb : IsBarycentricSpanner D b) (x : ℕ → Fin n → ℝ) (t : ℕ) :
    width b x t ^ 2 = x t ⬝ᵥ ((gram b x t)⁻¹ *ᵥ x t) := by
  unfold width
  exact Real.sq_sqrt (quad_inv_nonneg hfull hb x t (x t))

lemma det_succ {n : ℕ} {D : Set (Fin n → ℝ)} (hfull : Submodule.span ℝ D = ⊤)
    {b : Fin n → Fin n → ℝ} (hb : IsBarycentricSpanner D b) (x : ℕ → Fin n → ℝ) {t : ℕ}
    (ht : 1 ≤ t) :
    (gram b x (t+1)).det = (gram b x t).det * (1 + width b x t ^ 2) := by
  rw [width_sq hfull hb, gram_succ b x ht, vecMulVec_eq Unit, det_add_replicateCol_mul_replicateRow]
  · congr 1
    rw [det_unique]
    simp [Matrix.mul_apply, replicateRow, replicateCol, mulVec, dotProduct, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    ring
  · exact (gram_posDef hfull hb x t).det_pos.ne'.isUnit

lemma sum_log_width {n : ℕ} {D : Set (Fin n → ℝ)} (hfull : Submodule.span ℝ D = ⊤)
    {b : Fin n → Fin n → ℝ} (hb : IsBarycentricSpanner D b) (x : ℕ → Fin n → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, Real.log (1 + width b x t ^ 2) =
      Real.log (gram b x (T+1)).det - Real.log (gram b x 1).det := by
  induction T with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, det_succ hfull hb x (by omega : 1 ≤ k+1),
      Real.log_mul (gram_posDef hfull hb x _).det_pos.ne' (by positivity)]
    ring

lemma cs {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (v y : Fin n → ℝ) :
    (v ⬝ᵥ y) ^ 2 ≤ (v ⬝ᵥ (A *ᵥ v)) * (y ⬝ᵥ (A⁻¹ *ᵥ y)) := by
  have hT : Aᵀ = A := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact hA.isHermitian.eq
  have hsym : ∀ a b : Fin n → ℝ, a ⬝ᵥ (A *ᵥ b) = b ⬝ᵥ (A *ᵥ a) := by
    intro a b
    rw [dotProduct_mulVec, ← mulVec_transpose, hT, dotProduct_comm]
  have hpsd : ∀ w, 0 ≤ w ⬝ᵥ (A *ᵥ w) := fun w => by
    simpa using hA.posSemidef.dotProduct_mulVec_nonneg w
  set u := A⁻¹ *ᵥ y with hu
  have hyu : y = A *ᵥ u := by
    rw [hu, mulVec_mulVec, mul_nonsing_inv _ hA.det_pos.ne'.isUnit, one_mulVec]
  have e1 : v ⬝ᵥ y = v ⬝ᵥ (A *ᵥ u) := by rw [← hyu]
  have e2 : y ⬝ᵥ u = u ⬝ᵥ (A *ᵥ u) := by
    rw [dotProduct_comm]; exact congrArg (fun z => u ⬝ᵥ z) hyu
  rw [e1, e2]
  have hq : ∀ s : ℝ, 0 ≤ (u ⬝ᵥ (A *ᵥ u)) * (s * s) + (-2 * (v ⬝ᵥ (A *ᵥ u))) * s +
      v ⬝ᵥ (A *ᵥ v) := by
    intro s
    have h := hpsd (v - s • u)
    simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul] at h
    rw [hsym u v] at h
    nlinarith
  have hd := discrim_le_zero hq
  unfold discrim at hd
  nlinarith

lemma beta_nonneg (n : ℕ) (δ : ℝ) (t : ℕ) : 0 ≤ beta n δ t :=
  le_trans (sq_nonneg _) (le_max_right _ _)

lemma beta_mono {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {s t : ℕ} (hs : 1 ≤ s)
    (hst : s ≤ t) : beta n δ s ≤ beta n δ t := by
  unfold beta
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hst' : (s:ℝ) ≤ t := by exact_mod_cast hst
  have h1 : 0 ≤ Real.log s := Real.log_nonneg hs'
  have h2 : Real.log s ≤ Real.log t := Real.log_le_log (by linarith) hst'
  have h1' : 0 ≤ Real.log t := le_trans h1 h2
  have h3 : 0 < Real.log ((s:ℝ)^2/δ) := by
    apply Real.log_pos
    rw [lt_div_iff₀ hδ]; nlinarith
  have h4 : Real.log ((s:ℝ)^2/δ) ≤ Real.log ((t:ℝ)^2/δ) :=
    Real.log_le_log (by positivity) (by gcongr)
  have hn : (0:ℝ) ≤ 128 * (n:ℝ) := by positivity
  apply max_le_max
  · exact mul_le_mul (mul_le_mul_of_nonneg_left h2 hn) h4 h3.le (mul_nonneg hn h1')
  · have : 0 ≤ 8 / 3 * Real.log ((s:ℝ)^2/δ) := by positivity
    exact pow_le_pow_left₀ this (by linarith) 2

/-- `min u 1 ≤ log(1+u)/log 2` (concavity of `log`). -/
lemma min_le_log_div {u : ℝ} (hu : 0 ≤ u) : min u 1 * Real.log 2 ≤ Real.log (1 + u) := by
  rcases le_or_gt u 1 with h | h
  · rw [min_eq_left h]
    have hc := (strictConcaveOn_log_Ioi).concaveOn
    have := hc.2 (show (1:ℝ) ∈ Set.Ioi 0 by norm_num) (show (2:ℝ) ∈ Set.Ioi 0 by norm_num)
      (show (0:ℝ) ≤ 1 - u by linarith) hu (by ring)
    simp only [Real.log_one, smul_eq_mul, mul_zero, zero_add] at this
    have e : (1 - u) * 1 + u * 2 = 1 + u := by ring
    rw [e] at this
    linarith
  · rw [min_eq_right h.le, one_mul]
    exact Real.log_le_log (by norm_num) (by linarith)

end StochLinOpt.ConfBall2.Cmn

open MeasureTheory Matrix

namespace StochLinOpt.ConfBall2.T5
open StochLinOpt.ConfBall2 StochLinOpt.ConfBall2.Cmn

/-! ### Measurability helpers -/

lemma meas_det {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Ω → Matrix ι ι ℝ} (hM : ∀ i j, Measurable fun ω => M ω i j) :
    Measurable fun ω => (M ω).det := by
  simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact Finset.measurable_sum _ fun σ _ =>
    measurable_const.mul (Finset.measurable_prod _ fun i _ => hM _ _)

lemma meas_inv {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Ω → Matrix ι ι ℝ} (hM : ∀ i j, Measurable fun ω => M ω i j) (i j : ι) :
    Measurable fun ω => (M ω)⁻¹ i j := by
  simp_rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    Matrix.adjugate_apply]
  refine (meas_det hM).inv.mul (meas_det fun k l => ?_)
  simp only [updateRow_apply]
  by_cases h : k = j
  · simp only [h, if_true]; exact measurable_const
  · simp only [h, if_false]; exact hM k l

lemma meas_quad {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {M : Ω → Matrix (Fin d) (Fin d) ℝ} (hM : ∀ i j, Measurable fun ω => M ω i j)
    {v w : Ω → Fin d → ℝ} (hv : Measurable v) (hw : Measurable w) :
    Measurable fun ω => v ω ⬝ᵥ M ω *ᵥ w ω := by
  simp only [dotProduct, mulVec]
  refine Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp hv).mul ?_
  exact Finset.measurable_sum _ fun j _ => (hM i j).mul ((measurable_pi_apply j).comp hw)

lemma meas_gram {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (b : Fin n → Fin n → ℝ)
    (x : ℕ → Ω → Fin n → ℝ) (t : ℕ)
    (hx : ∀ s ∈ Finset.Ico 1 t, Measurable (x s)) (i j : Fin n) :
    Measurable (fun ω => gram b (fun s => x s ω) t i j) := by
  simp only [gram, Matrix.add_apply, Matrix.sum_apply, vecMulVec_apply]
  exact measurable_const.add (Finset.measurable_sum _ fun s hs =>
    ((measurable_pi_apply i).comp (hx s hs)).mul ((measurable_pi_apply j).comp (hx s hs)))

lemma meas_lsEst {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (b : Fin n → Fin n → ℝ)
    (x : ℕ → Ω → Fin n → ℝ) (ℓ : ℕ → Ω → ℝ) (t : ℕ)
    (hx : ∀ s ∈ Finset.Ico 1 t, Measurable (x s))
    (hℓ : ∀ s ∈ Finset.Ico 1 t, Measurable (ℓ s)) :
    Measurable (fun ω => lsEst b (fun s => x s ω) (fun s => ℓ s ω) t) := by
  refine measurable_pi_iff.mpr fun i => ?_
  simp only [lsEst, mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.measurable_sum _ fun j _ =>
    (meas_inv (meas_gram b x t hx) i j).mul (Finset.measurable_sum _ fun s hs =>
      (hℓ s hs).mul ((measurable_pi_apply j).comp (hx s hs)))

lemma meas_width {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (b : Fin n → Fin n → ℝ)
    (x : ℕ → Ω → Fin n → ℝ) (t : ℕ)
    (hx : ∀ s ∈ Finset.Ico 1 t, Measurable (x s)) (hxt : Measurable (x t)) :
    Measurable (fun ω => width b (fun s => x s ω) t) := by
  unfold width
  exact (meas_quad (fun i j => meas_inv (meas_gram b x t hx) i j) hxt hxt).sqrt

lemma meas_errZ {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (b : Fin n → Fin n → ℝ)
    (μ : Fin n → ℝ) (x : ℕ → Ω → Fin n → ℝ) (ℓ : ℕ → Ω → ℝ) (t : ℕ)
    (hx : ∀ s ∈ Finset.Ico 1 t, Measurable (x s))
    (hℓ : ∀ s ∈ Finset.Ico 1 t, Measurable (ℓ s)) :
    Measurable (fun ω => errZ b (fun s => x s ω) (fun s => ℓ s ω) μ t) := by
  unfold errZ
  have hh : Measurable (fun ω => lsEst b (fun s => x s ω) (fun s => ℓ s ω) t - μ) :=
    (meas_lsEst b x ℓ t hx hℓ).sub measurable_const
  exact meas_quad (meas_gram b x t hx) hh hh

/-! ### The modified escape indicator and the predictable coefficients -/

/-- `E'_t = 1{Z_τ ≤ β_τ for all 2 ≤ τ ≤ t}` (the paper's escape indicator, started at round 2). -/
noncomputable def esc2 {n : ℕ} (b : Fin n → Fin n → ℝ) (x : ℕ → Fin n → ℝ) (ℓ : ℕ → ℝ)
    (μ : Fin n → ℝ) (δ : ℝ) (t : ℕ) : ℝ := by
  classical
  exact if ∀ τ ∈ Finset.Icc 2 t, errZ b x ℓ μ τ ≤ beta n δ τ then 1 else 0

/-- `s_t = 2 E'_t x_tᵀ(µ̂_t − µ)/(1 + w_t²)` for `t ≥ 2`, and `0` for `t ≤ 1`. -/
noncomputable def coef {n : ℕ} (b : Fin n → Fin n → ℝ) (x : ℕ → Fin n → ℝ) (ℓ : ℕ → ℝ)
    (μ : Fin n → ℝ) (δ : ℝ) (t : ℕ) : ℝ :=
  if 2 ≤ t then 2 * esc2 b x ℓ μ δ t * (x t ⬝ᵥ (lsEst b x ℓ t - μ)) / (1 + width b x t ^ 2)
  else 0

lemma esc2_eq_one {n : ℕ} {b : Fin n → Fin n → ℝ} {x : ℕ → Fin n → ℝ} {ℓ : ℕ → ℝ}
    {μ : Fin n → ℝ} {δ : ℝ} {t : ℕ}
    (h : ∀ τ ∈ Finset.Icc 2 t, errZ b x ℓ μ τ ≤ beta n δ τ) : esc2 b x ℓ μ δ t = 1 := by
  unfold esc2; exact if_pos h

lemma esc2_cases {n : ℕ} (b : Fin n → Fin n → ℝ) (x : ℕ → Fin n → ℝ) (ℓ : ℕ → ℝ)
    (μ : Fin n → ℝ) (δ : ℝ) (t : ℕ) :
    esc2 b x ℓ μ δ t = 0 ∨
      (esc2 b x ℓ μ δ t = 1 ∧ ∀ τ ∈ Finset.Icc 2 t, errZ b x ℓ μ τ ≤ beta n δ τ) := by
  unfold esc2
  by_cases h : ∀ τ ∈ Finset.Icc 2 t, errZ b x ℓ μ τ ≤ beta n δ τ
  · right; exact ⟨if_pos h, h⟩
  · left; exact if_neg h

lemma meas_coef {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ} (F : Filtration ℕ mΩ)
    (b : Fin n → Fin n → ℝ) (δ : ℝ) (μ : Fin n → ℝ)
    (x : ℕ → Ω → Fin n → ℝ) (ℓ : ℕ → Ω → ℝ)
    (hx : ∀ t, 1 ≤ t → Measurable[F t] (x t))
    (hℓ : ∀ t, 1 ≤ t → Measurable[F (t+1)] (ℓ t)) (t : ℕ) (ht : 1 ≤ t) :
    Measurable[F t] (fun ω => coef b (fun s => x s ω) (fun s => ℓ s ω) μ δ t) := by
  classical
  have hxp : ∀ s ∈ Finset.Ico 1 t, Measurable[F t] (x s) := by
    intro s hs
    obtain ⟨hs1, hst⟩ := Finset.mem_Ico.mp hs
    exact (hx s hs1).mono (F.mono (by omega)) le_rfl
  have hℓp : ∀ s ∈ Finset.Ico 1 t, Measurable[F t] (ℓ s) := by
    intro s hs
    obtain ⟨hs1, hst⟩ := Finset.mem_Ico.mp hs
    exact (hℓ s hs1).mono (F.mono (by omega)) le_rfl
  have hh := @meas_lsEst Ω (F t) n b x ℓ t hxp hℓp
  have hw := @meas_width Ω (F t) n b x t hxp (hx t ht)
  have hz : ∀ τ ∈ Finset.Icc 2 t, Measurable[F t]
      (fun ω => errZ b (fun s => x s ω) (fun s => ℓ s ω) μ τ) := by
    intro τ hτ
    exact @meas_errZ Ω (F t) n b μ x ℓ τ
      (fun s hs => hxp s (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hs).1,
        lt_of_lt_of_le (Finset.mem_Ico.mp hs).2 (Finset.mem_Icc.mp hτ).2⟩))
      (fun s hs => hℓp s (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hs).1,
        lt_of_lt_of_le (Finset.mem_Ico.mp hs).2 (Finset.mem_Icc.mp hτ).2⟩))
  have hset : MeasurableSet[F t] {ω | ∀ τ ∈ Finset.Icc 2 t,
      errZ b (fun s => x s ω) (fun s => ℓ s ω) μ τ ≤ beta n δ τ} := by
    have hsets : MeasurableSet[F t] (⋂ τ ∈ Finset.Icc 2 t,
        {ω | errZ b (fun s => x s ω) (fun s => ℓ s ω) μ τ ≤ beta n δ τ}) :=
      Finset.measurableSet_biInter _ (fun τ hτ => measurableSet_le (hz τ hτ) measurable_const)
    convert hsets using 1
    ext ω
    simp
  have he : Measurable[F t] (fun ω => esc2 b (fun s => x s ω) (fun s => ℓ s ω) μ δ t) := by
    unfold esc2
    exact Measurable.ite hset measurable_const measurable_const
  have hbm : Measurable[F t] (fun ω => x t ω ⬝ᵥ
      (lsEst b (fun s => x s ω) (fun s => ℓ s ω) t - μ)) := by
    unfold dotProduct
    exact Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp (hx t ht)).mul
      ((measurable_pi_apply i).comp (hh.sub measurable_const))
  unfold coef
  by_cases h2 : 2 ≤ t
  · simp only [h2, if_true]
    exact ((measurable_const.mul he).mul hbm).div (measurable_const.add (hw.pow_const 2))
  · simp only [h2, if_false]; exact measurable_const


/-! ### Deterministic bounds -/

lemma lsEst_one {n : ℕ} (b : Fin n → Fin n → ℝ) (x : ℕ → Fin n → ℝ) (ℓ : ℕ → ℝ) :
    lsEst b x ℓ 1 = 0 := by
  simp [lsEst]

lemma ratio_le_min {w : ℝ} (hw : 0 ≤ w) : w / (1 + w) ^ 2 ≤ min w 1 := by
  have h1 : 0 < (1 + w) ^ 2 := by positivity
  rw [div_le_iff₀ h1]
  rcases le_or_gt w 1 with h | h
  · rw [min_eq_left h]; nlinarith [mul_nonneg hw (by positivity : (0:ℝ) ≤ 2 * w + w ^ 2)]
  · rw [min_eq_right h.le]; nlinarith

lemma ratio1_le_min {w : ℝ} (hw : 0 ≤ w) : w / (1 + w) ≤ min w 1 := by
  have h1 : 0 < 1 + w := by positivity
  rw [div_le_iff₀ h1]
  rcases le_or_gt w 1 with h | h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h.le]; nlinarith

lemma coef_sq_le {n : ℕ} {D : Set (Fin n → ℝ)} (hfull : Submodule.span ℝ D = ⊤)
    {b : Fin n → Fin n → ℝ} (hb : IsBarycentricSpanner D b) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (μ : Fin n → ℝ) (x : ℕ → Fin n → ℝ) (ℓ : ℕ → ℝ) {i t : ℕ} (hi : 1 ≤ i)
    (hit : i ≤ t) :
    coef b x ℓ μ δ i ^ 2 ≤ 4 * beta n δ t * min (width b x i ^ 2) 1 := by
  have hBt : 0 ≤ beta n δ t := beta_nonneg n δ t
  have hm0 : 0 ≤ min (width b x i ^ 2) 1 := le_min (sq_nonneg _) zero_le_one
  unfold coef
  by_cases h2 : 2 ≤ i
  · rw [if_pos h2]
    rcases esc2_cases b x ℓ μ δ i with he | ⟨he, hz⟩
    · rw [he]; simp only [mul_zero, zero_mul, zero_div]; norm_num; positivity
    · rw [he]
      have hzi : errZ b x ℓ μ i ≤ beta n δ i := hz i (Finset.mem_Icc.mpr ⟨h2, le_rfl⟩)
      have hbit : beta n δ i ≤ beta n δ t := beta_mono hδ0 hδ1 hi hit
      set w2 := width b x i ^ 2 with hw2
      have hw2e : w2 = x i ⬝ᵥ ((gram b x i)⁻¹ *ᵥ x i) := width_sq hfull hb x i
      have hw0 : 0 ≤ w2 := sq_nonneg _
      set p := x i ⬝ᵥ (lsEst b x ℓ i - μ) with hp
      have hcs := cs (gram b x i) (gram_posDef hfull hb x i) (lsEst b x ℓ i - μ) (x i)
      rw [dotProduct_comm] at hcs
      have hz0 : 0 ≤ errZ b x ℓ μ i := by
        unfold errZ
        simpa using (gram_posDef hfull hb x i).posSemidef.dotProduct_mulVec_nonneg
          (lsEst b x ℓ i - μ)
      have hp2 : p ^ 2 ≤ beta n δ t * w2 := by
        have : p ^ 2 ≤ errZ b x ℓ μ i * w2 := by rw [hw2e]; unfold errZ; exact hcs
        calc p ^ 2 ≤ errZ b x ℓ μ i * w2 := this
          _ ≤ beta n δ t * w2 := mul_le_mul_of_nonneg_right (hzi.trans hbit) hw0
      have hden : 0 < (1 + w2) ^ 2 := by positivity
      have hrat := ratio_le_min hw0
      calc (2 * 1 * p / (1 + w2)) ^ 2 = 4 * (p ^ 2 / (1 + w2) ^ 2) := by
            rw [div_pow]; ring
        _ ≤ 4 * (beta n δ t * w2 / (1 + w2) ^ 2) := by gcongr
        _ = 4 * beta n δ t * (w2 / (1 + w2) ^ 2) := by ring
        _ ≤ 4 * beta n δ t * min w2 1 := mul_le_mul_of_nonneg_left hrat (by positivity)
  · rw [if_neg h2]; norm_num; positivity

lemma sum_min_mul_log2_le {n : ℕ} {D : Set (Fin n → ℝ)} (hfull : Submodule.span ℝ D = ⊤)
    {b : Fin n → Fin n → ℝ} (hb : IsBarycentricSpanner D b) {x : ℕ → Fin n → ℝ}
    (hx : ∀ τ, 1 ≤ τ → x τ ∈ D) {t : ℕ} (ht : 1 ≤ t) :
    (∑ i ∈ Finset.Ico 1 t, min (width b x i ^ 2) 1) * Real.log 2 ≤ n * Real.log t := by
  have he : Finset.Ico 1 t = Finset.Icc 1 (t-1) := by ext s; simp; omega
  have ht' : t - 1 + 1 = t := by omega
  have hsum := sum_log_width hfull hb x (t-1)
  rw [ht', ← he] at hsum
  have h11 := lemma_11_det_le_pow hfull hb hx t ht
  have hd1 := (gram_posDef hfull hb x 1).det_pos
  have hdt := (gram_posDef hfull hb x t).det_pos
  have htpos : (0:ℝ) < t := by exact_mod_cast ht
  have hlog : Real.log (gram b x t).det ≤ n * Real.log t + Real.log (gram b x 1).det := by
    calc Real.log (gram b x t).det ≤ Real.log ((t:ℝ) ^ n * (gram b x 1).det) :=
          Real.log_le_log hdt h11
      _ = n * Real.log t + Real.log (gram b x 1).det := by
          rw [Real.log_mul (by positivity) hd1.ne', Real.log_pow]
  rw [Finset.sum_mul]
  calc ∑ i ∈ Finset.Ico 1 t, min (width b x i ^ 2) 1 * Real.log 2
      ≤ ∑ i ∈ Finset.Ico 1 t, Real.log (1 + width b x i ^ 2) :=
        Finset.sum_le_sum (fun i _ => min_le_log_div (sq_nonneg _))
    _ ≤ n * Real.log t := by rw [hsum]; linarith

lemma sum_coef_sq_le {n : ℕ} {D : Set (Fin n → ℝ)} (hfull : Submodule.span ℝ D = ⊤)
    {b : Fin n → Fin n → ℝ} (hb : IsBarycentricSpanner D b) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (μ : Fin n → ℝ) {x : ℕ → Fin n → ℝ} (ℓ : ℕ → ℝ)
    (hx : ∀ τ, 1 ≤ τ → x τ ∈ D) {t : ℕ} (ht : 1 ≤ t) :
    ∑ i ∈ Finset.Ico 1 t, coef b x ℓ μ δ i ^ 2 ≤
      4 * beta n δ t * (n * Real.log t / Real.log 2) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm := sum_min_mul_log2_le hfull hb hx ht
  have hm' : ∑ i ∈ Finset.Ico 1 t, min (width b x i ^ 2) 1 ≤ n * Real.log t / Real.log 2 := by
    rw [le_div_iff₀ hl2]; exact hm
  calc ∑ i ∈ Finset.Ico 1 t, coef b x ℓ μ δ i ^ 2
      ≤ ∑ i ∈ Finset.Ico 1 t, 4 * beta n δ t * min (width b x i ^ 2) 1 :=
        Finset.sum_le_sum (fun i hi => coef_sq_le hfull hb hδ0 hδ1 μ x ℓ
          (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2.le)
    _ = 4 * beta n δ t * ∑ i ∈ Finset.Ico 1 t, min (width b x i ^ 2) 1 := by
        rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hm' (by have := beta_nonneg n δ t; positivity)

/-! ### Numerics -/

lemma log_two_bounds : (0.69 : ℝ) < Real.log 2 ∧ Real.log 2 < 0.7 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith

lemma beta_ge {n : ℕ} {δ : ℝ} (t : ℕ) :
    128 * (n : ℝ) * Real.log t * Real.log ((t : ℝ) ^ 2 / δ) ≤ beta n δ t :=
  le_max_left _ _

lemma logL_ge {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {t : ℕ} (ht : 2 ≤ t) :
    2 * Real.log 2 ≤ Real.log ((t : ℝ) ^ 2 / δ) := by
  have ht' : (2:ℝ) ≤ t := by exact_mod_cast ht
  have h4 : (4:ℝ) ≤ (t:ℝ) ^ 2 / δ := by
    rw [le_div_iff₀ hδ0]; nlinarith
  calc 2 * Real.log 2 = Real.log 4 := by
        rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    _ ≤ _ := Real.log_le_log (by norm_num) h4

lemma numeric_main {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {t : ℕ}
    (ht : 2 ≤ t) :
    (n : ℝ) + 4 + 4 * (n * Real.log t / Real.log 2) ≤ beta n δ t / 2 := by
  obtain ⟨hl1, hl2⟩ := log_two_bounds
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ht' : (2:ℝ) ≤ t := by exact_mod_cast ht
  have hlt : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht'
  have hL := logL_ge hδ0 hδ1 ht
  have hB := beta_ge (n := n) (δ := δ) t
  set lt := Real.log t
  set L2 := Real.log 2
  set L := Real.log ((t : ℝ) ^ 2 / δ)
  have hq : 0 < (n:ℝ) * lt := by nlinarith
  -- 128 n lt L ≥ 256 n lt L2
  have h1 : 256 * (n * lt) * L2 ≤ beta n δ t := by
    calc 256 * (n * lt) * L2 = 128 * (n:ℝ) * lt * (2 * L2) := by ring
      _ ≤ 128 * (n:ℝ) * lt * L := by gcongr
      _ ≤ _ := hB
  have h2 : (n:ℝ) * L2 ≤ n * lt := by nlinarith
  have h3 : 4 * (n * lt / L2) ≤ 4 * (n * lt) / 0.69 := by
    have : n * lt / L2 ≤ n * lt / 0.69 := div_le_div_of_nonneg_left hq.le (by norm_num) hl1.le
    have e : 4 * (n * lt) / 0.69 = 4 * (n * lt / 0.69) := by ring
    rw [e]; linarith
  have h4 : (n:ℝ) ≤ n * lt / 0.69 := by
    rw [le_div_iff₀ (by norm_num)]; nlinarith
  have h5 : (4:ℝ) ≤ 4 * (n * lt) / 0.69 := by
    rw [le_div_iff₀ (by norm_num)]; nlinarith
  have h6 : 256 * (n * lt) * 0.69 ≤ 256 * (n * lt) * L2 := by gcongr
  have : (n : ℝ) + 4 + 4 * (n * lt / L2) ≤ 14 * (n * lt) := by
    have : n * lt / 0.69 + 4 * (n * lt) / 0.69 + 4 * (n * lt) / 0.69 ≤ 14 * (n * lt) := by
      have e : n * lt / 0.69 + 4 * (n * lt) / 0.69 + 4 * (n * lt) / 0.69 =
          (9 / 0.69) * (n * lt) := by ring
      rw [e]; nlinarith
    linarith
  linarith

lemma numeric_tail {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {t : ℕ}
    (ht : 2 ≤ t) :
    Real.exp (-(beta n δ t / 2) ^ 2 / (2 * (4 * beta n δ t * (n * Real.log t / Real.log 2))))
      ≤ δ / (t : ℝ) ^ 2 := by
  obtain ⟨hl1, hl2⟩ := log_two_bounds
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ht' : (2:ℝ) ≤ t := by exact_mod_cast ht
  have hlt : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht'
  have hL := logL_ge hδ0 hδ1 ht
  have hB := beta_ge (n := n) (δ := δ) t
  have htpos : (0:ℝ) < (t:ℝ) ^ 2 / δ := by positivity
  have hrhs : δ / (t : ℝ) ^ 2 = Real.exp (-Real.log ((t : ℝ) ^ 2 / δ)) := by
    rw [Real.exp_neg, Real.exp_log htpos, inv_div]
  rw [hrhs, Real.exp_le_exp]
  set lt := Real.log t
  set L2 := Real.log 2
  set L := Real.log ((t : ℝ) ^ 2 / δ)
  set β := beta n δ t
  have hq : 0 < (n:ℝ) * lt := by nlinarith
  have hLpos : 0 < L := by linarith
  have hβ : 128 * ((n:ℝ) * lt) * L ≤ β := by linarith [hB]
  have hβpos : 0 < β := by nlinarith
  -- -(β/2)^2/(2*(4β(n lt/L2))) = -(β L2)/(32 n lt)
  have he : -(β / 2) ^ 2 / (2 * (4 * β * (n * lt / L2))) = -(β * L2 / (32 * (n * lt))) := by
    field_simp
    ring
  rw [he, neg_le_neg_iff, le_div_iff₀ (by positivity)]
  nlinarith


/-! ### The deterministic induction on the good event -/

lemma noise_abs_le {n : ℕ} {D : Set (Fin n → ℝ)} {μ : Fin n → ℝ}
    (hμD : ∀ y ∈ D, μ ⬝ᵥ y ∈ Set.Icc (-1:ℝ) 1) {x : ℕ → Fin n → ℝ} {ℓ : ℕ → ℝ} {τ : ℕ}
    (hxτ : x τ ∈ D) (hℓτ : ℓ τ ∈ Set.Icc (-1:ℝ) 1) : |noise μ x ℓ τ| ≤ 2 := by
  unfold noise
  have h1 := hμD _ hxτ
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, hℓτ.1, hℓτ.2]

lemma good_path {n : ℕ} {D : Set (Fin n → ℝ)} (hfull : Submodule.span ℝ D = ⊤)
    {b : Fin n → Fin n → ℝ} (hb : IsBarycentricSpanner D b) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hn : 1 ≤ n) {μ : Fin n → ℝ}
    (hμD : ∀ y ∈ D, μ ⬝ᵥ y ∈ Set.Icc (-1:ℝ) 1) {x : ℕ → Fin n → ℝ} {ℓ : ℕ → ℝ}
    (hx : ∀ τ, 1 ≤ τ → x τ ∈ D) (hℓ : ∀ τ, 1 ≤ τ → ℓ τ ∈ Set.Icc (-1:ℝ) 1)
    (hS : ∀ t, 2 ≤ t →
      ∑ i ∈ Finset.Ico 1 t, coef b x ℓ μ δ i * (ℓ i - μ ⬝ᵥ x i) < beta n δ t / 2) :
    ∀ t, 2 ≤ t → errZ b x ℓ μ t ≤ beta n δ t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro ht
  have h12 := lemma_12_Z_growth hfull hb hμD x ℓ t (by omega)
  have hA : 2 * (∑ τ ∈ Finset.Ico 1 t,
        noise μ x ℓ τ * (x τ ⬝ᵥ (lsEst b x ℓ τ - μ)) / (1 + width b x τ ^ 2)) ≤
      4 + ∑ i ∈ Finset.Ico 1 t, coef b x ℓ μ δ i * (ℓ i - μ ⬝ᵥ x i) := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ τ ∈ Finset.Ico 1 t,
          (coef b x ℓ μ δ τ * (ℓ τ - μ ⬝ᵥ x τ) + if τ = 1 then (4:ℝ) else 0) := by
          apply Finset.sum_le_sum
          intro τ hτ
          obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hτ
          by_cases hτ1 : τ = 1
          · subst hτ1
            have hc0 : coef b x ℓ μ δ 1 = 0 := by unfold coef; simp
            rw [hc0, if_pos rfl, lsEst_one, zero_sub, dotProduct_neg, dotProduct_comm]
            have hna := noise_abs_le hμD (hx 1 le_rfl) (hℓ 1 le_rfl)
            have hc := hμD _ (hx 1 le_rfl)
            have hw : 0 ≤ width b x 1 ^ 2 := sq_nonneg _
            have hq : noise μ x ℓ 1 * -(μ ⬝ᵥ x 1) ≤ 2 := by
              rw [abs_le] at hna
              nlinarith [hc.1, hc.2, hna.1, hna.2]
            have hden : 0 < 1 + width b x 1 ^ 2 := by positivity
            have : noise μ x ℓ 1 * -(μ ⬝ᵥ x 1) / (1 + width b x 1 ^ 2) ≤ 2 := by
              rw [div_le_iff₀ hden]; nlinarith
            linarith
          · rw [if_neg hτ1, add_zero]
            have h2τ : 2 ≤ τ := by omega
            have he : esc2 b x ℓ μ δ τ = 1 := esc2_eq_one (fun s hs => by
              obtain ⟨hs1, hs2⟩ := Finset.mem_Icc.mp hs
              exact ih s (by omega) hs1)
            unfold coef
            rw [if_pos h2τ, he]
            unfold noise
            apply le_of_eq
            ring
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
          rw [if_pos (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)]
          ring
  have hB : ∑ τ ∈ Finset.Ico 1 t, noise μ x ℓ τ ^ 2 * width b x τ ^ 2 / (1 + width b x τ ^ 2)
      ≤ 4 * (n * Real.log t / Real.log 2) := by
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hm := sum_min_mul_log2_le hfull hb hx (t := t) (by omega)
    have hm' : ∑ i ∈ Finset.Ico 1 t, min (width b x i ^ 2) 1 ≤ n * Real.log t / Real.log 2 := by
      rw [le_div_iff₀ hl2]; exact hm
    calc _ ≤ ∑ τ ∈ Finset.Ico 1 t, 4 * min (width b x τ ^ 2) 1 := by
          apply Finset.sum_le_sum
          intro τ hτ
          have h1 := (Finset.mem_Ico.mp hτ).1
          have hna := noise_abs_le hμD (hx τ h1) (hℓ τ h1)
          have hn2 : noise μ x ℓ τ ^ 2 ≤ 4 := by
            have := sq_abs (noise μ x ℓ τ)
            nlinarith [abs_nonneg (noise μ x ℓ τ)]
          have hw : 0 ≤ width b x τ ^ 2 := sq_nonneg _
          rw [mul_div_assoc]
          exact mul_le_mul hn2 (ratio1_le_min hw) (by positivity) (by norm_num)
      _ = 4 * ∑ τ ∈ Finset.Ico 1 t, min (width b x τ ^ 2) 1 := by rw [Finset.mul_sum]
      _ ≤ _ := by linarith
  have hS' := hS t ht
  have hnum := numeric_main hn hδ0 hδ1 ht
  linarith

end StochLinOpt.ConfBall2.T5

namespace StochLinOpt.ConfBall2.T5
open StochLinOpt.ConfBall2 StochLinOpt.ConfBall2.Cmn

lemma tail_partial {δ : ℝ} (hδ : 0 ≤ δ) (N : ℕ) :
    ∑ k ∈ Finset.range N, δ/((k : ℝ)+2)^2 ≤ δ-δ/((N : ℝ)+1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have h : δ/((N : ℝ)+2)^2 ≤ δ/((N : ℝ)+1)-δ/((N : ℝ)+2) := by
      have h1 : 0 < (N : ℝ)+1 := by positivity
      have h2 : 0 < (N : ℝ)+2 := by positivity
      rw [le_sub_iff_add_le]
      field_simp
      nlinarith [mul_nonneg hδ (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    push_cast
    have hadd : (N : ℝ)+1+1 = (N : ℝ)+2 := by ring
    rw [hadd]
    linarith

lemma tail_tsum {δ : ℝ} (hδ : 0 ≤ δ) :
    ∑' k : ℕ, ENNReal.ofReal (δ/((k : ℝ)+2)^2) ≤ ENNReal.ofReal δ := by
  apply ENNReal.tsum_le_of_sum_range_le
  intro N
  rw [←ENNReal.ofReal_sum_of_nonneg (fun k _ => div_nonneg hδ (sq_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  exact (tail_partial hδ N).trans (sub_le_self _ (by positivity))

lemma lossHistory_mono {Ω : Type*} (ℓ : ℕ → Ω → ℝ) {s t : ℕ} (hst : s ≤ t) :
    lossHistory ℓ s ≤ lossHistory ℓ t := by
  unfold lossHistory
  refine iSup₂_le (fun τ hτ => ?_)
  have hτ' : τ ∈ Finset.Ico 1 t := by
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hτ
    exact Finset.mem_Ico.mpr ⟨h1, by omega⟩
  exact le_iSup₂ (f := fun τ (_ : τ ∈ Finset.Ico 1 t) =>
    MeasurableSpace.comap (ℓ τ) inferInstance) τ hτ'

lemma lossHistory_le {Ω : Type*} [m : MeasurableSpace Ω] (ℓ : ℕ → Ω → ℝ)
    (hℓ : ∀ t, 1 ≤ t → Measurable (ℓ t)) (t : ℕ) : lossHistory ℓ t ≤ m := by
  unfold lossHistory
  exact iSup₂_le (fun τ hτ => (hℓ τ (Finset.mem_Ico.mp hτ).1).comap_le)

lemma loss_meas_succ {Ω : Type*} (ℓ : ℕ → Ω → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    Measurable[lossHistory ℓ (t+1)] (ℓ t) := by
  rw [measurable_iff_comap_le]
  unfold lossHistory
  exact le_iSup₂ (f := fun τ (_ : τ ∈ Finset.Ico 1 (t+1)) =>
    MeasurableSpace.comap (ℓ τ) inferInstance) t (Finset.mem_Ico.mpr ⟨ht, by omega⟩)

lemma mem_confBall_of_errZ {n : ℕ} (b : Fin n → Fin n → ℝ) (x : ℕ → Fin n → ℝ) (ℓ : ℕ → ℝ)
    (μ : Fin n → ℝ) (δ : ℝ) (t : ℕ) (h : errZ b x ℓ μ t ≤ beta n δ t) :
    μ ∈ confBall b x ℓ δ t := by
  unfold confBall
  unfold errZ at h
  simp only [Set.mem_ofPred_eq]
  have e : μ - lsEst b x ℓ t = -(lsEst b x ℓ t - μ) := by abel
  rw [e, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  exact h

end StochLinOpt.ConfBall2.T5

open StochLinOpt.ConfBall2 StochLinOpt.ConfBall2.Cmn StochLinOpt.ConfBall2.T5

theorem solution {n : ℕ} {D : Set (Fin n → ℝ)} (hD : IsCompact D)
    (hfull : Submodule.span ℝ D = ⊤) {b : Fin n → Fin n → ℝ} (hb : IsBarycentricSpanner D b)
    {δ : ℝ} (hδ0 : 0 < δ) {μ : Fin n → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℓ : ℕ → Ω → ℝ) (x : ℕ → Ω → Fin n → ℝ) (henv : IsStochLinEnv P μ D ℓ x)
    (hrun : ∀ ω, IsConfBall2Run D b δ (fun t => ℓ t ω) (fun t => x t ω)) :
    ENNReal.ofReal (1 - δ) ≤
      P {ω | ∀ t : ℕ, 2 ≤ t → μ ∈ confBall b (fun s => x s ω) (fun s => ℓ s ω) δ t} := by
  classical
  -- trivial cases
  by_cases hδ1 : 1 ≤ δ
  · rw [ENNReal.ofReal_of_nonpos (by linarith)]; exact bot_le
  push Not at hδ1
  by_cases hn : n = 0
  · subst hn
    have huniv : {ω | ∀ t : ℕ, 2 ≤ t → μ ∈ confBall b (fun s => x s ω) (fun s => ℓ s ω) δ t}
        = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro t _
      unfold confBall
      simp only [Set.mem_ofPred_eq, dotProduct, Finset.univ_eq_empty, Finset.sum_empty]
      exact beta_nonneg 0 δ t
    rw [huniv, measure_univ]
    exact ENNReal.ofReal_le_one.mpr (by linarith)
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  obtain ⟨hμD, hℓm, hℓb, hxm, hcond⟩ := henv
  let F : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
    { seq := lossHistory ℓ
      mono' := fun s t hst => lossHistory_mono ℓ hst
      le' := lossHistory_le ℓ hℓm }
  have hxF : ∀ t, 1 ≤ t → Measurable[F t] (x t) := hxm
  have hℓF : ∀ t, 1 ≤ t → Measurable[F (t+1)] (ℓ t) := fun t ht => loss_meas_succ ℓ ht
  have hxD : ∀ ω τ, 1 ≤ τ → x τ ω ∈ D := fun ω τ hτ => (hrun ω τ hτ).1
  -- the sums
  let S : ℕ → Ω → ℝ := fun t ω => ∑ i ∈ Finset.Ico 1 t,
    coef b (fun s => x s ω) (fun s => ℓ s ω) μ δ i * (ℓ i ω - μ ⬝ᵥ x i ω)
  let B : ℕ → Set Ω := fun k => {ω | beta n δ (k+2) / 2 ≤ S (k+2) ω}
  have hBk : ∀ k, P (B k) ≤ ENNReal.ofReal (δ / ((k:ℝ) + 2) ^ 2) := by
    intro k
    set t := k + 2 with ht_def
    have ht2 : 2 ≤ t := by omega
    have ht1 : 1 ≤ t := by omega
    have hβpos : 0 < beta n δ t := by
      have hL := logL_ge hδ0 hδ1 ht2
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have := le_max_right (128 * (n : ℝ) * Real.log t * Real.log ((t : ℝ) ^ 2 / δ))
        ((8 / 3 * Real.log ((t : ℝ) ^ 2 / δ)) ^ 2)
      have hpos : 0 < (8 / 3 * Real.log ((t : ℝ) ^ 2 / δ)) ^ 2 := by
        have : 0 < 8 / 3 * Real.log ((t : ℝ) ^ 2 / δ) := by linarith
        positivity
      unfold beta; linarith
    have hlt : 0 < Real.log t := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hv : 0 < 4 * beta n δ t * (n * Real.log t / Real.log 2) := by
      have : (0:ℝ) < n := by exact_mod_cast hn1
      positivity
    have htail := predictable_hoeffding_tail P F ℓ (fun i ω => μ ⬝ᵥ x i ω)
      (fun i ω => coef b (fun s => x s ω) (fun s => ℓ s ω) μ δ i) t
      (K := Real.sqrt (4 * beta n δ t)) (half_pos hβpos) hv
      (fun i hi => hℓF i (Finset.mem_Ico.mp hi).1)
      (fun i hi ω => hℓb i (Finset.mem_Ico.mp hi).1 ω)
      (fun i hi => by
        have hx' := hxF i (Finset.mem_Ico.mp hi).1
        unfold dotProduct
        exact Finset.measurable_sum _ fun j _ => measurable_const.mul
          ((measurable_pi_apply j).comp hx'))
      (fun i hi ω => hμD _ (hxD ω i (Finset.mem_Ico.mp hi).1))
      (fun i hi => hcond i (Finset.mem_Ico.mp hi).1)
      (fun i hi => meas_coef F b δ μ x ℓ hxF hℓF i (Finset.mem_Ico.mp hi).1)
      (fun i hi ω => by
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hi
        apply Real.abs_le_sqrt
        have h := coef_sq_le hfull hb hδ0 hδ1 μ (fun s => x s ω) (fun s => ℓ s ω) h1 h2.le
        have hm : min (width b (fun s => x s ω) i ^ 2) 1 ≤ 1 := min_le_right _ _
        have hβ0 := beta_nonneg n δ t
        nlinarith)
    have hsub : B k ⊆ {ω | beta n δ t / 2 ≤ ∑ i ∈ Finset.Ico 1 t,
        coef b (fun s => x s ω) (fun s => ℓ s ω) μ δ i * (ℓ i ω - μ ⬝ᵥ x i ω) ∧
        ∑ i ∈ Finset.Ico 1 t, coef b (fun s => x s ω) (fun s => ℓ s ω) μ δ i ^ 2 ≤
          4 * beta n δ t * (n * Real.log t / Real.log 2)} := by
      intro ω hω
      exact ⟨hω, sum_coef_sq_le hfull hb hδ0 hδ1 μ (fun s => ℓ s ω) (hxD ω) ht1⟩
    refine (measure_mono hsub).trans (htail.trans (ENNReal.ofReal_le_ofReal ?_))
    have := numeric_tail hn1 hδ0 hδ1 ht2
    have hc : ((t:ℕ):ℝ) = (k:ℝ) + 2 := by rw [ht_def]; push_cast; ring
    rw [← hc]
    exact this
  -- the complement of the target is inside the union of the bad events
  set G := {ω | ∀ t : ℕ, 2 ≤ t → μ ∈ confBall b (fun s => x s ω) (fun s => ℓ s ω) δ t}
  have hcompl : Gᶜ ⊆ ⋃ k, B k := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_iUnion, not_exists] at hnot
    apply hω
    have hS : ∀ t, 2 ≤ t → ∑ i ∈ Finset.Ico 1 t,
        coef b (fun s => x s ω) (fun s => ℓ s ω) μ δ i * (ℓ i ω - μ ⬝ᵥ x i ω) <
          beta n δ t / 2 := by
      intro t ht
      have := hnot (t - 2)
      simp only [B, Set.mem_ofPred_eq, not_le, Nat.sub_add_cancel ht] at this
      exact this
    have hz := good_path hfull hb hδ0 hδ1 hn1 hμD (hxD ω) (fun τ hτ => hℓb τ hτ ω) hS
    intro t ht
    exact mem_confBall_of_errZ _ _ _ μ δ t (hz t ht)
  have hfail : P Gᶜ ≤ ENNReal.ofReal δ :=
    (measure_mono hcompl).trans ((measure_iUnion_le B).trans
      ((ENNReal.tsum_le_tsum hBk).trans (tail_tsum hδ0.le)))
  have h1 : (1 : ENNReal) ≤ P G + P Gᶜ := by
    calc (1 : ENNReal) = P (G ∪ Gᶜ) := by rw [Set.union_compl_self, measure_univ]
      _ ≤ P G + P Gᶜ := measure_union_le _ _
  rw [ENNReal.ofReal_sub _ hδ0.le, ENNReal.ofReal_one]
  calc 1 - ENNReal.ofReal δ ≤ 1 - P Gᶜ := tsub_le_tsub_left hfail _
    _ ≤ P G := by
      rw [tsub_le_iff_right]; exact h1
