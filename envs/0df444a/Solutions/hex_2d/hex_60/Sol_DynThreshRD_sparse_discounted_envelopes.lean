-- Prove2me | solution 1 for DynThreshRD.sparse_discounted_envelopes
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:13:34.294459+00:00
-- url     : https://prove2.me/submissions/e2d639bb-8ba3-4238-beb6-d4795af4c559

import Definitions.hex_e4.hex_98.Def_DynThreshRD_SparseBounds
import Theorems.hex_6f.hex_e0.Thm_DynThreshRD_sparse_label_envelope
open DynThreshRD DynThreshRD.SparseDesign MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
private lemma env_pos (t : ℕ) (s : PHist t) : 1 ≤ envelope t s := by
  unfold envelope
  split_ifs <;> linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 4) t]
private lemma menv (t : ℕ) : Measurable (envelope t) := by
  have ml : Measurable (label t) := by
    cases t with
    | zero => exact measurable_const
    | succ t => exact (measurable_snd.snd.comp (measurable_pi_apply 0)).nat_floor
  exact measurable_const.add (Measurable.ite (measurableSet_le measurable_const ml) measurable_const measurable_const)
private lemma mh (t : ℕ) : Measurable (fun ω => St ω t) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _
private lemma one_env (t : ℕ) : (∫⁻ ω, ENNReal.ofReal (envelope t (St ω t)) ∂law model 0) = 2 := by
  cases t with
  | zero => norm_num [envelope,label]
  | succ t => exact (sparse_label_envelope (t+1)).2
private lemma scale (A : ℝ) (hA : 0 ≤ A) (t : ℕ) :
    (∫⁻ ω, ENNReal.ofReal (A * envelope t (St ω t)) ∂law model 0) = ENNReal.ofReal A * 2 := by
  simp_rw [ENNReal.ofReal_mul hA]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,one_env]
private lemma geom_fin : (∑' t : ℕ, ENNReal.ofReal ((1/2:ℝ)^t)) < ⊤ := by
  simp_rw [ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1/2)]
  apply (tsum_geometric_lt_top).2
  norm_num
private lemma cross (A : ℝ) (hA : 0 ≤ A) (t p : ℕ) :
    (∫⁻ ω, ENNReal.ofReal (Real.sqrt (A * envelope t (St ω t)) *
      Real.sqrt (A * envelope p (St ω p))) ∂law model 0) ≤ (ENNReal.ofReal A * 2 + ENNReal.ofReal A * 2) := by
  conv_rhs => lhs; rw [← scale A hA t]
  conv_rhs => rhs; rw [← scale A hA p]
  have m : Measurable (fun ω => ENNReal.ofReal (A * envelope t (St ω t))) := (measurable_const.mul ((menv t).comp (mh t))).ennreal_ofReal
  rw [← lintegral_add_left m]
  apply lintegral_mono
  intro ω
  have ht := mul_nonneg hA (zero_le_one.trans (env_pos t (St ω t)))
  have hp := mul_nonneg hA (zero_le_one.trans (env_pos p (St ω p)))
  dsimp only
  rw [← ENNReal.ofReal_add ht hp]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [sq_nonneg (Real.sqrt (A * envelope t (St ω t)) - Real.sqrt (A * envelope p (St ω p))), Real.sq_sqrt ht,Real.sq_sqrt hp]

theorem solution (A : ℝ) (hA : 0 ≤ A) :
    (∀ t : ℕ, Measurable (envelope t) ∧ (∀ s : PHist t, 1 ≤ envelope t s) ∧
      (∫⁻ ω, ENNReal.ofReal (A * envelope t (St ω t)) ∂law model 0) = ENNReal.ofReal A * 2) ∧
    (∑' t : ℕ, ENNReal.ofReal ((1/2:ℝ)^t) *
      ∫⁻ ω, ENNReal.ofReal (A * envelope t (St ω t)) ∂law model 0) < ⊤ ∧
    (∑' t : ℕ, ∑' p : ℕ, (if t < p then ENNReal.ofReal ((1/2:ℝ)^(t+p)) *
      ∫⁻ ω, ENNReal.ofReal (Real.sqrt (A * envelope t (St ω t)) *
        Real.sqrt (A * envelope p (St ω p))) ∂law model 0 else 0)) < ⊤ := by
  refine ⟨fun t => ⟨menv t,env_pos t,scale A hA t⟩,?_,?_⟩
  · simp_rw [scale A hA]
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_lt_top geom_fin (by finiteness)
  · let b (t : ℕ) := ENNReal.ofReal ((1/2:ℝ)^t)
    let C := ENNReal.ofReal A * 2 + ENNReal.ofReal A * 2
    calc
      _ ≤ ∑' t : ℕ, ∑' p : ℕ, b t * (b p * C) := by
        gcongr with t p
        split_ifs
        · rw [pow_add,ENNReal.ofReal_mul (by positivity),←mul_assoc]
          exact mul_le_mul_right (cross A hA t p) _
        · exact zero_le
      _ < ⊤ := by
        simp_rw [ENNReal.tsum_mul_left,ENNReal.tsum_mul_right]
        exact ENNReal.mul_lt_top geom_fin (ENNReal.mul_lt_top geom_fin (by dsimp [C]; finiteness))
