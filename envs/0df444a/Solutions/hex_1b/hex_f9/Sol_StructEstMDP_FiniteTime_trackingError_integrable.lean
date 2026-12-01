-- Prove2me | solution 1 for StructEstMDP.FiniteTime.trackingError_integrable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:15:33.441217+00:00
-- url     : https://prove2.me/submissions/c83e8f63-1d6e-4ba1-9ecc-6ec32d69cb48

import Mathlib
import Definitions.hex_33.hex_de.Def_FoundationsML_ReinforcementLearning_IsTransitionKernel
import Definitions.hex_17.hex_46.Def_FoundationsML_ReinforcementLearning_IsPolicy
import Definitions.hex_d6.hex_f5.Def_StructEstMDP_FiniteTime_Setting
import Theorems.hex_50.hex_b4.Thm_StructEstMDP_FiniteTime_optQ_fixedPoint
import Theorems.hex_71.hex_12.Thm_StructEstMDP_FiniteTime_optQ_lipschitz

open FoundationsML.ReinforcementLearning MeasureTheory StructEstMDP.FiniteTime

namespace Aux_trackingError_integrable

theorem softmax_isPolicy {S A : Type*} [Fintype A] [Nonempty A] (w : S → A → ℝ) :
    IsPolicy (softmax w) := by
  intro s
  have hpos : 0 < ∑ b, Real.exp (w s b) :=
    Finset.sum_pos (fun b _ => Real.exp_pos _) Finset.univ_nonempty
  refine ⟨fun a => div_nonneg (Real.exp_pos _).le hpos.le, ?_⟩
  simp only [softmax, ← Finset.sum_div]
  exact div_self hpos.ne'

theorem occ_prob {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (π : S → A → ℝ) (hπ : IsPolicy π)
    (s0 : S) : ∀ t, (∀ s, 0 ≤ OccupationDist π P s0 t s) ∧ ∑ s, OccupationDist π P s0 t s = 1 := by
  have hIT0 : ∀ s s', 0 ≤ InducedTransition π P s s' := fun s s' =>
    Finset.sum_nonneg fun a _ => mul_nonneg ((hπ s).1 a) ((hP s a).1 s')
  have hIT1 : ∀ s, ∑ s', InducedTransition π P s s' = 1 := by
    intro s
    unfold InducedTransition
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, (hP s _).2, mul_one]
    exact (hπ s).2
  intro t
  induction t with
  | zero =>
    refine ⟨fun s => ?_, ?_⟩
    · simp only [OccupationDist]
      split_ifs <;> norm_num
    · simp [OccupationDist]
  | succ t ih =>
    refine ⟨fun s' => ?_, ?_⟩
    · simp only [OccupationDist]
      exact Finset.sum_nonneg fun s _ => mul_nonneg (ih.1 s) (hIT0 s s')
    · simp only [OccupationDist]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hIT1, mul_one]
      exact ih.2

theorem pv_summable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (π : S → A → ℝ) (hπ : IsPolicy π)
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (R : S → A → ℝ) (s : S) :
    Summable (fun t : ℕ => γ ^ t * ∑ s', OccupationDist π P s t s' * InducedReward π R s') := by
  have hocc := occ_prob P hP π hπ s
  have hgeo := summable_geometric_of_lt_one hγ0 hγ1
  refine Summable.of_norm_bounded (hgeo.mul_right (∑ s', |InducedReward π R s'|)) fun t => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 t)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ0 t)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s' _ => ?_)
  rw [abs_mul, abs_of_nonneg ((hocc t).1 s')]
  have hle : OccupationDist π P s t s' ≤ 1 := by
    rw [← (hocc t).2]
    exact Finset.single_le_sum (f := fun x => OccupationDist π P s t x)
      (fun x _ => (hocc t).1 x) (Finset.mem_univ s')
  exact mul_le_of_le_one_left (abs_nonneg _) hle

theorem pv_bound {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (π : S → A → ℝ) (hπ : IsPolicy π)
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (R : S → A → ℝ) (B : ℝ)
    (hB : ∀ s, |InducedReward π R s| ≤ B) (s : S) :
    |PolicyValue π P R γ s| ≤ B / (1 - γ) := by
  have hocc := occ_prob P hP π hπ s
  have hgeo := summable_geometric_of_lt_one hγ0 hγ1
  have hterm : ∀ t : ℕ, |γ ^ t * ∑ s', OccupationDist π P s t s' * InducedReward π R s'| ≤
      γ ^ t * B := by
    intro t
    rw [abs_mul, abs_of_nonneg (pow_nonneg hγ0 t)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ0 t)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ s', |OccupationDist π P s t s' * InducedReward π R s'|
        ≤ ∑ s', OccupationDist π P s t s' * B := by
          refine Finset.sum_le_sum fun s' _ => ?_
          rw [abs_mul, abs_of_nonneg ((hocc t).1 s')]
          exact mul_le_mul_of_nonneg_left (hB s') ((hocc t).1 s')
      _ = B := by rw [← Finset.sum_mul, (hocc t).2, one_mul]
  have hS := pv_summable P hP π hπ γ hγ0 hγ1 R s
  have hG : Summable (fun t : ℕ => γ ^ t * B) := hgeo.mul_right B
  have hval : ∑' t : ℕ, γ ^ t * B = B / (1 - γ) := by
    rw [tsum_mul_right, tsum_geometric_of_lt_one hγ0 hγ1, div_eq_inv_mul]
  unfold PolicyValue
  rw [abs_le]
  constructor
  · have := hS.neg.tsum_le_tsum (fun t => by have := abs_le.mp (hterm t); linarith) hG
    rw [tsum_neg, hval] at this
    linarith
  · have := hS.tsum_le_tsum (fun t => le_of_abs_le (hterm t)) hG
    rw [hval] at this
    exact this

theorem negMulLog_le_one (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.negMulLog x ≤ 1 := by
  rcases h0.eq_or_lt with h | h
  · rw [← h]; simp
  · have := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
    rw [Real.log_inv] at this
    have e : Real.negMulLog x = x * (-Real.log x) := by rw [Real.negMulLog]; ring
    rw [e]
    calc x * (-Real.log x) ≤ x * (x⁻¹ - 1) := mul_le_mul_of_nonneg_left this h.le
      _ = 1 - x := by field_simp
      _ ≤ 1 := by linarith

theorem entropy_bound {A : Type*} [Fintype A] (q : A → ℝ) (h0 : ∀ a, 0 ≤ q a)
    (h1 : ∑ a, q a = 1) : 0 ≤ entropy q ∧ entropy q ≤ Fintype.card A := by
  have hle : ∀ a, q a ≤ 1 := fun a => by
    rw [← h1]
    exact Finset.single_le_sum (f := q) (fun x _ => h0 x) (Finset.mem_univ a)
  unfold entropy
  refine ⟨Finset.sum_nonneg fun a _ => Real.negMulLog_nonneg (h0 a) (hle a), ?_⟩
  calc ∑ a, Real.negMulLog (q a) ≤ ∑ _a : A, (1 : ℝ) :=
        Finset.sum_le_sum fun a _ => negMulLog_le_one _ (h0 a) (hle a)
    _ = Fintype.card A := by simp

theorem lse_le {S A : Type*} [Fintype A] [Nonempty A] (Q Q' : S → A → ℝ) (s : S) (δ : ℝ)
    (h : ∀ b, Q s b ≤ Q' s b + δ) : logSumExp Q s ≤ logSumExp Q' s + δ := by
  unfold logSumExp
  have hpos' : 0 < ∑ b, Real.exp (Q' s b) :=
    Finset.sum_pos (fun b _ => Real.exp_pos _) Finset.univ_nonempty
  have hpos : 0 < ∑ b, Real.exp (Q s b) :=
    Finset.sum_pos (fun b _ => Real.exp_pos _) Finset.univ_nonempty
  have hle : ∑ b, Real.exp (Q s b) ≤ Real.exp δ * ∑ b, Real.exp (Q' s b) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [h b])
  calc Real.log (∑ b, Real.exp (Q s b)) ≤ Real.log (Real.exp δ * ∑ b, Real.exp (Q' s b)) :=
        Real.log_le_log hpos hle
    _ = Real.log (∑ b, Real.exp (Q' s b)) + δ := by
        rw [Real.log_mul (Real.exp_pos _).ne' hpos'.ne', Real.log_exp]; ring

theorem optQ_bound {S A : Type*} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (γ : ℝ) (hP : IsTransitionKernel P) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {p : ℕ} (r : S → A → EuclideanSpace ℝ (Fin p) → ℝ) (Cr : ℝ) (h1 : Assumption1 r Cr)
    (θ : EuclideanSpace ℝ (Fin p)) (s : S) (a : A) :
    |optQ P γ r θ s a| ≤ (Cr + Real.log (Fintype.card A)) / (1 - γ) := by
  set Q := optQ P γ r θ
  have hfix : softBellman P γ r θ Q = Q := (optQ_fixedPoint P γ hP hγ0 hγ1 r θ).1
  set δ := dist Q 0 with hδ
  have hd : ∀ s b, |Q s b| ≤ δ := by
    intro s b
    have h2 : dist (Q s b) 0 ≤ δ :=
      (dist_le_pi_dist (Q s) ((0 : S → A → ℝ) s) b).trans (dist_le_pi_dist Q 0 s)
    simpa [Real.dist_eq] using h2
  have hlog0 : ∀ s', logSumExp (0 : S → A → ℝ) s' = Real.log (Fintype.card A) := by
    intro s'; simp [logSumExp]
  have hlse : ∀ s', |logSumExp Q s'| ≤ δ + Real.log (Fintype.card A) := by
    intro s'
    have u1 := lse_le Q 0 s' δ (fun b => by have := abs_le.mp (hd s' b); simp; linarith)
    have u2 := lse_le 0 Q s' δ (fun b => by have := abs_le.mp (hd s' b); simp; linarith)
    rw [hlog0] at u1 u2
    have hlogA : 0 ≤ Real.log (Fintype.card A) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    rw [abs_le]; constructor <;> linarith
  have hpt : ∀ s a, |Q s a| ≤ Cr + γ * (δ + Real.log (Fintype.card A)) := by
    intro s a
    rw [show Q s a = softBellman P γ r θ Q s a from (congrFun (congrFun hfix s) a).symm]
    simp only [softBellman]
    have hr : |r s a θ| ≤ Cr := by
      rw [abs_of_nonneg (h1.2 s a θ).1]; exact (h1.2 s a θ).2
    refine (abs_add_le _ _).trans (add_le_add hr ?_)
    rw [abs_mul, abs_of_nonneg hγ0]
    refine mul_le_mul_of_nonneg_left ?_ hγ0
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ s', |P s a s' * logSumExp Q s'| ≤ ∑ s', P s a s' * (δ + Real.log (Fintype.card A)) := by
          refine Finset.sum_le_sum fun s' _ => ?_
          rw [abs_mul, abs_of_nonneg ((hP s a).1 s')]
          exact mul_le_mul_of_nonneg_left (hlse s') ((hP s a).1 s')
      _ = δ + Real.log (Fintype.card A) := by rw [← Finset.sum_mul, (hP s a).2, one_mul]
  have hδ0 : δ ≤ Cr + γ * (δ + Real.log (Fintype.card A)) := by
    have h0 : 0 ≤ Cr + γ * (δ + Real.log (Fintype.card A)) :=
      le_trans (abs_nonneg _) (hpt (Classical.arbitrary S) (Classical.arbitrary A))
    refine (dist_pi_le_iff h0).mpr fun s => (dist_pi_le_iff h0).mpr fun a => ?_
    simpa [Real.dist_eq] using hpt s a
  have h1γ : 0 < 1 - γ := by linarith
  have hlogA : 0 ≤ Real.log (Fintype.card A) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  have : δ ≤ (Cr + Real.log (Fintype.card A)) / (1 - γ) := by
    rw [le_div_iff₀ h1γ]; nlinarith
  exact (hd s a).trans this

theorem softQ_bound {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (γ : ℝ) (hP : IsTransitionKernel P) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {p : ℕ} (r : S → A → EuclideanSpace ℝ (Fin p) → ℝ) (Cr : ℝ) (h1 : Assumption1 r Cr)
    (θ : EuclideanSpace ℝ (Fin p)) (π : S → A → ℝ) (hπ : IsPolicy π) (s : S) (a : A) :
    |softQ P γ r θ π s a| ≤ Cr + γ * ((Cr + Fintype.card A) / (1 - γ)) := by
  have hIR : ∀ s', |InducedReward π (softReward r θ π) s'| ≤ Cr + Fintype.card A := by
    intro s'
    have he := entropy_bound (π s') (hπ s').1 (hπ s').2
    unfold InducedReward softReward
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ a, |π s' a * (r s' a θ + entropy (π s'))| ≤ ∑ a, π s' a * (Cr + Fintype.card A) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [abs_mul, abs_of_nonneg ((hπ s').1 a)]
          refine mul_le_mul_of_nonneg_left ?_ ((hπ s').1 a)
          rw [abs_of_nonneg (add_nonneg (h1.2 s' a θ).1 he.1)]
          linarith [(h1.2 s' a θ).2]
      _ = Cr + Fintype.card A := by rw [← Finset.sum_mul, (hπ s').2, one_mul]
  have hV : ∀ s', |softV P γ r θ π s'| ≤ (Cr + Fintype.card A) / (1 - γ) := fun s' =>
    pv_bound P hP π hπ γ hγ0 hγ1 _ _ hIR s'
  unfold softQ
  have hr : |r s a θ| ≤ Cr := by
    rw [abs_of_nonneg (h1.2 s a θ).1]; exact (h1.2 s a θ).2
  refine (abs_add_le _ _).trans (add_le_add hr ?_)
  rw [abs_mul, abs_of_nonneg hγ0]
  refine mul_le_mul_of_nonneg_left ?_ hγ0
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ s', |P s a s' * softV P γ r θ π s'| ≤ ∑ s', P s a s' * ((Cr + Fintype.card A) / (1 - γ)) := by
        refine Finset.sum_le_sum fun s' _ => ?_
        rw [abs_mul, abs_of_nonneg ((hP s a).1 s')]
        exact mul_le_mul_of_nonneg_left (hV s') ((hP s a).1 s')
    _ = (Cr + Fintype.card A) / (1 - γ) := by rw [← Finset.sum_mul, (hP s a).2, one_mul]

/-- Measurability of the soft Q-function along measurable parameters and policies. -/
theorem softQ_measurable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    {Ω : Type*} [MeasurableSpace Ω]
    (P : S → A → S → ℝ) (γ : ℝ) (hP : IsTransitionKernel P) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {p : ℕ} (r : S → A → EuclideanSpace ℝ (Fin p) → ℝ) (hr : ∀ s a, Continuous (r s a))
    (Θ : Ω → EuclideanSpace ℝ (Fin p)) (hΘ : Measurable Θ)
    (Pol : Ω → S → A → ℝ) (hPol : ∀ s a, Measurable (fun ω => Pol ω s a))
    (hPolpol : ∀ ω, IsPolicy (Pol ω)) (s : S) (a : A) :
    Measurable (fun ω => softQ P γ r (Θ ω) (Pol ω) s a) := by
  have hIT : ∀ s s', Measurable (fun ω => InducedTransition (Pol ω) P s s') := by
    intro s s'
    unfold InducedTransition
    exact Finset.measurable_sum _ fun a _ => (hPol s a).mul measurable_const
  have hOcc : ∀ s0 t s, Measurable (fun ω => OccupationDist (Pol ω) P s0 t s) := by
    intro s0 t
    induction t with
    | zero => intro s; simp only [OccupationDist]; exact measurable_const
    | succ t ih =>
      intro s'
      simp only [OccupationDist]
      exact Finset.measurable_sum _ fun s _ => (ih s).mul (hIT s s')
  have hR : ∀ s', Measurable (fun ω => InducedReward (Pol ω) (softReward r (Θ ω) (Pol ω)) s') := by
    intro s'
    unfold InducedReward softReward entropy
    refine Finset.measurable_sum _ fun a _ => (hPol s' a).mul ?_
    refine ((hr s' a).measurable.comp hΘ).add ?_
    exact Finset.measurable_sum _ fun b _ =>
      Real.continuous_negMulLog.measurable.comp (hPol s' b)
  have hV : ∀ s', Measurable (fun ω => softV P γ r (Θ ω) (Pol ω) s') := by
    intro s'
    unfold softV PolicyValue
    refine measurable_of_tendsto_metrizable (f := fun n ω => ∑ t ∈ Finset.range n, γ ^ t *
        ∑ s'', OccupationDist (Pol ω) P s' t s'' * InducedReward (Pol ω) (softReward r (Θ ω) (Pol ω)) s'')
      (fun n => ?_) ?_
    · exact Finset.measurable_sum _ fun t _ => measurable_const.mul
        (Finset.measurable_sum _ fun s'' _ => (hOcc s' t s'').mul (hR s''))
    · rw [tendsto_pi_nhds]
      intro ω
      exact (pv_summable P hP (Pol ω) (hPolpol ω) γ hγ0 hγ1 _ s').hasSum.tendsto_sum_nat
  unfold softQ
  exact ((hr s a).measurable.comp hΘ).add (measurable_const.mul
    (Finset.measurable_sum _ fun s' _ => measurable_const.mul (hV s')))

end Aux_trackingError_integrable

open Aux_trackingError_integrable in
theorem solution {S A : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype A] [DecidableEq A] [Nonempty A]
    (P : S → A → S → ℝ) (ρ : S → ℝ) (γ : ℝ)
    (hP : IsTransitionKernel P) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {p : ℕ} (r : S → A → EuclideanSpace ℝ (Fin p) → ℝ) (Cr Lr Lg : ℝ)
    (h1 : Assumption1 r Cr) (h3 : Assumption3 r Lr Lg)
    {m : ℕ} (D : Fin m → Traj S A)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (Pr : Measure Ω) [IsFiniteMeasure Pr]
    (ℱ : Filtration ℕ mΩ)
    (α ε : ℝ) (θ₀ : EuclideanSpace ℝ (Fin p)) (π₀ : S → A → ℝ)
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (π Qhat : ℕ → Ω → S → A → ℝ)
    (τE τA : ℕ → Ω → Traj S A)
    (hrun : IsMLIRLRun P γ ρ r D Pr ℱ α ε θ₀ π₀ θ π Qhat τE τA)
    (k : ℕ) :
    Integrable (fun ω => supNorm (optQ P γ r (θ k ω) - softQ P γ r (θ k ω) (π k ω))) Pr := by
  have hr : ∀ s a, Continuous (r s a) := fun s a => (h3.2.2 s a).1.continuous
  have hθ : Measurable (θ k) := (hrun.theta_adapted k).mono (ℱ.le k) le_rfl
  have hπmeas : ∀ s a, Measurable (fun ω => π k ω s a) := by
    intro s a
    cases k with
    | zero => simp only [hrun.init_policy]; exact measurable_const
    | succ j =>
      simp only [hrun.policy_improve, softmax]
      have hq : ∀ b, Measurable (fun ω => Qhat j ω s b) := fun b =>
        (hrun.qhat_adapted j s b).mono (ℱ.le j) le_rfl
      exact (hq a).exp.div (Finset.measurable_sum _ fun b _ => (hq b).exp)
  have hpol : ∀ ω, IsPolicy (π k ω) := by
    intro ω
    cases k with
    | zero => rw [hrun.init_policy ω]; exact hrun.init_isPolicy
    | succ j => rw [hrun.policy_improve j ω]; exact softmax_isPolicy _
  have hLq0 : 0 ≤ Lr / (1 - γ) := div_nonneg h3.1.le (by linarith)
  have hoptc : ∀ s a, Continuous (fun θ' => optQ P γ r θ' s a) := by
    intro s a
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (Lr / (1 - γ))) fun x y => ?_).continuous
    rw [Real.dist_eq, Real.coe_toNNReal _ hLq0, dist_eq_norm]
    exact optQ_lipschitz P γ hP hγ0 hγ1 r Lr Lg h3 x y s a
  have hcoord : ∀ s a, Measurable (fun ω =>
      |optQ P γ r (θ k ω) s a - softQ P γ r (θ k ω) (π k ω) s a|) := by
    intro s a
    exact (((hoptc s a).measurable.comp hθ).sub
      (softQ_measurable P γ hP hγ0 hγ1 r hr (θ k) hθ (π k) hπmeas hpol s a)).abs
  have hmeas : Measurable (fun ω => supNorm (optQ P γ r (θ k ω) - softQ P γ r (θ k ω) (π k ω))) := by
    unfold supNorm
    simp only [Pi.sub_apply]
    have := Finset.measurable_sup' (s := (Finset.univ : Finset (S × A))) Finset.univ_nonempty
      (f := fun x : S × A => fun ω =>
        |optQ P γ r (θ k ω) x.1 x.2 - softQ P γ r (θ k ω) (π k ω) x.1 x.2|)
      (fun x _ => hcoord x.1 x.2)
    convert this using 1
    funext ω
    rw [Finset.sup'_apply]
  set C := (Cr + Real.log (Fintype.card A)) / (1 - γ) +
    (Cr + γ * ((Cr + Fintype.card A) / (1 - γ))) with hC
  refine Integrable.of_bound hmeas.aestronglyMeasurable C (Filter.Eventually.of_forall fun ω => ?_)
  have hnn : 0 ≤ supNorm (optQ P γ r (θ k ω) - softQ P γ r (θ k ω) (π k ω)) := by
    unfold supNorm
    exact le_trans (abs_nonneg _) (Finset.le_sup' (fun x : S × A =>
      |(optQ P γ r (θ k ω) - softQ P γ r (θ k ω) (π k ω)) x.1 x.2|)
      (Finset.mem_univ (Classical.arbitrary (S × A))))
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  refine Finset.sup'_le _ _ fun x _ => ?_
  simp only [Pi.sub_apply]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · exact optQ_bound P γ hP hγ0 hγ1 r Cr h1 (θ k ω) x.1 x.2
  · exact softQ_bound P γ hP hγ0 hγ1 r Cr h1 (θ k ω) (π k ω) (hpol ω) x.1 x.2
