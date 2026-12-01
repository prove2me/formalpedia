-- Prove2me | solution 1 for StructEstMDP.FiniteTime.bias_48
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:29:58.023248+00:00
-- url     : https://prove2.me/submissions/1827214b-f39e-46cb-abea-6d00e7057719

import Mathlib
import Definitions.hex_33.hex_de.Def_FoundationsML_ReinforcementLearning_IsTransitionKernel
import Definitions.hex_17.hex_46.Def_FoundationsML_ReinforcementLearning_IsPolicy
import Definitions.hex_d6.hex_f5.Def_StructEstMDP_FiniteTime_Setting

open FoundationsML.ReinforcementLearning MeasureTheory StructEstMDP.FiniteTime

namespace Aux_bias_48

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

theorem stateDist_prob {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (ρ : S → ℝ) (hρ : IsDist ρ)
    (π : S → A → ℝ) (hπ : IsPolicy π) (t : ℕ) :
    (∀ s, 0 ≤ stateDist P ρ π t s) ∧ ∑ s, stateDist P ρ π t s = 1 := by
  refine ⟨fun s => Finset.sum_nonneg fun s0 _ =>
    mul_nonneg (hρ.1 s0) ((occ_prob P hP π hπ s0 t).1 s), ?_⟩
  unfold stateDist
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, (occ_prob P hP π hπ _ t).2, mul_one]
  exact hρ.2

theorem stateDist_summable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (ρ : S → ℝ) (hρ : IsDist ρ)
    (π : S → A → ℝ) (hπ : IsPolicy π) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s : S) :
    Summable (fun t : ℕ => γ ^ t * stateDist P ρ π t s) := by
  refine Summable.of_nonneg_of_le (fun t => mul_nonneg (pow_nonneg hγ0 t)
    ((stateDist_prob P hP ρ hρ π hπ t).1 s)) (fun t => ?_) (summable_geometric_of_lt_one hγ0 hγ1)
  have h1 : stateDist P ρ π t s ≤ 1 := by
    rw [← (stateDist_prob P hP ρ hρ π hπ t).2]
    exact Finset.single_le_sum (f := fun x => stateDist P ρ π t x)
      (fun x _ => (stateDist_prob P hP ρ hρ π hπ t).1 x) (Finset.mem_univ s)
  exact mul_le_of_le_one_right (pow_nonneg hγ0 t) h1

/-- (48)(i): `E_π[∑ γᵗ f(s_t,a_t)] = (1−γ)⁻¹ ∑_{s,a} d(s,a;π) f(s,a)`. -/
theorem polMean_eq_visitation {S A E : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (ρ : S → ℝ) (hρ : IsDist ρ)
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π : S → A → ℝ) (hπ : IsPolicy π) (f : S × A → E) :
    polMean P γ ρ π f = (1 - γ)⁻¹ • ∑ s, ∑ a, visitation P γ ρ π s a • f (s, a) := by
  have h1γ : (1 - γ) ≠ 0 := by linarith
  have hsum : ∀ s a, Summable (fun t : ℕ => (γ ^ t * stateDist P ρ π t s * π s a) • f (s, a)) :=
    fun s a => ((stateDist_summable P hP ρ hρ π hπ γ hγ0 hγ1 s).mul_right (π s a)).smul_const _
  have hvis : ∀ s a, visitation P γ ρ π s a • f (s, a) =
      (1 - γ) • ∑' t : ℕ, (γ ^ t * stateDist P ρ π t s * π s a) • f (s, a) := by
    intro s a
    unfold visitation
    rw [Summable.tsum_smul_const ((stateDist_summable P hP ρ hρ π hπ γ hγ0 hγ1 s).mul_right (π s a)),
      tsum_mul_right, smul_smul]
    congr 1; ring
  simp only [hvis, ← Finset.smul_sum, smul_smul, inv_mul_cancel₀ h1γ, one_smul]
  unfold polMean
  have e1 : ∀ s, ∑ a, ∑' t : ℕ, (γ ^ t * stateDist P ρ π t s * π s a) • f (s, a) =
      ∑' t : ℕ, ∑ a, (γ ^ t * stateDist P ρ π t s * π s a) • f (s, a) :=
    fun s => (Summable.tsum_finsetSum (fun a _ => hsum s a)).symm
  simp only [e1]
  rw [← Summable.tsum_finsetSum (fun s _ => summable_sum fun a _ => hsum s a)]
  refine tsum_congr fun t => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_smul]
  ring_nf

end Aux_bias_48

open Aux_bias_48 in
theorem solution {S A : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype A] [DecidableEq A] [Nonempty A]
    (P : S → A → S → ℝ) (ρ : S → ℝ) (γ : ℝ)
    (hP : IsTransitionKernel P) (hρ : IsDist ρ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {p : ℕ} (r : S → A → EuclideanSpace ℝ (Fin p) → ℝ) (Lr Lg : ℝ)
    (h3 : Assumption3 r Lr Lg)
    (Cd : ℝ) (hCd0 : 0 < Cd)
    (hCd : ∀ w w' : S → A → ℝ,
      tvDist (visitation P γ ρ (softmax w)) (visitation P γ ρ (softmax w')) ≤
        Cd * frobNorm (w - w'))
    (θ : EuclideanSpace ℝ (Fin p)) (Qhat Q : S → A → ℝ) (ε : ℝ)
    (hQ : supNorm (Qhat - Q) ≤ ε) :
    ‖polMean P γ ρ (optPolicy P γ r θ) (fun x => gradient (r x.1 x.2) θ) -
        polMean P γ ρ (softmax Qhat) (fun x => gradient (r x.1 x.2) θ)‖ ≤
      2 * (Lr / (1 - γ)) * Cd * Real.sqrt (Fintype.card S * Fintype.card A) *
        (ε + supNorm (optQ P γ r θ - Q)) := by
  have h1γ : 0 < 1 - γ := by linarith
  set f : S × A → EuclideanSpace ℝ (Fin p) := fun x => gradient (r x.1 x.2) θ with hf
  have hfb : ∀ x, ‖f x‖ ≤ Lr := fun x => (h3.2.2 x.1 x.2).2.1 θ
  set w := optQ P γ r θ
  have hπ : IsPolicy (softmax w) := softmax_isPolicy w
  have hπ' : IsPolicy (softmax Qhat) := softmax_isPolicy Qhat
  set d := visitation P γ ρ (softmax w)
  set d' := visitation P γ ρ (softmax Qhat)
  have hle_sup : ∀ (g : S → A → ℝ) (s : S) (a : A), |g s a| ≤ supNorm g := by
    intro g s a
    exact Finset.le_sup' (fun x : S × A => |g x.1 x.2|) (Finset.mem_univ (s, a))
  have hsup0 : ∀ g : S → A → ℝ, 0 ≤ supNorm g := fun g =>
    le_trans (abs_nonneg _) (hle_sup g (Classical.arbitrary S) (Classical.arbitrary A))
  -- step (i)-(ii): TV bound
  have hstep1 : ‖polMean P γ ρ (softmax w) f - polMean P γ ρ (softmax Qhat) f‖ ≤
      2 * (Lr / (1 - γ)) * tvDist d d' := by
    rw [polMean_eq_visitation P hP ρ hρ γ hγ0 hγ1 _ hπ f,
      polMean_eq_visitation P hP ρ hρ γ hγ0 hγ1 _ hπ' f, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h1γ)]
    have : ‖∑ s, ∑ a, d s a • f (s, a) - ∑ s, ∑ a, d' s a • f (s, a)‖ ≤
        Lr * ∑ s, ∑ a, |d s a - d' s a| := by
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [← sub_smul, norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hfb _) (abs_nonneg _)
    unfold tvDist
    calc (1 - γ)⁻¹ * ‖∑ s, ∑ a, d s a • f (s, a) - ∑ s, ∑ a, d' s a • f (s, a)‖
        ≤ (1 - γ)⁻¹ * (Lr * ∑ s, ∑ a, |d s a - d' s a|) :=
          mul_le_mul_of_nonneg_left this (inv_nonneg.mpr h1γ.le)
      _ = 2 * (Lr / (1 - γ)) * (1 / 2 * ∑ s, ∑ a, |d s a - d' s a|) := by
          field_simp
  -- step (iii): Lemma 5
  have hstep2 : tvDist d d' ≤ Cd * frobNorm (w - Qhat) := hCd w Qhat
  -- step (iv): Frobenius vs sup norm
  have hstep3 : frobNorm (w - Qhat) ≤ Real.sqrt (Fintype.card S * Fintype.card A) *
      (ε + supNorm (optQ P γ r θ - Q)) := by
    have hent : ∀ s a, |(w - Qhat) s a| ≤ ε + supNorm (optQ P γ r θ - Q) := by
      intro s a
      have h1 := hle_sup (Qhat - Q) s a
      have h2 := hle_sup (optQ P γ r θ - Q) s a
      simp only [Pi.sub_apply] at h1 h2 ⊢
      calc |w s a - Qhat s a| ≤ |optQ P γ r θ s a - Q s a| + |Qhat s a - Q s a| := by
            have e : w s a - Qhat s a = (optQ P γ r θ s a - Q s a) - (Qhat s a - Q s a) := by
              simp only [w]; ring
            rw [e]; exact abs_sub _ _
        _ ≤ ε + supNorm (optQ P γ r θ - Q) := by linarith
    set c := ε + supNorm (optQ P γ r θ - Q) with hc
    have hc0 : 0 ≤ c := le_trans (abs_nonneg _) (hent (Classical.arbitrary S) (Classical.arbitrary A))
    unfold frobNorm
    rw [show Real.sqrt (Fintype.card S * Fintype.card A) * c =
      Real.sqrt (Fintype.card S * Fintype.card A * c ^ 2) by
        rw [Real.sqrt_mul' _ (sq_nonneg c), Real.sqrt_sq hc0]]
    apply Real.sqrt_le_sqrt
    calc ∑ s, ∑ a, (w - Qhat) s a ^ 2 ≤ ∑ _s : S, ∑ _a : A, c ^ 2 := by
          refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun a _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hent s a) 2
      _ = Fintype.card S * Fintype.card A * c ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ]; ring
  have hsqrt0 : 0 ≤ Real.sqrt (Fintype.card S * Fintype.card A) := Real.sqrt_nonneg _
  have hLq : 0 ≤ Lr / (1 - γ) := div_nonneg h3.1.le h1γ.le
  calc ‖polMean P γ ρ (optPolicy P γ r θ) f - polMean P γ ρ (softmax Qhat) f‖
      = ‖polMean P γ ρ (softmax w) f - polMean P γ ρ (softmax Qhat) f‖ := rfl
    _ ≤ 2 * (Lr / (1 - γ)) * tvDist d d' := hstep1
    _ ≤ 2 * (Lr / (1 - γ)) * (Cd * frobNorm (w - Qhat)) :=
        mul_le_mul_of_nonneg_left hstep2 (by positivity)
    _ ≤ 2 * (Lr / (1 - γ)) * (Cd * (Real.sqrt (Fintype.card S * Fintype.card A) *
          (ε + supNorm (optQ P γ r θ - Q)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep3 hCd0.le) (by positivity)
    _ = _ := by ring
