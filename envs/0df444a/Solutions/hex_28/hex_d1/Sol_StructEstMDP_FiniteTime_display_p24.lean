-- Prove2me | solution 1 for StructEstMDP.FiniteTime.display_p24
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:26:33.60573+00:00
-- url     : https://prove2.me/submissions/c06a8fb4-6568-456a-bf9b-e59c4640be65
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_33.hex_de.Def_FoundationsML_ReinforcementLearning_IsTransitionKernel
import Definitions.hex_17.hex_46.Def_FoundationsML_ReinforcementLearning_IsPolicy
import Definitions.hex_d6.hex_f5.Def_StructEstMDP_FiniteTime_Setting
import Theorems.hex_93.hex_f3.Thm_StructEstMDP_FiniteTime_lemma_2
import Theorems.hex_7f.hex_d3.Thm_StructEstMDP_FiniteTime_gradLhat_lipschitz
import Theorems.hex_b0.hex_1e.Thm_StructEstMDP_FiniteTime_display_40
import Theorems.hex_32.hex_e7.Thm_StructEstMDP_FiniteTime_bias_48
import Theorems.hex_1b.hex_f9.Thm_StructEstMDP_FiniteTime_trackingError_integrable
import Theorems.hex_50.hex_b4.Thm_StructEstMDP_FiniteTime_optQ_fixedPoint

open FoundationsML.ReinforcementLearning MeasureTheory StructEstMDP.FiniteTime

namespace Aux_display_p24

theorem softmax_isPolicy {S A : Type*} [Fintype A] [Nonempty A] (w : S → A → ℝ) :
    IsPolicy (softmax w) := by
  intro s
  have hpos : 0 < ∑ b, Real.exp (w s b) :=
    Finset.sum_pos (fun b _ => Real.exp_pos _) Finset.univ_nonempty
  refine ⟨fun a => div_nonneg (Real.exp_pos _).le hpos.le, ?_⟩
  simp only [softmax, ← Finset.sum_div]
  exact div_self hpos.ne'

/-- `‖∑' γᵗ • vₜ‖ ≤ B/(1−γ)` when every `‖vₜ‖ ≤ B`. -/
theorem norm_tsum_geom_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (v : ℕ → E) (B : ℝ) (hv : ∀ t, ‖v t‖ ≤ B) :
    ‖∑' t : ℕ, γ ^ t • v t‖ ≤ B / (1 - γ) := by
  have hgeo := summable_geometric_of_lt_one hγ0 hγ1
  have hs : Summable (fun t : ℕ => ‖γ ^ t • v t‖) := by
    refine Summable.of_nonneg_of_le (fun t => norm_nonneg _) (fun t => ?_) (hgeo.mul_right B)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hγ0 t)]
    exact mul_le_mul_of_nonneg_left (hv t) (pow_nonneg hγ0 t)
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  calc ∑' t : ℕ, ‖γ ^ t • v t‖ ≤ ∑' t : ℕ, γ ^ t * B := by
        refine hs.tsum_le_tsum (fun t => ?_) (hgeo.mul_right B)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hγ0 t)]
        exact mul_le_mul_of_nonneg_left (hv t) (pow_nonneg hγ0 t)
    _ = B / (1 - γ) := by
        rw [tsum_mul_right, tsum_geometric_of_lt_one hγ0 hγ1, div_eq_inv_mul]

theorem dataMean_norm_le {S A E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {m : ℕ} (D : Fin m → Traj S A) (hm : 0 < m)
    (f : S × A → E) (B : ℝ) (hf : ∀ x, ‖f x‖ ≤ B) :
    ‖dataMean γ D f‖ ≤ B / (1 - γ) := by
  unfold dataMean
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm')]
  calc (m : ℝ)⁻¹ * ‖∑ j, ∑' t : ℕ, γ ^ t • f (D j t)‖
      ≤ (m : ℝ)⁻¹ * ∑ _j : Fin m, B / (1 - γ) := by
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ => ?_)) (inv_nonneg.mpr hm'.le)
        exact norm_tsum_geom_le γ hγ0 hγ1 _ B (fun t => hf _)
    _ = B / (1 - γ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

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

theorem polMean_norm_le {S A E : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ρ : S → ℝ) (hρ : IsDist ρ) (π : S → A → ℝ) (hπ : IsPolicy π)
    (f : S × A → E) (B : ℝ) (hf : ∀ x, ‖f x‖ ≤ B) :
    ‖polMean P γ ρ π f‖ ≤ B / (1 - γ) := by
  unfold polMean
  refine norm_tsum_geom_le γ hγ0 hγ1 _ B (fun t => ?_)
  have hμ := stateDist_prob P hP ρ hρ π hπ t
  calc ‖∑ s, ∑ a, (stateDist P ρ π t s * π s a) • f (s, a)‖
      ≤ ∑ s, ∑ a, (stateDist P ρ π t s * π s a) * B := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hμ.1 s) ((hπ s).1 a))]
        exact mul_le_mul_of_nonneg_left (hf _) (mul_nonneg (hμ.1 s) ((hπ s).1 a))
    _ = B := by
        simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, (hπ _).2, one_mul]
        rw [hμ.2, one_mul]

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

theorem lse_abs_le {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] (Q : S → A → ℝ) (s : S) :
    |logSumExp Q s| ≤ dist Q 0 + Real.log (Fintype.card A) := by
  have hd : ∀ b, |Q s b| ≤ dist Q 0 := by
    intro b
    have h2 : dist (Q s b) 0 ≤ dist Q 0 :=
      (dist_le_pi_dist (Q s) ((0 : S → A → ℝ) s) b).trans (dist_le_pi_dist Q 0 s)
    simpa [Real.dist_eq] using h2
  have hlog0 : logSumExp (0 : S → A → ℝ) s = Real.log (Fintype.card A) := by
    simp [logSumExp]
  have u1 := lse_le Q 0 s (dist Q 0) (fun b => by
    have := abs_le.mp (hd b); simp only [Pi.zero_apply]; linarith)
  have u2 := lse_le 0 Q s (dist Q 0) (fun b => by
    have := abs_le.mp (hd b); simp only [Pi.zero_apply]; linarith)
  rw [hlog0] at u1 u2
  have hlogA : 0 ≤ Real.log (Fintype.card A) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  rw [abs_le]; constructor <;> linarith

theorem optQ_dist_bound {S A : Type*} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (γ : ℝ) (hP : IsTransitionKernel P) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {p : ℕ} (r : S → A → EuclideanSpace ℝ (Fin p) → ℝ) (Cr : ℝ) (h1 : Assumption1 r Cr)
    (θ : EuclideanSpace ℝ (Fin p)) :
    dist (optQ P γ r θ) 0 ≤ (Cr + Real.log (Fintype.card A)) / (1 - γ) := by
  set Q := optQ P γ r θ
  have hfix : softBellman P γ r θ Q = Q := (optQ_fixedPoint P γ hP hγ0 hγ1 r θ).1
  set δ := dist Q 0 with hδ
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
          exact mul_le_mul_of_nonneg_left (lse_abs_le Q s') ((hP s a).1 s')
      _ = δ + Real.log (Fintype.card A) := by rw [← Finset.sum_mul, (hP s a).2, one_mul]
  have hδ0 : δ ≤ Cr + γ * (δ + Real.log (Fintype.card A)) := by
    have h0 : 0 ≤ Cr + γ * (δ + Real.log (Fintype.card A)) :=
      le_trans (abs_nonneg _) (hpt (Classical.arbitrary S) (Classical.arbitrary A))
    refine (dist_pi_le_iff h0).mpr fun s => (dist_pi_le_iff h0).mpr fun a => ?_
    simpa [Real.dist_eq] using hpt s a
  have h1γ : 0 < 1 - γ := by linarith
  have hlogA : 0 ≤ Real.log (Fintype.card A) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  rw [le_div_iff₀ h1γ]; nlinarith

/-- `L̂` is bounded under Assumption 1. -/
theorem Lhat_bound {S A : Type*} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (ρ : S → ℝ) (γ : ℝ) (hP : IsTransitionKernel P) (hρ : IsDist ρ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {p : ℕ} (r : S → A → EuclideanSpace ℝ (Fin p) → ℝ) (Cr : ℝ) (h1 : Assumption1 r Cr)
    {m : ℕ} (D : Fin m → Traj S A) (hm : 0 < m) (θ : EuclideanSpace ℝ (Fin p)) :
    |Lhat P γ ρ r D θ| ≤ Cr / (1 - γ) +
      ((Cr + Real.log (Fintype.card A)) / (1 - γ) + Real.log (Fintype.card A)) := by
  unfold Lhat
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · have := dataMean_norm_le γ hγ0 hγ1 D hm (fun x => r x.1 x.2 θ) Cr (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h1.2 _ _ θ).1]; exact (h1.2 _ _ θ).2)
    rwa [Real.norm_eq_abs] at this
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ s, |ρ s * optV P γ r θ s|
        ≤ ∑ s, ρ s * ((Cr + Real.log (Fintype.card A)) / (1 - γ) + Real.log (Fintype.card A)) := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [abs_mul, abs_of_nonneg (hρ.1 s)]
          refine mul_le_mul_of_nonneg_left ?_ (hρ.1 s)
          unfold optV
          exact (lse_abs_le _ s).trans
            (by linarith [optQ_dist_bound P γ hP hγ0 hγ1 r Cr h1 θ])
      _ = _ := by rw [← Finset.sum_mul, hρ.2, one_mul]

/-- The descent lemma for a function with `L`-Lipschitz gradient (lower form). -/
theorem descent {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (L : ℝ) (hf : ∀ x, HasGradientAt f (gradient f x) x)
    (hL : ∀ x y, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) (x h : E) :
    f x + inner ℝ (gradient f x) h - L / 2 * ‖h‖ ^ 2 ≤ f (x + h) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f (x + t • h))
      (inner ℝ (gradient f (x + t • h)) h) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => x + t • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add x
    have h2 := (hf (x + t • h)).hasFDerivAt.comp_hasDerivAt t h1
    refine h2.congr_deriv ?_
    simp
  set c := inner ℝ (gradient f x) h with hc
  have hB : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (L / 2 * ‖h‖ ^ 2) * t ^ 2 + (-c) * t + (-f x))
      ((L / 2 * ‖h‖ ^ 2) * ((2 : ℕ) * t ^ (2 - 1)) + (-c) * 1) t := fun t =>
    (((hasDerivAt_pow 2 t).const_mul (L / 2 * ‖h‖ ^ 2)).add
      ((hasDerivAt_id' t).const_mul (-c))).add_const (-f x)
  have key := image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := 1)
    (f := fun t : ℝ => -f (x + t • h)) (f' := fun t => -inner ℝ (gradient f (x + t • h)) h)
    (B := fun t : ℝ => (L / 2 * ‖h‖ ^ 2) * t ^ 2 + (-c) * t + (-f x))
    (B' := fun t : ℝ => (L / 2 * ‖h‖ ^ 2) * ((2 : ℕ) * t ^ (2 - 1)) + (-c) * 1)
    (fun t _ => (hderiv t).neg.continuousAt.continuousWithinAt)
    (fun t _ => (hderiv t).neg.hasDerivWithinAt)
    (by simp)
    (fun t _ => (hB t).continuousAt.continuousWithinAt)
    (fun t _ => (hB t).hasDerivWithinAt)
    (fun t ht => by
      show _ ≤ _
      have hc' : |inner ℝ (gradient f (x + t • h) - gradient f x) h| ≤ L * t * ‖h‖ ^ 2 := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        have := hL (x + t • h) x
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at this
        calc ‖gradient f (x + t • h) - gradient f x‖ * ‖h‖ ≤ L * (t * ‖h‖) * ‖h‖ :=
              mul_le_mul_of_nonneg_right this (norm_nonneg _)
          _ = L * t * ‖h‖ ^ 2 := by ring
      rw [inner_sub_left] at hc'
      have := (abs_le.mp hc').1
      push_cast
      nlinarith)
    (Set.right_mem_Icc.mpr zero_le_one)
  simp only [one_smul, one_pow, mul_one] at key
  linarith

end Aux_display_p24

open Aux_display_p24 in
theorem solution {S A : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype A] [DecidableEq A] [Nonempty A]
    (P : S → A → S → ℝ) (ρ : S → ℝ) (γ : ℝ)
    (hP : IsTransitionKernel P) (hρ : IsDist ρ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {p : ℕ} (r : S → A → EuclideanSpace ℝ (Fin p) → ℝ) (Cr Lr Lg : ℝ)
    (h1 : Assumption1 r Cr) (h3 : Assumption3 r Lr Lg)
    {m : ℕ} (D : Fin m → Traj S A) (hm : 0 < m)
    (Cd : ℝ) (hCd0 : 0 < Cd)
    (hCd : ∀ w w' : S → A → ℝ,
      tvDist (visitation P γ ρ (softmax w)) (visitation P γ ρ (softmax w')) ≤
        Cd * frobNorm (w - w'))
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (ℱ : Filtration ℕ mΩ)
    (α ε : ℝ) (hα : 0 < α) (θ₀ : EuclideanSpace ℝ (Fin p)) (π₀ : S → A → ℝ)
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (π Qhat : ℕ → Ω → S → A → ℝ)
    (τE τA : ℕ → Ω → Traj S A)
    (hrun : IsMLIRLRun P γ ρ r D Pr ℱ α ε θ₀ π₀ θ π Qhat τE τA)
    (K : ℕ) (hK : 1 ≤ K) :
    let Lq := Lr / (1 - γ)
    let Lc := 2 * Lq * Lr * Cd * Real.sqrt (Fintype.card S * Fintype.card A) / (1 - γ) +
      2 * Lg / (1 - γ)
    let C1 := 4 * Cd * Lq ^ 2 * Real.sqrt (Fintype.card S * Fintype.card A)
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ∫ ω, ‖gradient (Lhat P γ ρ r D) (θ k ω)‖ ^ 2 ∂Pr ≤
      2 * Lc * Lq ^ 2 * α +
        C1 / K * ∑ k ∈ Finset.range K,
          ∫ ω, (supNorm (optQ P γ r (θ k ω) - softQ P γ r (θ k ω) (π k ω)) + ε) ∂Pr +
        ∫ ω, (Lhat P γ ρ r D (θ K ω) - Lhat P γ ρ r D (θ 0 ω)) / (K * α) ∂Pr := by
  intro Lq Lc C1
  set L := Lhat P γ ρ r D with hLdef
  set G := gradient L with hGdef
  set sq := Real.sqrt (Fintype.card S * Fintype.card A) with hsq
  have h1γ : 0 < 1 - γ := by linarith
  have hLr : 0 < Lr := h3.1
  have hLq0 : 0 ≤ Lq := div_nonneg hLr.le h1γ.le
  have hsq0 : 0 ≤ sq := Real.sqrt_nonneg _
  have hLc0 : 0 ≤ Lc := by
    have : 0 ≤ Lg := h3.2.1.le
    positivity
  have hC1 : C1 = 2 * Lq * (2 * Lq * Cd * sq) := by simp only [C1, hsq]; ring
  -- gradient formula (Lemma 2) at every θ
  have hgradL : ∀ θ', HasGradientAt L (dataMean γ D (fun x => gradient (r x.1 x.2) θ') -
      polMean P γ ρ (optPolicy P γ r θ') (fun x => gradient (r x.1 x.2) θ')) θ' := fun θ' =>
    (lemma_2 P ρ γ hP hρ hγ0 hγ1 r Lr Lg h3 D hm (softmax (fun _ _ => (0 : ℝ)))
      (softmax_isPolicy _) θ').2
  have hGeq : ∀ θ', G θ' = dataMean γ D (fun x => gradient (r x.1 x.2) θ') -
      polMean P γ ρ (optPolicy P γ r θ') (fun x => gradient (r x.1 x.2) θ') :=
    fun θ' => (hgradL θ').gradient
  have hGradL : ∀ θ', HasGradientAt L (G θ') θ' := fun θ' => by rw [hGeq]; exact hgradL θ'
  have hGLip : ∀ x y, ‖G x - G y‖ ≤ Lc * ‖x - y‖ := fun x y =>
    gradLhat_lipschitz P ρ γ hP hρ hγ0 hγ1 r Lr Lg h3 D hm Cd hCd0 hCd x y
  have hGcont : Continuous G := by
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal Lc) fun x y => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hLc0]
    exact hGLip x y
  have hLcont : Continuous L :=
    continuous_iff_continuousAt.mpr fun x => (hGradL x).differentiableAt.continuousAt
  have hrb : ∀ θ' x, ‖gradient (r (x : S × A).1 x.2) θ'‖ ≤ Lr :=
    fun θ' x => (h3.2.2 x.1 x.2).2.1 θ'
  have hpolπθ : ∀ θ', IsPolicy (optPolicy P γ r θ') := fun θ' => softmax_isPolicy _
  have hGbound : ∀ θ', ‖G θ'‖ ≤ 2 * Lq := by
    intro θ'
    rw [hGeq]
    refine (norm_sub_le _ _).trans ?_
    have := dataMean_norm_le γ hγ0 hγ1 D hm _ Lr (hrb θ')
    have := polMean_norm_le P hP γ hγ0 hγ1 ρ hρ _ (hpolπθ θ') _ Lr (hrb θ')
    simp only [Lq]; linarith
  -- bound on L
  set CL := Cr / (1 - γ) +
      ((Cr + Real.log (Fintype.card A)) / (1 - γ) + Real.log (Fintype.card A)) with hCL
  have hLb : ∀ θ', |L θ'| ≤ CL := fun θ' => Lhat_bound P ρ γ hP hρ hγ0 hγ1 r Cr h1 D hm θ'
  -- measurability
  have hθm : ∀ k, Measurable[ℱ k] (θ k) := hrun.theta_adapted
  have hθm' : ∀ k, Measurable (θ k) := fun k => (hθm k).mono (ℱ.le k) le_rfl
  have hLint : ∀ k, Integrable (fun ω => L (θ k ω)) Pr := fun k =>
    Integrable.of_bound (hLcont.measurable.comp (hθm' k)).aestronglyMeasurable CL
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hLb _)
  have hG2int : ∀ k, Integrable (fun ω => ‖G (θ k ω)‖ ^ 2) Pr := fun k =>
    Integrable.of_bound ((hGcont.measurable.comp (hθm' k)).norm.pow_const 2).aestronglyMeasurable
      ((2 * Lq) ^ 2) (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hGbound _) 2)
  have hTint : ∀ k, Integrable
      (fun ω => supNorm (optQ P γ r (θ k ω) - softQ P γ r (θ k ω) (π k ω))) Pr := fun k =>
    trackingError_integrable P ρ γ hP hγ0 hγ1 r Cr Lr Lg h1 h3 D Pr ℱ α ε θ₀ π₀ θ π Qhat τE τA
      hrun k
  -- the per-step inequality in expectation
  have hstep : ∀ k, α * ∫ ω, ‖G (θ k ω)‖ ^ 2 ∂Pr ≤
      ∫ ω, L (θ (k + 1) ω) ∂Pr - ∫ ω, L (θ k ω) ∂Pr +
        α * C1 * ∫ ω, (supNorm (optQ P γ r (θ k ω) - softQ P γ r (θ k ω) (π k ω)) + ε) ∂Pr +
        2 * Lc * Lq ^ 2 * α ^ 2 := by
    intro k
    set hE := fun ω => hGrad γ r (θ k ω) (τE k ω) with hhE
    set hA := fun ω => hGrad γ r (θ k ω) (τA k ω) with hhA
    set g := fun ω => hE ω - hA ω with hg
    have hgb : ∀ ω, ‖g ω‖ ≤ 2 * Lq := fun ω =>
      display_40 γ hγ0 hγ1 r Lr Lg h3 (θ k ω) (τE k ω) (τA k ω)
    have hhGb : ∀ θ' τ, ‖hGrad γ r θ' τ‖ ≤ Lq := fun θ' τ =>
      norm_tsum_geom_le γ hγ0 hγ1 _ Lr (fun t => hrb θ' (τ t))
    have hEint : Integrable hE Pr :=
      Integrable.of_bound ((hrun.gradE_measurable k).mono (ℱ.le (k + 1))).aestronglyMeasurable Lq
        (Filter.Eventually.of_forall fun ω => hhGb _ _)
    have hAint : Integrable hA Pr :=
      Integrable.of_bound ((hrun.gradA_measurable k).mono (ℱ.le (k + 1))).aestronglyMeasurable Lq
        (Filter.Eventually.of_forall fun ω => hhGb _ _)
    have hgint : Integrable g Pr := hEint.sub hAint
    have hGk : StronglyMeasurable[ℱ k] (fun ω => G (θ k ω)) :=
      (hGcont.measurable.comp (hθm k)).stronglyMeasurable
    have hGkm : StronglyMeasurable (fun ω => G (θ k ω)) := hGk.mono (ℱ.le k)
    have hinner_int : Integrable (fun ω => inner ℝ (G (θ k ω)) (g ω)) Pr := by
      refine Integrable.of_bound ((hGkm.inner (hEint.1.sub hAint.1).stronglyMeasurable_mk).aestronglyMeasurable.congr ?_) (2 * Lq * (2 * Lq)) ?_
      · filter_upwards [(hEint.1.sub hAint.1).ae_eq_mk] with ω hω
        simp only [hg]
        rw [← hω]; rfl
      · filter_upwards with ω
        rw [Real.norm_eq_abs]
        refine (abs_real_inner_le_norm _ _).trans ?_
        exact mul_le_mul (hGbound _) (hgb ω) (norm_nonneg _) (by positivity)
    -- pull-out property
    have hpull : Pr[fun ω => inner ℝ (G (θ k ω)) (g ω) | ℱ k] =ᵐ[Pr]
        fun ω => inner ℝ (G (θ k ω)) (Pr[g | ℱ k] ω) :=
      condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hGk hinner_int hgint (μ := Pr)
    have hcg : Pr[g | ℱ k] =ᵐ[Pr] fun ω => dataMean γ D (fun x => gradient (r x.1 x.2) (θ k ω)) -
        polMean P γ ρ (π (k + 1) ω) (fun x => gradient (r x.1 x.2) (θ k ω)) := by
      have := condExp_sub hEint hAint (ℱ k)
      filter_upwards [this, hrun.condMean_expert k, hrun.condMean_agent k] with ω h1' h2' h3'
      have e : g = hE - hA := rfl
      rw [e, h1', Pi.sub_apply, h2', h3']
    have hint_eq : ∫ ω, inner ℝ (G (θ k ω)) (g ω) ∂Pr =
        ∫ ω, inner ℝ (G (θ k ω)) (dataMean γ D (fun x => gradient (r x.1 x.2) (θ k ω)) -
          polMean P γ ρ (π (k + 1) ω) (fun x => gradient (r x.1 x.2) (θ k ω))) ∂Pr := by
      rw [← integral_condExp (ℱ.le k)]
      refine integral_congr_ae ?_
      filter_upwards [hpull, hcg] with ω h1' h2'
      rw [h1', h2']
    have hb_int : Integrable (fun ω => inner ℝ (G (θ k ω))
        (dataMean γ D (fun x => gradient (r x.1 x.2) (θ k ω)) -
          polMean P γ ρ (π (k + 1) ω) (fun x => gradient (r x.1 x.2) (θ k ω)))) Pr := by
      refine (integrable_condExp (m := ℱ k) (μ := Pr)
        (f := fun ω => inner ℝ (G (θ k ω)) (g ω))).congr ?_
      filter_upwards [hpull, hcg] with ω h1' h2'
      rw [h1', h2']
    -- pointwise lower bound on ⟨∇L̂(θ_k), E[g_k | ℱ_k]⟩
    have hptb : ∀ ω, ‖G (θ k ω)‖ ^ 2 - C1 *
        (supNorm (optQ P γ r (θ k ω) - softQ P γ r (θ k ω) (π k ω)) + ε) ≤
        inner ℝ (G (θ k ω)) (dataMean γ D (fun x => gradient (r x.1 x.2) (θ k ω)) -
          polMean P γ ρ (π (k + 1) ω) (fun x => gradient (r x.1 x.2) (θ k ω))) := by
      intro ω
      set Gk := G (θ k ω)
      set e := polMean P γ ρ (optPolicy P γ r (θ k ω)) (fun x => gradient (r x.1 x.2) (θ k ω)) -
        polMean P γ ρ (π (k + 1) ω) (fun x => gradient (r x.1 x.2) (θ k ω)) with he
      have hdecomp : dataMean γ D (fun x => gradient (r x.1 x.2) (θ k ω)) -
          polMean P γ ρ (π (k + 1) ω) (fun x => gradient (r x.1 x.2) (θ k ω)) = Gk + e := by
        simp only [Gk, hGeq, he]; abel
      have hbias := bias_48 P ρ γ hP hρ hγ0 hγ1 r Lr Lg h3 Cd hCd0 hCd (θ k ω) (Qhat k ω)
        (softQ P γ r (θ k ω) (π k ω)) ε (hrun.policy_eval k ω)
      rw [← hrun.policy_improve k ω] at hbias
      rw [hdecomp, inner_add_right, real_inner_self_eq_norm_sq]
      have hie : -(‖Gk‖ * ‖e‖) ≤ inner ℝ Gk e := by
        have := abs_real_inner_le_norm Gk e
        linarith [(abs_le.mp this).1]
      have hGk : ‖Gk‖ ≤ 2 * Lq := hGbound _
      have he' : ‖e‖ ≤ 2 * Lq * Cd * sq *
          (ε + supNorm (optQ P γ r (θ k ω) - softQ P γ r (θ k ω) (π k ω))) := hbias
      have hT0 : 0 ≤ ε + supNorm (optQ P γ r (θ k ω) - softQ P γ r (θ k ω) (π k ω)) := by
        have hε0 : 0 ≤ ε := by
          refine le_trans ?_ (hrun.policy_eval k ω)
          unfold supNorm
          exact le_trans (abs_nonneg _) (Finset.le_sup' (fun x : S × A =>
            |(Qhat k ω - softQ P γ r (θ k ω) (π k ω)) x.1 x.2|)
            (Finset.mem_univ (Classical.arbitrary (S × A))))
        have : 0 ≤ supNorm (optQ P γ r (θ k ω) - softQ P γ r (θ k ω) (π k ω)) := by
          unfold supNorm
          exact le_trans (abs_nonneg _) (Finset.le_sup' (fun x : S × A =>
            |(optQ P γ r (θ k ω) - softQ P γ r (θ k ω) (π k ω)) x.1 x.2|)
            (Finset.mem_univ (Classical.arbitrary (S × A))))
        linarith
      have : ‖Gk‖ * ‖e‖ ≤ 2 * Lq * (2 * Lq * Cd * sq *
          (ε + supNorm (optQ P γ r (θ k ω) - softQ P γ r (θ k ω) (π k ω)))) :=
        mul_le_mul hGk he' (norm_nonneg _) (by positivity)
      rw [hC1]
      nlinarith
    -- pointwise descent
    have hdesc : ∀ ω, L (θ k ω) + α * inner ℝ (G (θ k ω)) (g ω) - 2 * Lc * Lq ^ 2 * α ^ 2 ≤
        L (θ (k + 1) ω) := by
      intro ω
      have hupd : θ (k + 1) ω = θ k ω + α • g ω := hrun.reward_update k ω
      have hd := descent L Lc hGradL hGLip (θ k ω) (α • g ω)
      rw [← hupd, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hα] at hd
      have hg2 : ‖g ω‖ ^ 2 ≤ (2 * Lq) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hgb ω) 2
      have : Lc / 2 * (α * ‖g ω‖) ^ 2 ≤ 2 * Lc * Lq ^ 2 * α ^ 2 := by
        have : Lc / 2 * (α * ‖g ω‖) ^ 2 = Lc / 2 * α ^ 2 * ‖g ω‖ ^ 2 := by ring
        rw [this]
        calc Lc / 2 * α ^ 2 * ‖g ω‖ ^ 2 ≤ Lc / 2 * α ^ 2 * (2 * Lq) ^ 2 :=
              mul_le_mul_of_nonneg_left hg2 (by positivity)
          _ = 2 * Lc * Lq ^ 2 * α ^ 2 := by ring
      linarith
    have hI1 : Integrable (fun ω => L (θ k ω) + α * inner ℝ (G (θ k ω)) (g ω)) Pr :=
      (hLint k).add (hinner_int.const_mul α)
    have hint1 : ∫ ω, (L (θ k ω) + α * inner ℝ (G (θ k ω)) (g ω) - 2 * Lc * Lq ^ 2 * α ^ 2) ∂Pr ≤
        ∫ ω, L (θ (k + 1) ω) ∂Pr :=
      integral_mono (hI1.sub (integrable_const _)) (hLint (k + 1)) hdesc
    have e1 : ∫ ω, (L (θ k ω) + α * inner ℝ (G (θ k ω)) (g ω) - 2 * Lc * Lq ^ 2 * α ^ 2) ∂Pr =
        ∫ ω, L (θ k ω) ∂Pr + α * ∫ ω, inner ℝ (G (θ k ω)) (g ω) ∂Pr - 2 * Lc * Lq ^ 2 * α ^ 2 := by
      rw [integral_sub hI1 (integrable_const _), integral_add (hLint k) (hinner_int.const_mul α),
        integral_const_mul, integral_const, probReal_univ, one_smul]
    rw [e1, hint_eq] at hint1
    have hI2 : Integrable (fun ω => C1 *
        (supNorm (optQ P γ r (θ k ω) - softQ P γ r (θ k ω) (π k ω)) + ε)) Pr :=
      ((hTint k).add (integrable_const ε)).const_mul C1
    have hint2 : ∫ ω, (‖G (θ k ω)‖ ^ 2 - C1 *
        (supNorm (optQ P γ r (θ k ω) - softQ P γ r (θ k ω) (π k ω)) + ε)) ∂Pr ≤
        ∫ ω, inner ℝ (G (θ k ω)) (dataMean γ D (fun x => gradient (r x.1 x.2) (θ k ω)) -
          polMean P γ ρ (π (k + 1) ω) (fun x => gradient (r x.1 x.2) (θ k ω))) ∂Pr :=
      integral_mono ((hG2int k).sub hI2) hb_int hptb
    rw [integral_sub (hG2int k) hI2, integral_const_mul] at hint2
    nlinarith
  -- sum and divide
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range K) => hstep k
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_range_sub (fun k => ∫ ω, L (θ k ω) ∂Pr), ← Finset.mul_sum, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at hsum
  have hlast : ∫ ω, (L (θ K ω) - L (θ 0 ω)) / (K * α) ∂Pr =
      (∫ ω, L (θ K ω) ∂Pr - ∫ ω, L (θ 0 ω) ∂Pr) / (K * α) := by
    rw [integral_div, integral_sub (hLint K) (hLint 0)]
  rw [hlast]
  have hKα : 0 < (K : ℝ) * α := mul_pos hKpos hα
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hKpos]
  have e1 : (2 * Lc * Lq ^ 2 * α + C1 / K * ∑ k ∈ Finset.range K,
      ∫ ω, (supNorm (optQ P γ r (θ k ω) - softQ P γ r (θ k ω) (π k ω)) + ε) ∂Pr +
      (∫ ω, L (θ K ω) ∂Pr - ∫ ω, L (θ 0 ω) ∂Pr) / (K * α)) * K * α =
      2 * Lc * Lq ^ 2 * α ^ 2 * K + α * C1 * ∑ k ∈ Finset.range K,
      ∫ ω, (supNorm (optQ P γ r (θ k ω) - softQ P γ r (θ k ω) (π k ω)) + ε) ∂Pr +
      (∫ ω, L (θ K ω) ∂Pr - ∫ ω, L (θ 0 ω) ∂Pr) := by
    field_simp
  rw [← mul_le_mul_iff_of_pos_right hα, e1]
  linarith
