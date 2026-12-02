-- Prove2me | solution 1 for SubstitutePricing.Dynamic.step_4_prob
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T15:59:23.980815+00:00
-- url     : https://prove2.me/submissions/e6f59110-6ce1-4c2d-b9a9-8c3c2d793e42

import Definitions.hex_5a.hex_c4.Def_SubstitutePricing_Dynamic_Model
set_option autoImplicit false
open SubstitutePricing.Dynamic

set_option maxHeartbeats 800000 in
theorem solution (M : Model) (hM : M.Assumptions)
    (S : Finset (Fin M.n)) (hS : S.Nonempty) (δ : Fin M.n → ℝ) (m : ℝ)
    (hm : (m / M.μ - 1) * Real.exp ((m + M.u0) / M.μ) =
      ∑ i ∈ S, Real.exp ((M.a i - δ i) / M.μ)) :
    let qstar : (Fin M.n → ℝ) × ℝ := (M.pstar δ m, M.μ / m)
    qstar ∈ M.choiceDomain S ∧
    (∀ q ∈ M.choiceDomain S, M.probObjective S δ q ≤ M.probObjective S δ qstar) ∧
    (∀ q ∈ M.choiceDomain S,
      M.probObjective S δ q = M.probObjective S δ qstar →
      q.2 = qstar.2 ∧ ∀ i ∈ S, q.1 i = qstar.1 i) := by
  classical
  let ps : Fin M.n → ℝ := M.pstar δ m
  let p0 : ℝ := M.μ / m
  change (ps, p0) ∈ M.choiceDomain S ∧
    (∀ q ∈ M.choiceDomain S, M.probObjective S δ q ≤ M.probObjective S δ (ps, p0)) ∧
    (∀ q ∈ M.choiceDomain S, M.probObjective S δ q = M.probObjective S δ (ps, p0) →
      q.2 = p0 ∧ ∀ i ∈ S, q.1 i = ps i)
  have hmu : M.μ ≠ 0 := ne_of_gt hM.mu_pos
  have hsumexp : 0 < ∑ i ∈ S, Real.exp ((M.a i - δ i) / M.μ) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) hS
  have hratio : 0 < m / M.μ - 1 := by
    apply (mul_pos_iff_of_pos_right (Real.exp_pos ((m + M.u0) / M.μ))).mp
    rwa [hm]
  have hmuless : M.μ < m := by
    have := (lt_div_iff₀ hM.mu_pos).mp (show (1 : ℝ) < m / M.μ by linarith)
    simpa using this
  have hmpos : 0 < m := hM.mu_pos.trans hmuless
  have hmne : m ≠ 0 := ne_of_gt hmpos
  have hp0 : 0 < p0 := div_pos hM.mu_pos hmpos
  have hmp0 : m * p0 = M.μ := by dsimp [p0]; field_simp
  have hps : ∀ i, 0 < ps i := fun i => mul_pos hp0 (Real.exp_pos _)
  have hexp : ∀ i, Real.exp ((M.a i - δ i - M.u0 - m) / M.μ) =
      Real.exp ((M.a i - δ i) / M.μ) / Real.exp ((m + M.u0) / M.μ) := by
    intro i
    rw [show (M.a i - δ i - M.u0 - m) / M.μ =
      (M.a i - δ i) / M.μ - (m + M.u0) / M.μ by ring, Real.exp_sub]
  have hpsum : (∑ i ∈ S, ps i) + p0 = 1 := by
    have hsum : (∑ i ∈ S, ps i) = (M.μ / m) *
        ((∑ i ∈ S, Real.exp ((M.a i - δ i) / M.μ)) / Real.exp ((m + M.u0) / M.μ)) := by
      simp only [ps, Model.pstar, hexp, Finset.sum_div, Finset.mul_sum]
    rw [hsum, ← hm]
    dsimp [p0]
    field_simp [hmne, hmu, Real.exp_ne_zero]
    <;> ring
  have hpssum : (∑ i ∈ S, ps i) = 1 - p0 := by linarith
  have hcoeff : ∀ i, M.a i - M.u0 - M.μ * Real.log (ps i) + M.μ * Real.log p0 - δ i = m := by
    intro i
    change M.a i - M.u0 - M.μ * Real.log (p0 * Real.exp ((M.a i - δ i - M.u0 - m) / M.μ)) + M.μ * Real.log p0 - δ i = m
    rw [Real.log_mul (ne_of_gt hp0) (Real.exp_ne_zero _), Real.log_exp]
    field_simp [hmu]
    <;> ring
  have hstar : M.probObjective S δ (ps, p0) = M.lam * (m - M.μ) := by
    calc
      M.probObjective S δ (ps, p0) = ∑ i ∈ S, M.lam * m * ps i := by
        unfold Model.probObjective
        apply Finset.sum_congr rfl
        intro i _
        dsimp only
        rw [hcoeff]
        ring
      _ = M.lam * m * (∑ i ∈ S, ps i) := (Finset.mul_sum ..).symm
      _ = M.lam * (m - M.μ) := by
        rw [hpssum]
        have h := congrArg (fun x : ℝ => M.lam * x) hmp0
        nlinarith
  have hbound : ∀ q ∈ M.choiceDomain S,
      M.probObjective S δ q ≤ M.lam * (m - M.μ) ∧
      (M.probObjective S δ q = M.lam * (m - M.μ) →
        q.2 = p0 ∧ ∀ i ∈ S, q.1 i = ps i) := by
    intro q hq
    rcases hq with ⟨hqpos, hq0, hqnorm⟩
    have hqsum : (∑ i ∈ S, q.1 i) = 1 - q.2 := by linarith
    let z : Fin M.n → ℝ := fun i => ps i * q.2 / (q.1 i * p0)
    let B : Fin M.n → ℝ := fun i => M.lam * ((m - M.μ) * q.1 i + m * ps i * q.2)
    let F : Fin M.n → ℝ := fun i => M.lam * q.1 i *
      (M.a i - M.u0 - M.μ * Real.log (q.1 i) + M.μ * Real.log q.2 - δ i)
    have hzpos : ∀ i ∈ S, 0 < z i := fun i hi =>
      div_pos (mul_pos (hps i) hq0) (mul_pos (hqpos i hi) hp0)
    have hinner : ∀ i ∈ S,
        M.a i - M.u0 - M.μ * Real.log (q.1 i) + M.μ * Real.log q.2 - δ i =
          m + M.μ * Real.log (z i) := by
      intro i hi
      have hlog : Real.log (z i) = Real.log (ps i) + Real.log q.2 -
          (Real.log (q.1 i) + Real.log p0) := by
        dsimp [z]
        rw [Real.log_div (mul_ne_zero (ne_of_gt (hps i)) (ne_of_gt hq0))
          (mul_ne_zero (ne_of_gt (hqpos i hi)) (ne_of_gt hp0)),
          Real.log_mul (ne_of_gt (hps i)) (ne_of_gt hq0),
          Real.log_mul (ne_of_gt (hqpos i hi)) (ne_of_gt hp0)]
      rw [hlog]
      nlinarith [hcoeff i]
    have hzscale : ∀ i ∈ S, M.μ * q.1 i * z i = m * ps i * q.2 := by
      intro i hi
      dsimp [z, p0]
      field_simp [ne_of_gt (hqpos i hi), hmu, hmne]
    have hpoint : ∀ i ∈ S, F i ≤ B i := by
      intro i hi
      have hl := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (hzpos i hi))
        (le_of_lt (mul_pos (mul_pos hM.lam_pos (hqpos i hi)) hM.mu_pos))
      have hs := congrArg (fun x : ℝ => M.lam * x) (hzscale i hi)
      dsimp [F, B]
      rw [hinner i hi]
      nlinarith
    have hsumB : (∑ i ∈ S, B i) = M.lam * (m - M.μ) := by
      calc
        (∑ i ∈ S, B i) = ∑ i ∈ S,
            ((M.lam * (m - M.μ)) * q.1 i + (M.lam * m * q.2) * ps i) := by
          apply Finset.sum_congr rfl
          intro i _
          dsimp [B]
          ring
        _ = (M.lam * (m - M.μ)) * (∑ i ∈ S, q.1 i) +
            (M.lam * m * q.2) * (∑ i ∈ S, ps i) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = M.lam * (m - M.μ) := by
          rw [hqsum, hpssum]
          have h := congrArg (fun x : ℝ => M.lam * q.2 * x) hmp0
          nlinarith
    constructor
    · change (∑ i ∈ S, F i) ≤ _
      rw [← hsumB]
      exact Finset.sum_le_sum hpoint
    · intro heq
      have hz1 : ∀ i ∈ S, z i = 1 := by
        intro i hi
        by_contra hne
        have hl := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (hzpos i hi) hne)
          (mul_pos (mul_pos hM.lam_pos (hqpos i hi)) hM.mu_pos)
        have hs := congrArg (fun x : ℝ => M.lam * x) (hzscale i hi)
        have hlt : F i < B i := by
          dsimp [F, B]
          rw [hinner i hi]
          nlinarith
        have ht := Finset.sum_lt_sum hpoint ⟨i, hi, hlt⟩
        change M.probObjective S δ q < ∑ i ∈ S, B i at ht
        rw [hsumB, heq] at ht
        exact (lt_irrefl _ ht)
      have hcross : ∀ i ∈ S, q.1 i * p0 = ps i * q.2 := by
        intro i hi
        have hz := hz1 i hi
        dsimp [z] at hz
        exact ((div_eq_one_iff_eq (mul_ne_zero (ne_of_gt (hqpos i hi)) (ne_of_gt hp0))).mp hz).symm
      have hcrosssum := Finset.sum_congr rfl hcross
      rw [← Finset.sum_mul, ← Finset.sum_mul, hqsum, hpssum] at hcrosssum
      have hq0eq : q.2 = p0 := by nlinarith
      refine ⟨hq0eq, ?_⟩
      intro i hi
      have h := hcross i hi
      rw [hq0eq] at h
      exact mul_right_cancel₀ (ne_of_gt hp0) h
  refine ⟨⟨fun i _ => hps i, hp0, hpsum⟩, ?_, ?_⟩
  · intro q hq
    rw [hstar]
    exact (hbound q hq).1
  · intro q hq heq
    exact (hbound q hq).2 (heq.trans hstar)
