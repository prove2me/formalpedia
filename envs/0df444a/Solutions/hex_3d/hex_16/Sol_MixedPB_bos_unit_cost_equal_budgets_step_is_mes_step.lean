-- Prove2me | solution 1 for MixedPB.bos_unit_cost_equal_budgets_step_is_mes_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:58:43.988647+00:00
-- url     : https://prove2.me/submissions/4d5b3d18-5ba9-44bb-b4c0-b7fa4e63a40f

import Theorems.hex_88.hex_24.Thm_MixedPB_bos_ratio_lower_bound_by_supporter_money

set_option autoImplicit false

namespace MixedPB
namespace BOSUnitMES

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

/-- With unit costs and equal budgets `β ≥ 1/k`, a project with `k` supporters is
`(1, 1/k)`-affordable. -/
lemma cert (I : Instance n P) (β : ℝ) (hunit : ∀ r, I.cost r = 1) (q : P)
    (hk : 0 < ((supporters I q).card : ℝ))
    (hfund : 1 ≤ ((supporters I q).card : ℝ) * β) :
    BOSAffordable I (fun _ => β) q 1 (1 / (supporters I q).card) := by
  refine ⟨one_pos, le_rfl, by positivity, ?_⟩
  rw [hunit q]
  have hle : 1 / ((supporters I q).card : ℝ) ≤ β := by rw [div_le_iff₀ hk]; linarith
  have : ∀ i ∈ supporters I q,
      min β (1 * (1 / ((supporters I q).card : ℝ)) * 1) = 1 / (supporters I q).card := by
    intro i _; rw [one_mul, mul_one]; exact min_eq_right hle
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
  field_simp

lemma card_pos_of_fund (I : Instance n P) (β : ℝ) (hβ : 0 < β) (q : P)
    (hfund : 1 ≤ ((supporters I q).card : ℝ) * β) : 0 < ((supporters I q).card : ℝ) := by
  by_contra h; push Not at h
  have : ((supporters I q).card : ℝ) * β ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hβ.le
  linarith

end BOSUnitMES
end MixedPB

open MixedPB MixedPB.BOSUnitMES in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (S : Finset P) (β : ℝ) (hβ : 0 < β)
    (hunit : ∀ r, I.cost r = 1) (p q : P) (α ρ : ℝ)
    (hq : AffordableAt I B S q) (hqfund : 1 ≤ ((supporters I q).card : ℝ) * β)
    (hp : AffordableAt I B S p)
    (hbos : BOSAffordable I (fun _ => β) p α ρ)
    (hmin : ∀ r α' ρ', AffordableAt I B S r → BOSAffordable I (fun _ => β) r α' ρ' →
      ρ / α ≤ ρ' / α') :
    1 ≤ ((supporters I p).card : ℝ) * β ∧ α = 1 ∧ ρ = 1 / (supporters I p).card := by
  set kp : ℝ := ((supporters I p).card : ℝ) with hkp
  have hkq0 := card_pos_of_fund I β hβ q hqfund
  have hupβ : ρ / α ≤ β := by
    have h := hmin q 1 _ hq (cert I β hunit q hkq0 hqfund)
    rw [div_one] at h
    exact le_trans h (by rw [div_le_iff₀ hkq0]; linarith)
  obtain ⟨hpos, -, hlb⟩ := bos_ratio_lower_bound_by_supporter_money I _ p α ρ hbos
  obtain ⟨hα0, hα1, hρ0, heq⟩ := hbos
  have hsum : ∑ i ∈ supporters I p, (fun _ => β) i = kp * β := by
    simp [Finset.sum_const, nsmul_eq_mul, hkp]
  rw [hsum] at hpos hlb
  rw [hunit p, div_one, ← hkp] at hlb
  have hkp0 : 0 < kp := by
    by_contra h; push Not at h
    have : kp * β ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hβ.le
    linarith
  -- p is MES-affordable
  have hpf : 1 ≤ kp * β := by
    by_contra h; push Not at h
    rw [min_eq_right h.le] at hlb
    have h1 : β < 1 / (kp * (kp * β)) := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith [mul_pos hkp0 hβ]
    linarith
  -- p's own equal-shares certificate bounds the ratio by 1/kp
  have hup : ρ / α ≤ 1 / kp := by
    have h := hmin p 1 _ hp (cert I β hunit p hkp0 hpf)
    rwa [div_one] at h
  -- the payment identity forces ρ ≥ 1/kp
  have heq' : α = ∑ i ∈ supporters I p, min β (α * ρ) := by
    rw [hunit p] at heq; simpa using heq
  have hsle : α ≤ kp * (α * ρ) := by
    calc α = ∑ i ∈ supporters I p, min β (α * ρ) := heq'
      _ ≤ ∑ i ∈ supporters I p, α * ρ := Finset.sum_le_sum fun i _ => min_le_right _ _
      _ = kp * (α * ρ) := by rw [Finset.sum_const, nsmul_eq_mul, ← hkp]
  have hρlb : 1 / kp ≤ ρ := by
    rw [div_le_iff₀ hkp0]; nlinarith
  have hρα : ρ ≤ ρ / α := by
    rw [le_div_iff₀ hα0]; nlinarith
  have hρ : ρ = 1 / kp := by linarith
  have hρpos : 0 < ρ := lt_of_lt_of_le (one_div_pos.mpr hkp0) hρlb
  refine ⟨hpf, ?_, hρ⟩
  have h1 : ρ / α = ρ := by linarith
  field_simp at h1
  nlinarith
