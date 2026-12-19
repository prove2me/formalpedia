-- Prove2me | solution 1 for ChoresWMMS.claim_13_share_split
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:47:02.521372+00:00
-- url     : https://prove2.me/submissions/dfefbf1d-395f-4823-9068-e36a076a42fc

import Theorems.hex_37.hex_6f.Thm_ChoresWMMS_thm4_instance_counts

open ChoresWMMS Finset

theorem solution (k : ℕ) (X : FractionalAllocation (T4Agent k) (T4Item k)) (p : ℕ)
    (hp : 2 ≤ p) (hpk : p ≤ k)
    (hz : ∀ a e, T4.isM2 p e = true → T4.agentGroup a ≠ p - 1 → T4.agentGroup a ≠ p →
      X.f a e = 0) :
    ∑ a ∈ univ.filter (fun a : T4Agent k => T4.agentGroup a = p),
        ∑ e ∈ univ.filter (fun e : T4Item k => T4.isM2 p e = true), X.f a e =
      (1 - betaShare k X (p - 1)) * ((2 : ℝ) ^ k) ^ (p - 1) := by
  set E := univ.filter (fun e : T4Item k => T4.isM2 p e = true) with hE
  set N : ℝ := ((2 : ℝ) ^ k) ^ (p - 1) with hN
  have hNpos : 0 < N := by positivity
  have hcard : (E.card : ℝ) = N := by
    have := ((thm4_instance_counts k (by omega)).2.2.1 p hp hpk).2
    rw [hE, this, hN]; push_cast; ring
  -- pointwise split of the column sum
  have hcol : ∀ e ∈ E,
      ∑ a ∈ univ.filter (fun a : T4Agent k => T4.agentGroup a = p), X.f a e =
        1 - ∑ a ∈ univ.filter (fun a : T4Agent k => T4.agentGroup a = p - 1), X.f a e := by
    intro e he
    have he' : T4.isM2 p e = true := (mem_filter.mp he).2
    have hsplit : ∀ a, X.f a e =
        (if T4.agentGroup a = p - 1 then X.f a e else 0) +
          (if T4.agentGroup a = p then X.f a e else 0) := by
      intro a
      by_cases h1 : T4.agentGroup a = p - 1
      · have h2 : T4.agentGroup a ≠ p := by omega
        rw [if_pos h1, if_neg h2, add_zero]
      · by_cases h2 : T4.agentGroup a = p
        · rw [if_neg h1, if_pos h2, zero_add]
        · simp [h1, h2, hz a e he' h1 h2]
    have h1 := X.sum_one e
    rw [Finset.sum_congr rfl (fun a _ => hsplit a), Finset.sum_add_distrib,
      ← Finset.sum_filter, ← Finset.sum_filter] at h1
    linarith
  have hbeta : betaShare k X (p - 1) * N =
      ∑ a ∈ univ.filter (fun a : T4Agent k => T4.agentGroup a = p - 1), ∑ e ∈ E, X.f a e := by
    unfold betaShare
    have hp1 : p - 1 + 1 = p := by omega
    rw [hp1, hE, ← hN, div_mul_cancel₀ _ hNpos.ne']
  rw [Finset.sum_comm, Finset.sum_congr rfl hcol, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, mul_one, hcard, Finset.sum_comm, ← hbeta]
  ring
