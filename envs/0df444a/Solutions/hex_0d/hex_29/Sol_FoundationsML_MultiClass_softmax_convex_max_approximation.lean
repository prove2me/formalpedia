-- Prove2me | solution 1 for FoundationsML.MultiClass.softmax_convex_max_approximation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:09:23.298598+00:00
-- url     : https://prove2.me/submissions/15fcddca-2f2d-41bb-8f42-925608a7ebe5

import Mathlib

theorem solution {k : ℕ} (hk : 0 < k) :
    ConvexOn ℝ Set.univ (fun x : Fin k → ℝ => Real.log (∑ j, Real.exp (x j))) ∧
    ∀ x : Fin k → ℝ,
      Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩) x ≤ Real.log (∑ j, Real.exp (x j)) ∧
      Real.log (∑ j, Real.exp (x j)) ≤
        Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩) x + Real.log k := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := Finset.univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩
  have hpos : ∀ x : Fin k → ℝ, 0 < ∑ j, Real.exp (x j) :=
    fun x => Finset.sum_pos (fun j _ => Real.exp_pos _) hne
  refine ⟨⟨convex_univ, fun a _ b _ s t hs ht hst => ?_⟩, fun x => ⟨?_, ?_⟩⟩
  · set α := Real.log (∑ j, Real.exp (a j))
    set β := Real.log (∑ j, Real.exp (b j))
    have hA : ∑ j, Real.exp (a j - α) = 1 := by
      simp only [Real.exp_sub, ← Finset.sum_div, α, Real.exp_log (hpos a)]
      exact div_self (hpos a).ne'
    have hB : ∑ j, Real.exp (b j - β) = 1 := by
      simp only [Real.exp_sub, ← Finset.sum_div, β, Real.exp_log (hpos b)]
      exact div_self (hpos b).ne'
    have key : ∑ j, Real.exp ((s • a + t • b) j) ≤ Real.exp (s * α + t * β) := by
      have h1 : ∀ j, Real.exp ((s • a + t • b) j) =
          Real.exp (s * α + t * β) * Real.exp (s * (a j - α) + t * (b j - β)) := by
        intro j
        rw [← Real.exp_add]
        congr 1
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      simp only [h1, ← Finset.mul_sum]
      have h2 : ∑ j, Real.exp (s * (a j - α) + t * (b j - β)) ≤
          ∑ j, (s * Real.exp (a j - α) + t * Real.exp (b j - β)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have := convexOn_exp.2 (Set.mem_univ (a j - α)) (Set.mem_univ (b j - β)) hs ht hst
        simpa [smul_eq_mul] using this
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hA, hB] at h2
      calc Real.exp (s * α + t * β) * ∑ j, Real.exp (s * (a j - α) + t * (b j - β))
          ≤ Real.exp (s * α + t * β) * (s * 1 + t * 1) :=
            mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ = Real.exp (s * α + t * β) := by rw [mul_one, mul_one, hst, mul_one]
    simp only [smul_eq_mul]
    rw [Real.log_le_iff_le_exp (hpos _)]
    exact key
  · obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_sup' hne x
    rw [hl, Real.le_log_iff_exp_le (hpos x)]
    exact Finset.single_le_sum (f := fun j => Real.exp (x j)) (fun j _ => (Real.exp_pos _).le)
      (Finset.mem_univ l)
  · set M := Finset.univ.sup' hne x
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    rw [Real.log_le_iff_le_exp (hpos x), Real.exp_add, Real.exp_log hk']
    calc ∑ j, Real.exp (x j) ≤ ∑ _j : Fin k, Real.exp M :=
          Finset.sum_le_sum fun j _ => Real.exp_le_exp.2 (Finset.le_sup' x (Finset.mem_univ j))
      _ = Real.exp M * k := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
