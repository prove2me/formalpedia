-- Prove2me | solution 1 for SampleMechDesign.Supplement.theorem_D_2_false
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:33:33.133483+00:00
-- url     : https://prove2.me/submissions/21b3bebf-99e2-4d44-8114-97a0a3d9ecfe

import Mathlib
import Definitions.hex_17.hex_c0.Def_SampleMechDesign_Supplement_amaProfit
import Definitions.hex_e6.hex_73.Def_SampleMechDesign_Supplement_boostedAllocs

open MeasureTheory

open SampleMechDesign
open SampleMechDesign.Supplement

/-- **Theorem D.2 is false as printed.** Balcan, Sandholm, Vitercik, arXiv:1705.00243v6, p.46:
"Let M be the class of AMAs and let w be a weight function that maps sets of allocations Q to
[0, 1] such that ∑ w(Q) ≤ 1. With probability 1 − δ over S ∼ D^N, for any M ∈ M,
|profit_S(M) − profit_D(M)| ≤ 360U √(nm(n + |Q_M|) log(4n)/N) + 4U √((2/N) ln(4/(δ·w(Q_M))))",
with `U` the maximum profit of any mechanism of the class over the support of `D`.

The statement below refutes it with one buyer and one item (`n = m = 1`): there are a nonnegative
cost function `c`, a distribution `D` with finite support `s` of normalized, nonnegative, monotone
valuations, a weight function `wt` with `∑ wt ≤ 1`, `δ ∈ (0, 1)` and `N ≥ 1` such that, for every
tie-breaking rule, the maximum profit `U` of the AMAs over `s` exists and the event "some AMA `M`
with `wt(Q_M) > 0` deviates by more than the printed bound" has probability greater than `δ`.

**Formalization Note.** The failure is the one of the published goal's correction C2: the class
of AMAs has profits below `0` (a payment `(λ(Q^{-1}) − λ(Q*))/w` can be negative, and the cost is
subtracted), so the maximum profit `U` does not bound the range. Witness: `c` is `10` on the
allocation giving the item and `0` otherwise; `D` is uniform on `v(item) = 0` and `v(item) = 1`;
every AMA then has profit `≤ 0` on `s`, so `U = 0` and the bound is `0`, while the AMA with
`w = 20`, `λ = 0` (`Q_M = ∅`) has profit `0` and `−9.5`; `wt(∅) = 1`, `δ = 1/2`, `N = 1`. Under
the published goal's reading (profits in `[0, U]` for every mechanism of the class on the support)
the theorem would be vacuous instead: for every valuation vector some AMA has negative profit. -/
theorem solution :
    ∃ (c : Bundles 1 1 → ℝ) (D : ProbabilityMeasure (BVal 1 1)) (s : Finset (BVal 1 1))
      (wt : Finset (Alloc 1 1) → ℝ) (δ : ℝ) (N : ℕ),
      (∀ b, 0 ≤ c b) ∧ (D : Measure (BVal 1 1)) (↑s)ᶜ = 0 ∧
      (∀ v ∈ s, 0 < (D : Measure (BVal 1 1)) {v}) ∧
      (∀ v ∈ s, ∀ j, v j ∅ = 0 ∧ ∀ q q', q ⊆ q' → 0 ≤ v j q ∧ v j q ≤ v j q') ∧
      (∀ Q, 0 ≤ wt Q ∧ wt Q ≤ 1) ∧ ∑ Q, wt Q ≤ 1 ∧ 0 < δ ∧ δ < 1 ∧ 1 ≤ N ∧
      ∀ tb : BVal 1 1 → Finset (Alloc 1 1) → Alloc 1 1, IsChoice tb → ∃ U : ℝ,
        IsGreatest {x | ∃ (w : Fin 1 → ℝ) (lam : Alloc 1 1 → ℝ), IsAMAParam w lam ∧
          ∃ v ∈ s, x = amaProfit c tb w lam v} U ∧
        ENNReal.ofReal δ < Measure.pi (fun _ : Fin N => (D : Measure (BVal 1 1)))
          {S : Fin N → BVal 1 1 | ∃ (w : Fin 1 → ℝ) (lam : Alloc 1 1 → ℝ), IsAMAParam w lam ∧
            0 < wt (boostedAllocs lam) ∧
            360 * U * √((1 : ℝ) * 1 * (1 + (boostedAllocs lam).card) * Real.log (4 * 1) / N) +
                4 * U * √(2 / (N : ℝ) * Real.log (4 / (δ * wt (boostedAllocs lam)))) <
              |(1 / (N : ℝ)) * ∑ i, amaProfit c tb w lam (S i) -
                ∫ v, amaProfit c tb w lam v ∂(D : Measure (BVal 1 1))|} := by
                  classical
                  obtain ⟨c, hc⟩ : ∃ c : Bundles 1 1 → ℝ, ∀ b, c b = if b 0 = ∅ then 0 else 10 :=
                    ⟨_, fun _ => rfl⟩
                  obtain ⟨Q0, hQ0⟩ : ∃ Q0 : Alloc 1 1, Q0 = fun _ => none := ⟨_, rfl⟩
                  obtain ⟨Q1, hQ1⟩ : ∃ Q1 : Alloc 1 1, Q1 = fun _ => some 0 := ⟨_, rfl⟩
                  have hQ : ∀ Q : Alloc 1 1, Q = Q0 ∨ Q = Q1 := by
                    intro Q
                    rcases h : Q 0 with _ | j
                    · left; funext i; fin_cases i; simp [hQ0, h]
                    · right; funext i; fin_cases i; simp [hQ1, h, Fin.fin_one_eq_zero j]
                  have hb0 : Q0.bundle 0 = ∅ := by simp [Alloc.bundle, hQ0]
                  have hb1 : Q1.bundle 0 = {0} := by ext i; fin_cases i; simp [Alloc.bundle, hQ1]
                  have hc0 : c Q0.bundles = 0 := by rw [hc]; simp [Alloc.bundles, hb0]
                  have hc1 : c Q1.bundles = 10 := by rw [hc]; simp [Alloc.bundles, hb1]
                  have hscore : ∀ w lam v Q, amaScore c w lam v Q = w 0 * v 0 (Q.bundle 0) + lam Q - c Q.bundles := by
                    intro w lam v Q; simp [amaScore]
                  have hfilt : (Finset.univ.filter fun Q : Alloc 1 1 => Q.bundle 0 = ∅) = {Q0} := by
                    ext Q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                    constructor
                    · intro h; rcases hQ Q with rfl | rfl
                      · rfl
                      · rw [hb1] at h; simp at h
                    · rintro rfl; exact hb0
                  have hprofit : ∀ tb w lam v, amaProfit c tb w lam v = (1 / w 0) * (lam Q0 -
                      (lam (amaAllocation c tb w lam v) - c (amaAllocation c tb w lam v).bundles)) -
                      c (amaAllocation c tb w lam v).bundles := by
                    intro tb w lam v
                    have hW : amaWelfareWithout c 0 w lam v = lam Q0 := by
                      unfold amaWelfareWithout
                      rw [Finset.sup'_congr (nonempty_without 0) hfilt (fun _ _ => rfl), Finset.sup'_singleton]
                      simp [amaScoreWithout, hc0]
                    simp [amaProfit, amaPayment, hW, amaScoreWithout]
                  have hmem : ∀ tb : BVal 1 1 → Finset (Alloc 1 1) → Alloc 1 1, IsChoice tb → ∀ w lam v,
                      ∀ Q', amaScore c w lam v Q' ≤ amaScore c w lam v (amaAllocation c tb w lam v) := by
                    intro tb htb w lam v
                    have hn : (amaArgmax c w lam v).Nonempty := by
                      obtain ⟨Q, -, hQm⟩ := Finset.exists_max_image Finset.univ (amaScore c w lam v)
                        Finset.univ_nonempty
                      exact ⟨Q, by simpa [amaArgmax] using fun Q' => hQm Q' (Finset.mem_univ _)⟩
                    have := htb v _ hn
                    unfold amaAllocation
                    exact (Finset.mem_filter.mp this).2
                  have hcase : ∀ tb : BVal 1 1 → Finset (Alloc 1 1) → Alloc 1 1, IsChoice tb → ∀ w lam,
                      ∀ v : BVal 1 1, v 0 ∅ = 0 →
                      (amaProfit c tb w lam v = 0 ∧ w 0 * v 0 {0} + lam Q1 - 10 ≤ lam Q0) ∨
                      (amaProfit c tb w lam v = (1 / w 0) * (lam Q0 - lam Q1 + 10) - 10 ∧
                        lam Q0 ≤ w 0 * v 0 {0} + lam Q1 - 10) := by
                    intro tb htb w lam v hv
                    have hm := hmem tb htb w lam v
                    have hp := hprofit tb w lam v
                    rcases hQ (amaAllocation c tb w lam v) with h | h
                    · left
                      rw [h, hc0] at hp
                      have h1 := hm Q1
                      rw [h, hscore, hscore, hb0, hb1, hc0, hc1, hv] at h1
                      constructor
                      · rw [hp]; ring
                      · linarith
                    · right
                      rw [h, hc1] at hp
                      have h1 := hm Q0
                      rw [h, hscore, hscore, hb0, hb1, hc0, hc1, hv] at h1
                      constructor
                      · rw [hp]; ring
                      · linarith
                  have hle0 : ∀ tb : BVal 1 1 → Finset (Alloc 1 1) → Alloc 1 1, IsChoice tb → ∀ w lam,
                      IsAMAParam w lam → ∀ v : BVal 1 1, v 0 ∅ = 0 → v 0 {0} ≤ 1 →
                      amaProfit c tb w lam v ≤ 0 := by
                    intro tb htb w lam hp v hv hv1
                    have hw := hp.1 0
                    rcases hcase tb htb w lam v hv with ⟨h, -⟩ | ⟨h, h2⟩
                    · rw [h]
                    · rw [h]
                      have : 1 / w 0 * (lam Q0 - lam Q1 + 10) ≤ 1 / w 0 * (w 0 * v 0 {0}) :=
                        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
                      have h3 : 1 / w 0 * (w 0 * v 0 {0}) = v 0 {0} := by field_simp
                      linarith
                  obtain ⟨v0, hv0⟩ : ∃ v0 : BVal 1 1, v0 = fun _ _ => 0 := ⟨_, rfl⟩
                  obtain ⟨v1, hv1⟩ : ∃ v1 : BVal 1 1, v1 = fun _ q => (q.card : ℝ) := ⟨_, rfl⟩
                  have hne : v0 ≠ v1 := by
                    intro h; have := congrFun (congrFun h 0) {0}; simp [hv0, hv1] at this
                  obtain ⟨μ, hμ⟩ : ∃ μ : Measure (BVal 1 1), μ = (1/2 : ENNReal) • Measure.dirac v0 +
                      (1/2 : ENNReal) • Measure.dirac v1 := ⟨_, rfl⟩
                  have hμv0 : μ {v0} = 1/2 := by
                    simp [hμ, Set.indicator, hne.symm]
                  have hμv1 : μ {v1} = 1/2 := by
                    simp [hμ, Set.indicator, hne]
                  have hprob : IsProbabilityMeasure μ := ⟨by simp [hμ]; simpa using ENNReal.add_halves 1⟩
                  obtain ⟨D, hD⟩ : ∃ D : ProbabilityMeasure (BVal 1 1), (D : Measure (BVal 1 1)) = μ :=
                    ⟨⟨μ, hprob⟩, rfl⟩
                  have hpi : ∀ v, Measure.pi (fun _ : Fin 1 => (D : Measure (BVal 1 1))) {S | S 0 = v} =
                      μ {v} := by
                    intro v
                    have : {S : Fin 1 → BVal 1 1 | S 0 = v} = Set.univ.pi (fun _ => {v}) := by
                      ext S; simp [Set.mem_pi, Fin.forall_fin_one]
                    rw [this, Measure.pi_pi]; simp [hD]
                  have hlt : ENNReal.ofReal (1/4) < 1/2 := by
                    rw [ENNReal.ofReal_lt_iff_lt_toReal (by norm_num) (by simp)]; norm_num
                  refine ⟨c, D, {v0, v1}, fun Q => if Q = ∅ then 1 else 0, 1/4, 1, ?_, ?_, ?_, ?_, ?_, ?_,
                    by norm_num, by norm_num, le_rfl, ?_⟩
                  · intro b; rw [hc]; split_ifs <;> norm_num
                  · rw [hD, hμ]; simp [Set.indicator]
                  · intro v hv; rw [hD]; simp at hv; rcases hv with rfl | rfl <;> simp [hμv0, hμv1]
                  · intro v hv j; fin_cases j; simp at hv; rcases hv with rfl | rfl
                    · simp [hv0]
                    · rw [hv1]; dsimp only
                      exact ⟨by simp, fun q q' h => ⟨Nat.cast_nonneg _, by exact_mod_cast Finset.card_le_card h⟩⟩
                  · intro Q; dsimp only; split_ifs <;> norm_num
                  · simp [Finset.sum_ite_eq']
                  · intro tb htb
                    have hf0 : amaProfit c tb (fun _ => 20) (fun _ => 0) v0 = 0 := by
                      rcases hcase tb htb (fun _ => 20) (fun _ => 0) v0 (by simp [hv0]) with ⟨h, -⟩ | ⟨-, h⟩
                      · exact h
                      · simp [hv0] at h; norm_num at h
                    have hf1 : amaProfit c tb (fun _ => 20) (fun _ => 0) v1 = -19/2 := by
                      rcases hcase tb htb (fun _ => 20) (fun _ => 0) v1 (by simp [hv1]) with ⟨-, h⟩ | ⟨h, -⟩
                      · simp [hv1] at h; norm_num at h
                      · rw [h]; norm_num
                    refine ⟨0, ⟨?_, ?_⟩, ?_⟩
                    · refine ⟨fun _ => 1, fun _ => 0, ⟨fun _ => one_pos, fun _ => le_rfl⟩, v0, by simp, ?_⟩
                      rcases hcase tb htb (fun _ => 1) (fun _ => 0) v0 (by simp [hv0]) with ⟨h, -⟩ | ⟨-, h⟩
                      · exact h.symm
                      · simp [hv0] at h; norm_num at h
                    · rintro x ⟨w, lam, hp, v, hv, rfl⟩
                      simp at hv; rcases hv with rfl | rfl
                      · exact hle0 tb htb w lam hp _ (by simp [hv0]) (by simp [hv0])
                      · exact hle0 tb htb w lam hp _ (by simp [hv1]) (by simp [hv1])
                    · obtain ⟨v, hvμ, hvpos⟩ : ∃ v, μ {v} = 1/2 ∧ 0 < |amaProfit c tb (fun _ => 20) (fun _ => 0) v -
                          ∫ x, amaProfit c tb (fun _ => 20) (fun _ => 0) x ∂(D : Measure (BVal 1 1))| := by
                        by_cases hI : ∫ x, amaProfit c tb (fun _ => 20) (fun _ => 0) x ∂(D : Measure (BVal 1 1)) = 0
                        · exact ⟨v1, hμv1, by rw [hI, hf1]; norm_num⟩
                        · exact ⟨v0, hμv0, by rw [hf0]; simpa using hI⟩
                      refine lt_of_lt_of_le hlt ?_
                      rw [← hvμ, ← hpi v]
                      apply measure_mono
                      intro S hS
                      simp only [Set.mem_ofPred_eq] at hS ⊢
                      have hB : boostedAllocs (fun _ : Alloc 1 1 => (0 : ℝ)) = ∅ := by simp [boostedAllocs]
                      refine ⟨fun _ => 20, fun _ => 0, ⟨fun _ => by norm_num, fun _ => le_rfl⟩, ?_, ?_⟩
                      · rw [hB]; simp
                      · simpa [hS] using hvpos
