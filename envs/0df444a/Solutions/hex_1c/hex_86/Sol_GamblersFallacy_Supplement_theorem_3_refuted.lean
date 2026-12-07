-- Prove2me | solution 1 for GamblersFallacy.Supplement.theorem_3_refuted
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:34:10.713535+00:00
-- url     : https://prove2.me/submissions/a59ded5f-1eba-4b26-bae0-689dd33905e5

import Mathlib
import Definitions.hex_36.hex_65.Def_GamblersFallacy_Supplement_RenewalLaw
import Definitions.hex_1b.hex_2c.Def_GamblersFallacy_Supplement_DelayPolicy

open GamblersFallacy
open GamblersFallacy.Supplement

/-- **Theorem 3 (corrected: refuted, `W*(2) = 1 < W* = 3`) — the finite-horizon optimal delay can be shorter than the long-run
one.**
S. Bi, L. He, C.-P. Teo, *Taming the Long Tail: The Gambler's Fallacy in Intermittent Demand
Management*, MSOM (2023), doi:10.1287/msom.2023.1217, Theorem 3, p.16: "W*(n) ≥ W* for all n",
where (p.16) "W*(n) denote[s] the optimal delay for an n-period problem, and W* the optimal delay
policy for a long run average cycle cost model".

The statement is false. Part 1 is its negation for every choice of minimizers: there are an
inter-arrival law with every `p_j > 0`, costs `b, h > 0`, a horizon `n ≥ 1`, a minimizer `W_n` of
the finite-horizon cost per cycle and a minimizer `W` of the long-run cost per cycle with
`W > W_n`. Part 2 gives the instance: `J = 4`, `p = (3/11, 4/11, 1/22, 7/22)`, `b = 8`, `h = 7`,
`n = 2`. There the finite-horizon cost has the unique minimizer `W*(2) = 1` and the long-run
cost the unique minimizer `W* = 3`. Part 2 also shows that the refutation does not depend on how
`C_tail` is read: with `C_tail` charged only on a closed last cycle (the reading in the proof of
Proposition 3, `finiteHorizonCostClosed`, values `28/11, 168/121` and `520/121` for `W ≥ 2`), the
unique finite-horizon minimizer is again `1`.

**Formalization Note.** Delays range over `W ∈ ℕ` (`W = 0` is immediate replenishment). The
finite-horizon cost is the paper's definition on p.15 (`finiteHorizonCost`), the long-run cost is
`b Σ_{j≤W} p_j + h p_{W+2} + 2h p_{W+3} + ⋯` (`longRunCost`). -/
theorem solution :
    (¬ ∀ L : InterArrivalLaw, (∀ j ∈ Finset.Icc 1 L.J, 0 < L.p j) →
        ∀ b h : ℝ, 0 < b → 0 < h → ∀ n : ℕ, 1 ≤ n → ∀ Wn W : ℕ,
          (∀ V : ℕ, finiteHorizonCost L b h n Wn ≤ finiteHorizonCost L b h n V) →
          (∀ V : ℕ, longRunCost L b h W ≤ longRunCost L b h V) → W ≤ Wn) ∧
    (∃ L : InterArrivalLaw, L.J = 4 ∧ L.p 1 = 3 / 11 ∧ L.p 2 = 4 / 11 ∧ L.p 3 = 1 / 22 ∧
      L.p 4 = 7 / 22 ∧
      (∀ V : ℕ, V ≠ 1 → finiteHorizonCost L 8 7 2 1 < finiteHorizonCost L 8 7 2 V) ∧
      (∀ V : ℕ, V ≠ 3 → longRunCost L 8 7 3 < longRunCost L 8 7 V) ∧
      (∀ V : ℕ, V ≠ 1 →
        finiteHorizonCostClosed L 8 7 2 1 < finiteHorizonCostClosed L 8 7 2 V)) := by
          have sum_fin_succ_bool : ∀ {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ),
              ∑ ω, f ω = ∑ b : Bool, ∑ ω : Fin n → Bool, f (Fin.cons b ω) := by
            intro n f
            rw [← Fintype.sum_prod_type']
            exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Bool) _ _ (fun _ => rfl)).symm
          have sum_fin_zero_bool : ∀ (f : (Fin 0 → Bool) → ℝ), ∑ ω, f ω = f Fin.elim0 := by
            intro f; rw [Fintype.sum_unique]; congr 1
          have icc12 : Finset.Icc 1 2 = {1, 2} := by decide
          have range2 : Finset.range 2 = {0, 1} := by decide
          have fin0 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
          have fin1 : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
          have hex : ∃ L : InterArrivalLaw, L.J = 4 ∧ L.p = fun j => if j = 1 then (3:ℝ) / 11 else
              if j = 2 then 4 / 11 else if j = 3 then 1 / 22 else if j = 4 then 7 / 22 else 0 := by
            refine ⟨⟨4, fun j => if j = 1 then (3:ℝ) / 11 else
              if j = 2 then 4 / 11 else if j = 3 then 1 / 22 else if j = 4 then 7 / 22 else 0, ?_, ?_, ?_⟩,
              rfl, rfl⟩
            · intro j; split_ifs <;> norm_num
            · intro j hj
              simp only [Finset.mem_Icc, not_and_or, not_le] at hj
              split_ifs with h1 h2 h3 h4 <;> first | rfl | (exfalso; omega)
            · simp [Finset.sum_Icc_succ_top]; norm_num
          obtain ⟨L, hJ, hp⟩ := hex
          have t0 : L.tail 0 = 1 := by
            simp [InterArrivalLaw.tail, hJ, hp, Finset.sum_Ioc_succ_top]; norm_num
          have t1 : L.tail 1 = 8 / 11 := by
            simp [InterArrivalLaw.tail, hJ, hp, Finset.sum_Ioc_succ_top]; norm_num
          have t2 : L.tail 2 = 4 / 11 := by
            simp [InterArrivalLaw.tail, hJ, hp, Finset.sum_Ioc_succ_top]; norm_num
          have hF : ∀ V : ℕ, finiteHorizonCost L 8 7 2 V =
              9 / 121 * delayCycleCost 8 7 V 1 + 3 / 11 * (8 / 11) * ((delayCycleCost 8 7 V 1 + 7 * ((1 - V : ℕ) : ℝ)) / 2) +
              (4 / 11 * delayCycleCost 8 7 V 2 + 4 / 11 * (7 * ((2 - V : ℕ) : ℝ))) := by
            intro V
            simp only [finiteHorizonCost, sum_fin_succ_bool, sum_fin_zero_bool, Fintype.sum_bool]
            simp (config := {decide := true}) only [InterArrivalLaw.renewalWeight, prevArrival,
              lastArrival, arrival, Nat.findGreatest_succ, Nat.findGreatest_zero, icc12, range2,
              Finset.filter_insert, Finset.filter_singleton, Fin.cons_zero, Fin.cons_succ, fin0, fin1,
              Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty, Finset.sum_insert,
              Finset.sum_singleton, Finset.sum_empty, Finset.card_insert_of_notMem, Finset.card_singleton,
              Finset.card_empty, Finset.mem_singleton, t0, t1, t2,
              if_true, if_false, ite_true, ite_false, Bool.false_eq_true, dite_true,
              dite_false]
            simp only [hp, t0, t1, t2]
            norm_num
            try simp only [t0, t1, t2]
            try ring
          have hC : ∀ V : ℕ, finiteHorizonCostClosed L 8 7 2 V =
              9 / 121 * delayCycleCost 8 7 V 1 + 3 / 11 * (8 / 11) * (delayCycleCost 8 7 V 1 / 2) +
              4 / 11 * delayCycleCost 8 7 V 2 := by
            intro V
            simp only [finiteHorizonCostClosed, sum_fin_succ_bool, sum_fin_zero_bool, Fintype.sum_bool]
            simp (config := {decide := true}) only [InterArrivalLaw.renewalWeight, prevArrival,
              lastArrival, arrival, Nat.findGreatest_succ, Nat.findGreatest_zero, icc12, range2,
              Finset.filter_insert, Finset.filter_singleton, Fin.cons_zero, Fin.cons_succ, fin0, fin1,
              Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty, Finset.sum_insert,
              Finset.sum_singleton, Finset.sum_empty, Finset.card_insert_of_notMem, Finset.card_singleton,
              Finset.card_empty, Finset.mem_singleton, t0, t1, t2,
              if_true, if_false, ite_true, ite_false, Bool.false_eq_true, dite_true,
              dite_false]
            simp only [hp, t0, t1, t2]
            norm_num
            try simp only [t0, t1, t2]
            try ring
          have hR : ∀ V : ℕ, longRunCost L 8 7 V =
              3 / 11 * delayCycleCost 8 7 V 1 + 4 / 11 * delayCycleCost 8 7 V 2 +
              1 / 22 * delayCycleCost 8 7 V 3 + 7 / 22 * delayCycleCost 8 7 V 4 := by
            intro V
            simp [longRunCost, hJ, hp, Finset.sum_Icc_succ_top]
          have F1 : ∀ V : ℕ, V ≠ 1 → finiteHorizonCost L 8 7 2 1 < finiteHorizonCost L 8 7 2 V := by
            intro V hV
            rw [hF, hF]
            rcases Nat.lt_or_ge V 2 with h | h
            · obtain rfl : V = 0 := by omega
              simp [delayCycleCost] <;> norm_num
            · have e1 : delayCycleCost 8 7 V 1 = 8 := by simp [delayCycleCost]; omega
              have e2 : delayCycleCost 8 7 V 2 = 8 := by simp [delayCycleCost]; omega
              have e3 : (1 - V : ℕ) = 0 := by omega
              have e4 : (2 - V : ℕ) = 0 := by omega
              rw [e1, e2, e3, e4]; simp [delayCycleCost] <;> norm_num
          have C1 : ∀ V : ℕ, V ≠ 1 →
              finiteHorizonCostClosed L 8 7 2 1 < finiteHorizonCostClosed L 8 7 2 V := by
            intro V hV
            rw [hC, hC]
            rcases Nat.lt_or_ge V 2 with h | h
            · obtain rfl : V = 0 := by omega
              simp [delayCycleCost] <;> norm_num
            · have e1 : delayCycleCost 8 7 V 1 = 8 := by simp [delayCycleCost]; omega
              have e2 : delayCycleCost 8 7 V 2 = 8 := by simp [delayCycleCost]; omega
              rw [e1, e2]; simp [delayCycleCost] <;> norm_num
          have R3 : ∀ V : ℕ, V ≠ 3 → longRunCost L 8 7 3 < longRunCost L 8 7 V := by
            intro V hV
            rw [hR, hR]
            rcases Nat.lt_or_ge V 4 with h | h
            · interval_cases V <;> first | (exfalso; exact hV rfl) | (simp [delayCycleCost] <;> norm_num)
            · have e1 : delayCycleCost 8 7 V 1 = 8 := by simp [delayCycleCost]; omega
              have e2 : delayCycleCost 8 7 V 2 = 8 := by simp [delayCycleCost]; omega
              have e3 : delayCycleCost 8 7 V 3 = 8 := by simp [delayCycleCost]; omega
              have e4 : delayCycleCost 8 7 V 4 = 8 := by simp [delayCycleCost]; omega
              rw [e1, e2, e3, e4]; simp [delayCycleCost] <;> norm_num
          refine ⟨?_, ⟨L, hJ, by simp [hp], by simp [hp], by simp [hp], by simp [hp], F1, R3, C1⟩⟩
          intro H
          have hpos : ∀ j ∈ Finset.Icc 1 L.J, 0 < L.p j := by
            intro j hj
            rw [hJ] at hj
            simp only [Finset.mem_Icc] at hj
            rw [hp]
            simp only
            split_ifs <;> first | (exfalso; omega) | norm_num
          have := H L hpos 8 7 (by norm_num) (by norm_num) 2 (by norm_num) 1 3
            (fun V => by
              by_cases hV : V = 1
              · subst hV; exact le_refl _
              · exact le_of_lt (F1 V hV))
            (fun V => by
              by_cases hV : V = 3
              · subst hV; exact le_refl _
              · exact le_of_lt (R3 V hV))
          omega
