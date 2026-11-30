-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.nominal_dynamic_programming_imported
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:24:13.868216+00:00
-- url     : https://prove2.me/submissions/e41f0c03-c0c3-4a18-a1b1-8f3b3741031c

import Definitions.hex_7e.hex_01.Def_RobustOpt2009_RobustMDP_Nominal


namespace X4MDP
open RobustOpt2009.RobustMDP RobustOpt2009.RobustMDP.Nominal

variable {n m N : ℕ}

noncomputable def pv (D : Data n m N) (u : Control n m N) (P : Transition n m N) (t : ℕ) :
    Fin n → ℝ :=
  if h : t < N then fun i =>
    D.cost ⟨t, h⟩ i (u ⟨t, h⟩ i) + ∑ j, P ⟨t, h⟩ i (u ⟨t, h⟩ i) j * pv D u P (t + 1) j
  else D.terminal
termination_by N - t

lemma pv_lt (D : Data n m N) (u : Control n m N) (P : Transition n m N) {t : ℕ} (h : t < N)
    (i : Fin n) : pv D u P t i =
      D.cost ⟨t, h⟩ i (u ⟨t, h⟩ i) + ∑ j, P ⟨t, h⟩ i (u ⟨t, h⟩ i) j * pv D u P (t + 1) j := by
  rw [pv, dif_pos h]

lemma pv_ge (D : Data n m N) (u : Control n m N) (P : Transition n m N) {t : ℕ} (h : N ≤ t) :
    pv D u P t = D.terminal := by
  rw [pv, dif_neg (by omega)]

lemma dist_le (u : Control n m N) (P : Transition n m N) (s : ℕ) (q : Fin n → ℝ) :
    ∀ t, t ≤ s → dist u P s q t = q
  | 0, _ => rfl
  | t + 1, h => by
    rw [Nominal.dist]
    split_ifs with h1 h2
    · omega
    · rfl
    · exact dist_le u P s q t (by omega)

lemma dist_succ (u : Control n m N) (P : Transition n m N) (s : ℕ) (q : Fin n → ℝ) {t : ℕ}
    (h : t < N) (hs : s ≤ t) :
    dist u P s q (t + 1) = fun j => ∑ i, dist u P s q t i * P ⟨t, h⟩ i (u ⟨t, h⟩ i) j := by
  rw [Nominal.dist, dif_pos h, if_pos hs]

/-- partial forward cost up to stage `t` plus the remaining policy value. -/
noncomputable def F (D : Data n m N) (u : Control n m N) (P : Transition n m N) (s : ℕ)
    (q : Fin n → ℝ) (t : ℕ) : ℝ :=
  (∑ t' : Fin N, if s ≤ t'.val ∧ t'.val < t then
    ∑ i, dist u P s q t'.val i * D.cost t' i (u t' i) else 0) +
  ∑ i, dist u P s q t i * pv D u P t i

lemma tele (D : Data n m N) (u : Control n m N) (P : Transition n m N) (s : ℕ)
    (q : Fin n → ℝ) : ∀ k, s + k ≤ N → F D u P s q (s + k) = ∑ i, q i * pv D u P s i
  | 0, _ => by
    rw [F, Nat.add_zero, dist_le u P s q s le_rfl]
    rw [Finset.sum_eq_zero (fun t' _ => if_neg (by omega)), zero_add]
  | k + 1, hk => by
    have ih := tele D u P s q k (by omega)
    rw [← ih]
    set t := s + k with ht
    have h : t < N := by omega
    have e1 : ∀ t' : Fin N, (if s ≤ t'.val ∧ t'.val < s + (k + 1) then
        ∑ i, dist u P s q t'.val i * D.cost t' i (u t' i) else 0) =
        (if s ≤ t'.val ∧ t'.val < t then
        ∑ i, dist u P s q t'.val i * D.cost t' i (u t' i) else 0) +
        (if t' = ⟨t, h⟩ then ∑ i, dist u P s q t'.val i * D.cost t' i (u t' i) else 0) := by
      intro t'
      by_cases h1 : t' = ⟨t, h⟩
      · subst h1
        rw [if_pos (by simp; omega), if_neg (by simp), if_pos rfl, zero_add]
      · have : t'.val ≠ t := fun e => h1 (Fin.ext e)
        by_cases h2 : s ≤ t'.val ∧ t'.val < t
        · rw [if_pos h2, if_pos (by omega), if_neg h1, add_zero]
        · rw [if_neg h2, if_neg (by omega), if_neg h1, add_zero]
    rw [F, F, Finset.sum_congr rfl (fun t' _ => e1 t'), Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]
    rw [show s + (k + 1) = t + 1 by omega, dist_succ u P s q h (by omega)]
    simp only [pv_lt D u P h, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun j i => dist u P s q t i * P ⟨t, h⟩ i (u ⟨t, h⟩ i) j *
      pv D u P (t + 1) j)]
    simp only [mul_assoc]
    ring

lemma eval (D : Data n m N) (u : Control n m N) (P : Transition n m N) {s : ℕ} (hs : s ≤ N)
    (q : Fin n → ℝ) : costFrom D u P s q = ∑ i, q i * pv D u P s i := by
  have := tele D u P s q (N - s) (by omega)
  rw [← this, F, show s + (N - s) = N by omega, pv_ge D u P le_rfl, costFrom]
  congr 1
  refine Finset.sum_congr rfl fun t' _ => ?_
  by_cases h : s ≤ t'.val
  · rw [if_pos h, if_pos ⟨h, t'.2⟩]
  · rw [if_neg h, if_neg (fun h' => h h'.1)]


lemma nv_lt (D : Data n m N) (P : Transition n m N) {t : ℕ} (h : t < N) (i : Fin n) :
    nominalValue D P t i =
      ⨅ a : Fin m, D.cost ⟨t, h⟩ i a + ∑ j, P ⟨t, h⟩ i a j * nominalValue D P (t + 1) j := by
  rw [nominalValue, dif_pos h]

lemma nv_ge (D : Data n m N) (P : Transition n m N) {t : ℕ} (h : N ≤ t) :
    nominalValue D P t = D.terminal := by
  rw [nominalValue, dif_neg (by omega)]

lemma nv_le_pv (D : Data n m N) (P : Transition n m N)
    (hP : ∀ t i a, P t i a ∈ stdSimplex ℝ (Fin n)) (u : Control n m N) :
    ∀ k t, N ≤ t + k → ∀ i, nominalValue D P t i ≤ pv D u P t i
  | 0, t, hk, i => by rw [nv_ge D P (by omega), pv_ge D u P (by omega)]
  | k + 1, t, hk, i => by
    by_cases h : t < N
    · rw [nv_lt D P h, pv_lt D u P h]
      refine (ciInf_le (Set.finite_range _).bddBelow (u ⟨t, h⟩ i)).trans ?_
      refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
      exact mul_le_mul_of_nonneg_left (nv_le_pv D P hP u k (t + 1) (by omega) j)
        ((hP _ i _).1 j)
    · rw [nv_ge D P (by omega), pv_ge D u P (by omega)]

lemma greedy_eq (D : Data n m N) (P : Transition n m N) [Nonempty (Fin m)] (u : Control n m N)
    (hg : NominalGreedy D P u) :
    ∀ k t, N ≤ t + k → ∀ i, pv D u P t i = nominalValue D P t i
  | 0, t, hk, i => by rw [nv_ge D P (by omega), pv_ge D u P (by omega)]
  | k + 1, t, hk, i => by
    by_cases h : t < N
    · rw [nv_lt D P h, pv_lt D u P h]
      simp only [greedy_eq D P u hg k (t + 1) (by omega)]
      refine le_antisymm (le_ciInf fun a => hg ⟨t, h⟩ i a) ?_
      exact ciInf_le (Set.finite_range _).bddBelow (u ⟨t, h⟩ i)
    · rw [nv_ge D P (by omega), pv_ge D u P (by omega)]

lemma greedy_exists (D : Data n m N) (P : Transition n m N) [Nonempty (Fin m)] :
    ∃ u : Control n m N, NominalGreedy D P u := by
  have : ∀ (t : Fin N) (i : Fin n), ∃ a : Fin m, ∀ b : Fin m,
      D.cost t i a + ∑ j, P t i a j * nominalValue D P (t.val + 1) j ≤
      D.cost t i b + ∑ j, P t i b j * nominalValue D P (t.val + 1) j := fun t i =>
    Finite.exists_min _
  choose u hu using this
  exact ⟨u, hu⟩

lemma pm_sum (i : Fin n) (x : Fin n → ℝ) : ∑ j, pointMass i j * x j = x i := by
  simp [pointMass]
end X4MDP

open RobustOpt2009.RobustMDP X4MDP in
theorem solution {n m N : ℕ} [Nonempty (Fin n)] [Nonempty (Fin m)]
    (D : Nominal.Data n m N) (P : Nominal.Transition n m N)
    (hP : ∀ t i a, P t i a ∈ stdSimplex ℝ (Fin n))
    (q : Fin n → ℝ) (hq : q ∈ stdSimplex ℝ (Fin n)) :
    (∀ (t : ℕ), t ≤ N → ∀ i : Fin n,
      IsLeast (Set.range fun u : Nominal.Control n m N =>
        Nominal.costFrom D u P t (Nominal.pointMass i)) (Nominal.nominalValue D P t i)) ∧
    IsLeast (Set.range fun u : Nominal.Control n m N => Nominal.costFrom D u P 0 q)
      (∑ i, q i * Nominal.nominalValue D P 0 i) ∧
    (∃ u : Nominal.Control n m N, Nominal.NominalGreedy D P u) ∧
    (∀ u : Nominal.Control n m N, Nominal.NominalGreedy D P u →
      (∀ (t : ℕ), t ≤ N → ∀ i : Fin n,
        Nominal.costFrom D u P t (Nominal.pointMass i) = Nominal.nominalValue D P t i) ∧
      Nominal.costFrom D u P 0 q = ∑ i, q i * Nominal.nominalValue D P 0 i) := by
  obtain ⟨g, hg⟩ := greedy_exists D P
  have hpart4 : ∀ u : Nominal.Control n m N, Nominal.NominalGreedy D P u →
      (∀ (t : ℕ), t ≤ N → ∀ i : Fin n,
        Nominal.costFrom D u P t (Nominal.pointMass i) = Nominal.nominalValue D P t i) ∧
      Nominal.costFrom D u P 0 q = ∑ i, q i * Nominal.nominalValue D P 0 i := by
    intro u hu
    refine ⟨fun t ht i => ?_, ?_⟩
    · rw [eval D u P ht, pm_sum, greedy_eq D P u hu N t (by omega)]
    · rw [eval D u P (Nat.zero_le N)]
      exact Finset.sum_congr rfl fun i _ => by rw [greedy_eq D P u hu N 0 (by omega)]
  refine ⟨fun t ht i => ⟨⟨g, (hpart4 g hg).1 t ht i⟩, ?_⟩, ⟨⟨g, (hpart4 g hg).2⟩, ?_⟩,
    ⟨g, hg⟩, hpart4⟩
  · rintro _ ⟨u, rfl⟩
    simp only
    rw [eval D u P ht, pm_sum]
    exact nv_le_pv D P hP u N t (by omega) i
  · rintro _ ⟨u, rfl⟩
    simp only
    rw [eval D u P (Nat.zero_le N)]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (nv_le_pv D P hP u N 0 (by omega) i) (hq.1 i)

