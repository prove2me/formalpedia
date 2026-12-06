-- Prove2me | solution 1 for IntervalExplore.KT1.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T05:54:23.178465+00:00
-- url     : https://prove2.me/submissions/cdb4fec2-9568-4753-bfa3-6268cf7df873

import Definitions.hex_8f.hex_40.Def_IntervalExplore_KT1_Rates

set_option autoImplicit false

namespace IntervalExplore.KT1

namespace L3

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem interm (hc : G.Connected) (u : V) : ∀ {x w : V} (q : G.Walk x w) (d : ℕ),
    G.dist u x ≤ d → d ≤ G.dist u w → ∃ y, G.dist u y = d := by
  intro x w q
  induction q with
  | nil => intro d h1 h2; exact ⟨_, le_antisymm h1 h2⟩
  | @cons a b c hab q ih =>
    intro d h1 h2
    by_cases hd : G.dist u a = d
    · exact ⟨a, hd⟩
    · have hab1 : G.dist a b ≤ 1 := by
        have := SimpleGraph.dist_le (SimpleGraph.Walk.cons hab SimpleGraph.Walk.nil)
        simpa using this
      have := hc.dist_triangle (u := u) (v := a) (w := b)
      exact ih d (by omega) h2

theorem ball_card (hc : G.Connected) (u w : V) (s : ℕ) (h : s ≤ G.dist u w) :
    s + 1 ≤ (Finset.univ.filter (fun x => G.dist u x ≤ s)).card := by
  obtain ⟨p, -⟩ := hc.exists_walk_length_eq_dist u w
  have hex : ∀ d ∈ Finset.range (s + 1), ∃ y, G.dist u y = d := by
    intro d hd
    rw [Finset.mem_range] at hd
    exact interm hc u p d (by simp) (by omega)
  have : Nonempty V := ⟨u⟩
  choose! g hg using hex
  have := Finset.card_le_card_of_injOn g (s := Finset.range (s + 1))
    (t := Finset.univ.filter (fun x => G.dist u x ≤ s)) ?_ ?_
  · simpa using this
  · intro d hd
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    rw [hg d hd]; exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hd)
  · intro d1 hd1 d2 hd2 h12
    rw [← hg d1 hd1, ← hg d2 hd2, h12]

end L3

open L3 in
theorem lemma_3' {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hconn : G.Connected) (n : ℕ) (hn : 1 ≤ n) (enumeration : Fin n ≃ V) :
    (∑ i : Fin n, if i.val + 1 < n then (laterDistance G enumeration i : ℝ) else 0) ≤
      2 * n * Real.logb 2 n := by
  classical
  set e := enumeration
  set f : Fin n → ℕ := fun i => laterDistance G e i
  have hcardV : Fintype.card V = n := by rw [← Fintype.card_congr e, Fintype.card_fin]
  -- basic properties of f
  have f_le : ∀ i j : Fin n, i < j → f i ≤ G.dist (e i) (e j) := by
    intro i j hij
    exact Nat.sInf_le ⟨j, hij, rfl⟩
  have f_mem : ∀ i : Fin n, i.val + 1 < n → ∃ j : Fin n, i < j ∧ G.dist (e i) (e j) = f i := by
    intro i hi
    have hne : {d : ℕ | ∃ j : Fin n, i < j ∧ G.dist (e i) (e j) = d}.Nonempty :=
      ⟨_, ⟨i.val + 1, hi⟩, Fin.lt_def.2 (by simp), rfl⟩
    exact Nat.sInf_mem hne
  -- Claim B: f i ≤ n - 1
  have f_bound : ∀ i : Fin n, i.val + 1 < n → f i + 1 ≤ n := by
    intro i hi
    obtain ⟨j, -, hj⟩ := f_mem i hi
    have := ball_card hconn (e i) (e j) (f i) hj.ge
    have h2 := Finset.card_le_univ (Finset.univ.filter (fun x => G.dist (e i) x ≤ f i))
    omega
  -- the level sets
  set I : ℕ → Finset (Fin n) := fun k => Finset.univ.filter (fun i => i.val + 1 < n ∧ k ≤ f i)
  -- Claim A
  have claimA : ∀ k : ℕ, 1 ≤ k → (I k).card * ((k - 1) / 2 + 1) ≤ n := by
    intro k hk
    set r := (k - 1) / 2
    set B : Fin n → Finset V := fun i => Finset.univ.filter (fun x => G.dist (e i) x ≤ r)
    have hdisj : (↑(I k) : Set (Fin n)).PairwiseDisjoint B := by
      intro i hi i' hi' hne
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, I] at hi hi'
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx hx'
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
      have hfar : k ≤ G.dist (e i) (e i') := by
        rcases lt_or_gt_of_ne hne with h | h
        · exact hi.2.trans (f_le i i' h)
        · rw [SimpleGraph.dist_comm]; exact hi'.2.trans (f_le i' i h)
      have := hconn.dist_triangle (u := e i) (v := x) (w := e i')
      rw [SimpleGraph.dist_comm (u := x)] at this
      omega
    have hball : ∀ i ∈ I k, r + 1 ≤ (B i).card := by
      intro i hi
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      obtain ⟨j, -, hj⟩ := f_mem i hi.1
      exact ball_card hconn (e i) (e j) r (by omega)
    have h1 : (I k).card * (r + 1) ≤ ∑ i ∈ I k, (B i).card := by
      rw [← smul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ hball
    have h2 : ∑ i ∈ I k, (B i).card = ((I k).biUnion B).card :=
      (Finset.card_biUnion hdisj).symm
    have h3 := Finset.card_le_univ ((I k).biUnion B)
    omega
  -- layer-cake
  set g : ℕ → ℕ := fun k => (I k).card
  have hsum_nat : (∑ i : Fin n, if i.val + 1 < n then f i else 0) =
      ∑ k ∈ Finset.range (n - 1), g (k + 1) := by
    have hi : ∀ i : Fin n, (if i.val + 1 < n then f i else 0) =
        ∑ k ∈ Finset.range (n - 1), if i.val + 1 < n ∧ k + 1 ≤ f i then 1 else 0 := by
      intro i
      rw [Finset.sum_boole]
      split_ifs with h
      · have hb := f_bound i h
        have : (Finset.range (n - 1)).filter (fun k => i.val + 1 < n ∧ k + 1 ≤ f i) =
            Finset.range (f i) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
        simp only [Nat.cast_id]
        rw [this, Finset.card_range]
      · simp [h]
    rw [Finset.sum_congr rfl (fun i _ => hi i), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_boole]
    simp [g, I]
  -- real bound
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · have : n = 1 := by omega
    subst this
    simp
  set M := n / 2
  have hM1 : 1 ≤ M := by omega
  have h2M : n - 1 ≤ 2 * M := by omega
  have hpair : ∀ N : ℕ, ∑ k ∈ Finset.range (2 * N), g (k + 1) =
      ∑ m ∈ Finset.range N, (g (2 * m + 1) + g (2 * m + 2)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, Finset.sum_range_succ]
      ring_nf
  have hle_nat : ∑ k ∈ Finset.range (n - 1), g (k + 1) ≤
      ∑ m ∈ Finset.range M, (g (2 * m + 1) + g (2 * m + 2)) := by
    rw [← hpair]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono h2M)
  have hterm : ∀ m : ℕ, ((g (2 * m + 1) + g (2 * m + 2) : ℕ) : ℝ) ≤ 2 * n * (1 / (m + 1 : ℝ)) := by
    intro m
    have a1 := claimA (2 * m + 1) (by omega)
    have a2 := claimA (2 * m + 2) (by omega)
    rw [show (2 * m + 1 - 1) / 2 = m by omega] at a1
    rw [show (2 * m + 2 - 1) / 2 = m by omega] at a2
    have hm : (0 : ℝ) < m + 1 := by positivity
    rw [mul_one_div, le_div_iff₀ hm]
    have : ((g (2 * m + 1) + g (2 * m + 2)) * (m + 1) : ℕ) ≤ 2 * n := by
      simp only [g]; nlinarith
    exact_mod_cast this
  have hH : ∑ m ∈ Finset.range M, (1 / (m + 1 : ℝ)) = (harmonic M : ℝ) := by
    rw [harmonic]; push_cast; simp [one_div]
  have hlogM : Real.log M ≤ Real.log n - Real.log 2 := by
    rw [← Real.log_div (by positivity) (by norm_num)]
    apply Real.log_le_log (by exact_mod_cast hM1)
    rw [le_div_iff₀ (by norm_num)]
    have : 2 * M ≤ n := Nat.mul_div_le n 2
    exact_mod_cast (by omega : M * 2 ≤ n)
  have hlog2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hlog2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
  calc (∑ i : Fin n, if i.val + 1 < n then (laterDistance G enumeration i : ℝ) else 0)
      = ((∑ i : Fin n, if i.val + 1 < n then f i else 0 : ℕ) : ℝ) := by
        push_cast; rfl
    _ ≤ ((∑ m ∈ Finset.range M, (g (2 * m + 1) + g (2 * m + 2)) : ℕ) : ℝ) := by
        rw [hsum_nat]; exact_mod_cast hle_nat
    _ ≤ ∑ m ∈ Finset.range M, 2 * n * (1 / (m + 1 : ℝ)) := by
        push_cast
        exact Finset.sum_le_sum (fun m _ => by exact_mod_cast hterm m)
    _ = 2 * n * (harmonic M : ℝ) := by rw [← Finset.mul_sum, hH]
    _ ≤ 2 * n * (1 + (Real.log n - Real.log 2)) := by
        have := harmonic_le_one_add_log M
        have hn0 : (0 : ℝ) ≤ 2 * n := by positivity
        exact mul_le_mul_of_nonneg_left (by linarith) hn0
    _ ≤ 2 * n * Real.logb 2 n := by
        have hn0 : (0 : ℝ) ≤ 2 * n := by positivity
        apply mul_le_mul_of_nonneg_left _ hn0
        rw [Real.logb, le_div_iff₀ hlog2p]
        nlinarith

end IntervalExplore.KT1

open IntervalExplore.KT1 in
theorem solution {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hconn : G.Connected) (n : ℕ) (hn : 1 ≤ n) (enumeration : Fin n ≃ V) :
    (∑ i : Fin n, if i.val + 1 < n then (laterDistance G enumeration i : ℝ) else 0) ≤
      2 * n * Real.logb 2 n :=
  lemma_3' G hconn n hn enumeration

#print axioms solution
