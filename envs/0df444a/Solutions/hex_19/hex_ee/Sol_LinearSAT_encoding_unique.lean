-- Prove2me | solution 1 for LinearSAT.encoding_unique
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-19T13:07:44.7177+00:00
-- url     : https://prove2.me/submissions/73f025d5-8454-4df3-8669-a9dddfd08186

import Definitions.hex_c3.hex_49.Def_LinearSAT_Core

open AtlasA AtlasA.RAM

private theorem replicate_true_false_eq {n m : Nat} {a b : Bits}
    (h : List.replicate n true ++ false :: a = List.replicate m true ++ false :: b) :
    n = m ∧ a = b := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, List.cons.injEq] at h
      exact ⟨rfl, h.2⟩
    | succ m' =>
      simp [List.replicate_succ] at h
  | succ n' ih =>
    cases m with
    | zero =>
      simp [List.replicate_succ] at h
    | succ m' =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at h
      rcases ih h.2 with ⟨heq, hab⟩
      exact ⟨congrArg Nat.succ heq, hab⟩

private theorem pack_unique {x y u v : Bits} (h : pack x ++ u = pack y ++ v) :
    x = y ∧ u = v := by
  unfold pack at h
  simp only [List.append_assoc, List.cons_append] at h
  rcases replicate_true_false_eq h with ⟨hlen, htail⟩
  exact List.append_inj htail hlen

private theorem bin_inj {m n : Nat} (h : bin m = bin n) : m = n := by
  have hlen : (bin m).length = (bin n).length := congrArg List.length h
  simp only [bin, List.length_map, List.length_reverse, List.length_range] at hlen
  have hlog : m.log2 = n.log2 := by omega
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < m.log2 + 1
  · have hm_lt : m.log2 - k < (bin m).length := by
      simp only [bin, List.length_map, List.length_reverse, List.length_range]
      omega
    have hn_lt : m.log2 - k < (bin n).length := by
      simp only [bin, List.length_map, List.length_reverse, List.length_range, hlog]
      omega
    have hget : (bin m)[m.log2 - k]'hm_lt = (bin n)[m.log2 - k]'hn_lt := by
      simp [h]
    have hidx : (List.range (m.log2 + 1)).reverse[m.log2 - k]'(by rw [List.length_reverse, List.length_range]; omega) = k := by
      rw [List.getElem_reverse]
      simp only [List.length_range, List.getElem_range]
      omega
    have hidx_n : (List.range (n.log2 + 1)).reverse[m.log2 - k]'(by rw [List.length_reverse, List.length_range, ← hlog]; omega) = k := by
      rw [List.getElem_reverse]
      simp only [List.length_range, List.getElem_range]
      omega
    simp only [bin, List.getElem_map] at hget
    rw [hidx, hidx_n] at hget
    exact hget
  · have hm_bound : m < 2 ^ (m.log2 + 1) := by
      by_cases hm0 : m = 0
      · subst hm0; simp
      · exact (Nat.log2_lt hm0).mp (Nat.lt_succ_self _)
    have hn_bound : n < 2 ^ (n.log2 + 1) := by
      by_cases hn0 : n = 0
      · subst hn0; simp
      · exact (Nat.log2_lt hn0).mp (Nat.lt_succ_self _)
    have hpow : 2 ^ (m.log2 + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have hm_lt : m < 2 ^ k := lt_of_lt_of_le hm_bound hpow
    have hn_lt : n < 2 ^ k := lt_of_lt_of_le hn_bound (hlog ▸ hpow)
    rw [Nat.testBit_lt_two_pow hm_lt, Nat.testBit_lt_two_pow hn_lt]

private theorem codeNat_unique {m n : Nat} {u v : Bits}
    (h : codeNat m ++ u = codeNat n ++ v) : m = n ∧ u = v := by
  unfold codeNat at h
  rcases pack_unique h with ⟨hbin, huv⟩
  exact ⟨bin_inj hbin, huv⟩

theorem solution (f g : BF) (u v : Bits)
    (h : f.enc ++ u = g.enc ++ v) :
    f = g ∧ u = v := by
  induction f generalizing g u v with
  | var i =>
    cases g with
    | var j =>
      simp only [BF.enc, List.append_assoc] at h
      rcases codeNat_unique h with ⟨_, h1⟩
      rcases codeNat_unique h1 with ⟨hij, huv⟩
      exact ⟨congrArg BF.var hij, huv⟩
    | const b =>
      simp only [BF.enc, List.append_assoc] at h
      rcases codeNat_unique h with ⟨htag, _⟩; cases htag
    | neg p =>
      simp only [BF.enc, List.append_assoc] at h
      rcases codeNat_unique h with ⟨htag, _⟩; cases htag
    | both p q =>
      simp only [BF.enc, List.append_assoc] at h
      rcases codeNat_unique h with ⟨htag, _⟩; cases htag
    | either p q =>
      simp only [BF.enc, List.append_assoc] at h
      rcases codeNat_unique h with ⟨htag, _⟩; cases htag
  | const a =>
    cases g with
    | var j =>
      simp only [BF.enc, List.append_assoc] at h
      rcases codeNat_unique h with ⟨htag, _⟩; cases htag
    | const b =>
      simp only [BF.enc, List.append_assoc] at h
      rcases codeNat_unique h with ⟨_, h1⟩
      simp only [List.singleton_append, List.cons.injEq] at h1
      exact ⟨congrArg BF.const h1.1, h1.2⟩
    | neg p =>
      simp only [BF.enc, List.append_assoc] at h
      rcases codeNat_unique h with ⟨htag, _⟩; cases htag
    | both p q =>
      simp only [BF.enc, List.append_assoc] at h
      rcases codeNat_unique h with ⟨htag, _⟩; cases htag
    | either p q =>
      simp only [BF.enc, List.append_assoc] at h
      rcases codeNat_unique h with ⟨htag, _⟩; cases htag
  | neg p ih =>
    cases g with
    | var j =>
      simp only [BF.enc, List.append_assoc] at h
      rcases codeNat_unique h with ⟨htag, _⟩; cases htag
    | const b =>
      simp only [BF.enc, List.append_assoc] at h
      rcases codeNat_unique h with ⟨htag, _⟩; cases htag
    | neg q =>
      simp only [BF.enc, List.append_assoc] at h
      rcases codeNat_unique h with ⟨_, h1⟩
      rcases ih q u v h1 with ⟨hpq, huv⟩
      exact ⟨congrArg BF.neg hpq, huv⟩
    | both q r =>
      simp only [BF.enc, List.append_assoc] at h
      rcases codeNat_unique h with ⟨htag, _⟩; cases htag
    | either q r =>
      simp only [BF.enc, List.append_assoc] at h
      rcases codeNat_unique h with ⟨htag, _⟩; cases htag
  | both p1 p2 ih1 ih2 =>
    cases g with
    | var j =>
      simp only [BF.enc, List.append_assoc] at h
      rcases codeNat_unique h with ⟨htag, _⟩; cases htag
    | const b =>
      simp only [BF.enc, List.append_assoc] at h
      rcases codeNat_unique h with ⟨htag, _⟩; cases htag
    | neg q =>
      simp only [BF.enc, List.append_assoc] at h
      rcases codeNat_unique h with ⟨htag, _⟩; cases htag
    | both q1 q2 =>
      simp only [BF.enc, List.append_assoc] at h
      rcases codeNat_unique h with ⟨_, h1⟩
      rcases ih1 q1 (p2.enc ++ u) (q2.enc ++ v) h1 with ⟨heq1, h2⟩
      rcases ih2 q2 u v h2 with ⟨heq2, huv⟩
      exact ⟨by rw [heq1, heq2], huv⟩
    | either q1 q2 =>
      simp only [BF.enc, List.append_assoc] at h
      rcases codeNat_unique h with ⟨htag, _⟩; cases htag
  | either p1 p2 ih1 ih2 =>
    cases g with
    | var j =>
      simp only [BF.enc, List.append_assoc] at h
      rcases codeNat_unique h with ⟨htag, _⟩; cases htag
    | const b =>
      simp only [BF.enc, List.append_assoc] at h
      rcases codeNat_unique h with ⟨htag, _⟩; cases htag
    | neg q =>
      simp only [BF.enc, List.append_assoc] at h
      rcases codeNat_unique h with ⟨htag, _⟩; cases htag
    | both q1 q2 =>
      simp only [BF.enc, List.append_assoc] at h
      rcases codeNat_unique h with ⟨htag, _⟩; cases htag
    | either q1 q2 =>
      simp only [BF.enc, List.append_assoc] at h
      rcases codeNat_unique h with ⟨_, h1⟩
      rcases ih1 q1 (p2.enc ++ u) (q2.enc ++ v) h1 with ⟨heq1, h2⟩
      rcases ih2 q2 u v h2 with ⟨heq2, huv⟩
      exact ⟨by rw [heq1, heq2], huv⟩
