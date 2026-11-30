-- Prove2me | solution 1 for SubsetSumPartialMatch.SubsetSum.Supplement.or_degree_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:41:58.633975+00:00
-- url     : https://prove2.me/submissions/3f7342be-2876-4ee8-8444-d5e1d79dc9be

import Mathlib
import Definitions.hex_29.hex_e6.Def_SubsetSumPartialMatch_SubsetSum_Supplement_ComputesOR

open SubsetSumPartialMatch.SubsetSum SubsetSumPartialMatch.SubsetSum.Supplement
open Finset

namespace ORLB

lemma pmEntry_eq {n : ℕ} (x : BinStr n) (y : QueryStr n) :
    pmEntry x y = if (∀ i, y i = none ∨ y i = some (x i)) then 1 else 0 := by
  unfold pmEntry
  split_ifs with h
  · apply Finset.prod_eq_one
    intro i _
    rcases h i with h1 | h1 <;> simp [P1, h1]
  · push Not at h
    obtain ⟨i, hi1, hi2⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases hy : y i with
    | none => exact absurd hy hi1
    | some b =>
      simp only [P1]
      rw [if_neg]
      intro hb
      exact hi2 (by rw [hy, hb])

lemma pmEntry_match {n : ℕ} {x : BinStr n} {y : QueryStr n} (h : pmEntry x y = 1) :
    ∀ i, y i = none ∨ y i = some (x i) := by
  rw [pmEntry_eq] at h
  split_ifs at h with hh
  · exact hh
  · simp at h

lemma mem_specified {n : ℕ} (y : QueryStr n) (i : Fin n) : i ∈ specified y ↔ y i ≠ none := by
  simp [specified]

lemma choose_step (m j : ℕ) (h : j + 1 ≤ m) :
    2 * (m + j).choose m ≤ (m + j + 1).choose m := by
  have e1 : (m + j).choose m = (m + j).choose j := by
    rw [Nat.choose_symm_of_eq_add]; ring
  have e2 : (m + j + 1).choose m = (m + j + 1).choose (j + 1) := by
    rw [Nat.choose_symm_of_eq_add]; ring
  rw [e1, e2]
  have key := Nat.add_one_mul_choose_eq (m + j) j
  have hpos : 0 < j + 1 := Nat.succ_pos j
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc 2 * (m + j).choose j * (j + 1) = (m + j).choose j * (2 * (j + 1)) := by ring
    _ ≤ (m + j).choose j * (m + j + 1) := Nat.mul_le_mul_left _ (by omega)
    _ = (m + j + 1).choose (j + 1) * (j + 1) := by rw [← key]; ring

lemma choose_bound (m : ℕ) : ∀ t j : ℕ, j + t = m → (m + j).choose m * 2 ^ t ≤ (2 * m).choose m := by
  intro t
  induction t with
  | zero => intro j hj; subst hj; simp [two_mul]
  | succ t ih =>
    intro j hj
    have := ih (j + 1) (by omega)
    have hs := choose_step m j (by omega)
    calc (m + j).choose m * 2 ^ (t + 1) = 2 * (m + j).choose m * 2 ^ t := by ring
      _ ≤ (m + j + 1).choose m * 2 ^ t := Nat.mul_le_mul_right _ hs
      _ = (m + (j + 1)).choose m * 2 ^ t := by ring_nf
      _ ≤ _ := this


/-- Rows matching a fixed query: `2^{n-k}`. -/
lemma col_count {n : ℕ} {s : ℝ} (y : PMCol n s) :
    (univ.filter fun x : BinStr n => pmEntry x y.1 = 1).card = 2 ^ (n - ⌊s * n⌋₊) := by
  classical
  have hset : (univ.filter fun x : BinStr n => pmEntry x y.1 = 1) =
      Fintype.piFinset (fun i => (y.1 i).elim (univ : Finset Bool) (fun b => {b})) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, pmEntry_eq]
    have key : ∀ i, (y.1 i = none ∨ y.1 i = some (x i)) ↔
        x i ∈ (y.1 i).elim (univ : Finset Bool) (fun b => {b}) := by
      intro i
      cases y.1 i with
      | none => simp
      | some b => simp [eq_comm]
    by_cases hP : ∀ i, y.1 i = none ∨ y.1 i = some (x i)
    · simp only [if_pos hP, true_iff]
      exact fun i => (key i).1 (hP i)
    · simp only [if_neg hP]
      push Not at hP
      obtain ⟨i, hi⟩ := hP
      simp only [zero_ne_one, false_iff, not_forall]
      exact ⟨i, fun h => by
        rcases (key i).2 h with h1 | h1
        · exact hi.1 h1
        · exact hi.2 h1⟩
  rw [hset, Fintype.card_piFinset]
  have hc : ∀ i, ((y.1 i).elim (univ : Finset Bool) (fun b => {b})).card =
      2 ^ (if y.1 i = none then 1 else 0) := by
    intro i; cases y.1 i <;> simp
  simp_rw [hc]
  rw [Finset.prod_pow_eq_pow_sum, ← Finset.card_filter]
  congr 1
  have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun i => y.1 i = none)
  have h2 : (univ.filter fun i => ¬ y.1 i = none) = specified y.1 := by
    ext i; simp [specified]
  rw [h2, y.2, card_univ, Fintype.card_fin] at h1
  omega

/-- Queries matching a fixed row: `binom(n, k)`. -/
lemma row_count {n : ℕ} {s : ℝ} (x : BinStr n) :
    (univ.filter fun y : PMCol n s => pmEntry x y.1 = 1).card = n.choose ⌊s * n⌋₊ := by
  classical
  have hp : (powersetCard ⌊s * n⌋₊ (univ : Finset (Fin n))).card = n.choose ⌊s * n⌋₊ := by
    simp
  rw [← hp]
  apply Finset.card_bij (fun y _ => specified y.1)
  · intro y _
    simp [mem_powersetCard, y.2]
  · intro y1 hy1 y2 hy2 heq
    simp only [mem_filter, mem_univ, true_and] at hy1 hy2
    have m1 := pmEntry_match hy1
    have m2 := pmEntry_match hy2
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ specified y1.1
    · have hi2 : i ∈ specified y2.1 := heq ▸ hi
      rw [mem_specified] at hi hi2
      rcases m1 i with h | h; · exact absurd h hi
      rcases m2 i with h' | h'; · exact absurd h' hi2
      rw [h, h']
    · have hi2 : i ∉ specified y2.1 := heq ▸ hi
      rw [mem_specified, not_not] at hi hi2
      rw [hi, hi2]
  · intro S hS
    rw [mem_powersetCard] at hS
    have hspec : specified (fun i => if i ∈ S then some (x i) else none) = S := by
      ext i; by_cases h : i ∈ S <;> simp [specified, h]
    refine ⟨⟨fun i => if i ∈ S then some (x i) else none, by rw [hspec, hS.2]⟩, ?_, hspec⟩
    simp only [mem_filter, mem_univ, true_and]
    rw [pmEntry_eq, if_pos]
    intro i
    by_cases h : i ∈ S <;> simp [h]


/-- The rectangle counting inequality: with `k = ⌊s n⌋` and a threshold `c ≤ n`,
`2^n binom(n,k) ≤ binom(c,k) 2^n deg_L + 2^{n-c} |cols| deg_R`. -/
theorem key_count {n : ℕ} {s : ℝ} (C : LinCircuit (BinStr n) (PMCol n s))
    (hC : ComputesOR C (pm n s)) (c : ℕ) (hc : c ≤ n) (k0 : ℕ) (hk0 : ⌊s * n⌋₊ = k0) :
    2 ^ n * n.choose k0 ≤
      c.choose k0 * (2 ^ n * C.degL) +
        2 ^ (n - c) * (Fintype.card (PMCol n s) * C.degR) := by
  classical
  subst hk0
  set k := ⌊s * n⌋₊ with hk
  obtain ⟨-, hL01, hR01, hiff⟩ := hC
  let R : C.Mid → Finset (BinStr n) := fun e => univ.filter fun x => C.L x e ≠ 0
  let Q : C.Mid → Finset (PMCol n s) := fun e => univ.filter fun y => C.R e y ≠ 0
  have hLnn : ∀ x e, 0 ≤ C.L x e := fun x e => by rcases hL01 x e with h | h <;> simp [h]
  have hRnn : ∀ e y, 0 ≤ C.R e y := fun e y => by rcases hR01 e y with h | h <;> simp [h]
  have hprod : ∀ e x y, C.L x e ≠ 0 → C.R e y ≠ 0 → pmEntry x y.1 = 1 := by
    intro e x y hx hy
    have hne : (C.L * C.R) x y ≠ 0 := by
      rw [Matrix.mul_apply]
      have h1 : C.L x e = 1 := by rcases hL01 x e with h | h; exacts [absurd h hx, h]
      have h2 : C.R e y = 1 := by rcases hR01 e y with h | h; exacts [absurd h hy, h]
      have hpos : 0 < ∑ e', C.L x e' * C.R e' y := by
        refine lt_of_lt_of_le ?_ (Finset.single_le_sum
          (fun e' _ => mul_nonneg (hLnn x e') (hRnn e' y)) (Finset.mem_univ e))
        rw [h1, h2]; norm_num
      exact hpos.ne'
    exact (hiff x y).1 hne
  -- bound on the columns of a large rectangle
  have hQbound : ∀ e, 2 ^ (n - c) ≤ (R e).card → (Q e).card ≤ c.choose k := by
    intro e hbig
    have hne : (R e).Nonempty := by
      rw [← Finset.card_pos]; exact lt_of_lt_of_le (Nat.two_pow_pos _) hbig
    obtain ⟨x0, hx0⟩ := hne
    set D := univ.filter fun i : Fin n => ∀ x ∈ R e, x i = x0 i with hD
    have hRsub : R e ⊆ Fintype.piFinset fun i => if i ∈ D then {x0 i} else univ := by
      intro x hx
      rw [Fintype.mem_piFinset]
      intro i
      split_ifs with hi
      · rw [hD, mem_filter] at hi; rw [mem_singleton]; exact hi.2 x hx
      · exact mem_univ _
    have hcardpi : (Fintype.piFinset fun i => if i ∈ D then ({x0 i} : Finset Bool) else univ).card
        = 2 ^ (n - D.card) := by
      rw [Fintype.card_piFinset]
      have : ∀ i, (if i ∈ D then ({x0 i} : Finset Bool) else univ).card =
          2 ^ (if i ∉ D then 1 else 0) := by
        intro i; split_ifs <;> simp_all
      simp_rw [this]
      rw [Finset.prod_pow_eq_pow_sum, ← Finset.card_filter]
      congr 1
      have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
        (fun i => i ∈ D)
      have h2 : (univ.filter fun i => i ∈ D) = D := by ext i; simp
      rw [h2, card_univ, Fintype.card_fin] at h1
      omega
    have hDn : D.card ≤ n := by
      calc D.card ≤ (univ : Finset (Fin n)).card := card_le_univ D
        _ = n := by simp
    have hDc : D.card ≤ c := by
      have h3 : 2 ^ (n - c) ≤ 2 ^ (n - D.card) :=
        hbig.trans ((card_le_card hRsub).trans hcardpi.le)
      have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 h3
      omega
    have hmaps : ∀ y ∈ Q e, specified y.1 ∈ powersetCard k D := by
      intro y hy
      rw [mem_powersetCard]
      refine ⟨?_, y.2⟩
      intro i hi
      rw [hD, mem_filter]
      refine ⟨mem_univ _, fun x hx => ?_⟩
      simp only [Q, R, mem_filter, mem_univ, true_and] at hy hx hx0
      have m1 := pmEntry_match (hprod e x y hx hy) i
      have m0 := pmEntry_match (hprod e x0 y hx0 hy) i
      rw [mem_specified] at hi
      rcases m1 with h | h; · exact absurd h hi
      rcases m0 with h' | h'; · exact absurd h' hi
      rw [h] at h'
      exact Option.some_injective _ h'
    have hinj : Set.InjOn (fun y : PMCol n s => specified y.1) (Q e : Set (PMCol n s)) := by
      intro y1 hy1 y2 hy2 heq0
      have heq : specified y1.1 = specified y2.1 := heq0
      simp only [Finset.mem_coe, Q, mem_filter, mem_univ, true_and] at hy1 hy2
      simp only [R, mem_filter, mem_univ, true_and] at hx0
      have m1 := pmEntry_match (hprod e x0 y1 hx0 hy1)
      have m2 := pmEntry_match (hprod e x0 y2 hx0 hy2)
      apply Subtype.ext
      funext i
      by_cases hi : i ∈ specified y1.1
      · have hi2 : i ∈ specified y2.1 := heq ▸ hi
        rw [mem_specified] at hi hi2
        rcases m1 i with h | h; · exact absurd h hi
        rcases m2 i with h' | h'; · exact absurd h' hi2
        rw [h, h']
      · have hi2 : i ∉ specified y2.1 := heq ▸ hi
        rw [mem_specified, not_not] at hi hi2
        rw [hi, hi2]
    calc (Q e).card ≤ (powersetCard k D).card := card_le_card_of_injOn _ hmaps hinj
      _ = D.card.choose k := card_powersetCard _ _
      _ ≤ c.choose k := Nat.choose_le_choose k hDc
  -- ones
  set ones := (univ : Finset (BinStr n × PMCol n s)).filter fun p => pmEntry p.1 p.2.1 = 1
  have hones : ones.card = 2 ^ n * n.choose k := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    simp_rw [← Finset.card_filter, row_count]
    simp [hk]
  have hA : ones.card ≤ ∑ e, (R e).card * (Q e).card := by
    calc ones.card ≤ (univ.biUnion fun e => R e ×ˢ Q e).card := by
          apply card_le_card
          intro p hp
          simp only [ones, mem_filter, mem_univ, true_and] at hp
          have hne : (C.L * C.R) p.1 p.2 ≠ 0 := (hiff p.1 p.2).2 hp
          rw [Matrix.mul_apply] at hne
          obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
          simp only [mem_biUnion, mem_univ, true_and, mem_product, R, Q, mem_filter]
          exact ⟨e, left_ne_zero_of_mul he, right_ne_zero_of_mul he⟩
      _ ≤ ∑ e, (R e ×ˢ Q e).card := card_biUnion_le
      _ = _ := by simp [card_product]
  have hB : ∀ e, (R e).card * (Q e).card ≤ c.choose k * (R e).card + 2 ^ (n - c) * (Q e).card := by
    intro e
    by_cases hbig : 2 ^ (n - c) ≤ (R e).card
    · have := hQbound e hbig
      calc (R e).card * (Q e).card ≤ (R e).card * c.choose k := Nat.mul_le_mul_left _ this
        _ = c.choose k * (R e).card := by ring
        _ ≤ _ := Nat.le_add_right _ _
    · push Not at hbig
      calc (R e).card * (Q e).card ≤ 2 ^ (n - c) * (Q e).card := Nat.mul_le_mul_right _ hbig.le
        _ ≤ _ := Nat.le_add_left _ _
  have hsumR : ∑ e, (R e).card = ∑ x, C.degLAt x := by
    simp only [R, LinCircuit.degLAt, card_filter]
    exact Finset.sum_comm
  have hsumQ : ∑ e, (Q e).card = ∑ y, C.degRAt y := by
    simp only [Q, LinCircuit.degRAt, card_filter]
    exact Finset.sum_comm
  have hdL : ∑ x, C.degLAt x ≤ 2 ^ n * C.degL := by
    calc ∑ x, C.degLAt x ≤ ∑ _x : BinStr n, C.degL :=
          Finset.sum_le_sum fun x _ => Finset.le_sup (f := C.degLAt) (mem_univ x)
      _ = 2 ^ n * C.degL := by simp
  have hdR : ∑ y, C.degRAt y ≤ Fintype.card (PMCol n s) * C.degR := by
    calc ∑ y, C.degRAt y ≤ ∑ _y : PMCol n s, C.degR :=
          Finset.sum_le_sum fun y _ => Finset.le_sup (f := C.degRAt) (mem_univ y)
      _ = _ := by simp
  rw [← hones]
  calc ones.card ≤ ∑ e, (R e).card * (Q e).card := hA
    _ ≤ ∑ e, (c.choose k * (R e).card + 2 ^ (n - c) * (Q e).card) := Finset.sum_le_sum fun e _ => hB e
    _ = c.choose k * ∑ e, (R e).card + 2 ^ (n - c) * ∑ e, (Q e).card := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := by
        rw [hsumR, hsumQ]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ hdL) (Nat.mul_le_mul_left _ hdR)

/-- Double counting the ones column by column. -/
theorem ones_cols {n : ℕ} {s : ℝ} (k0 : ℕ) (hk0 : ⌊s * n⌋₊ = k0) :
    Fintype.card (PMCol n s) * 2 ^ (n - k0) = 2 ^ n * n.choose k0 := by
  classical
  subst hk0
  have h1 : ((univ : Finset (BinStr n × PMCol n s)).filter fun p => pmEntry p.1 p.2.1 = 1).card
      = 2 ^ n * n.choose ⌊s * n⌋₊ := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    simp_rw [← Finset.card_filter, row_count]
    simp
  have h2 : ((univ : Finset (BinStr n × PMCol n s)).filter fun p => pmEntry p.1 p.2.1 = 1).card
      = Fintype.card (PMCol n s) * 2 ^ (n - ⌊s * n⌋₊) := by
    rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [← Finset.card_filter, col_count]
    simp
  rw [← h1, h2]


lemma floor_half (m : ℕ) : ⌊(1 / 2 : ℝ) * ((2 * m : ℕ) : ℝ)⌋₊ = m := by
  push_cast
  rw [show (1 / 2 : ℝ) * (2 * m) = (m : ℝ) by ring]
  exact Nat.floor_natCast m

/-- For `n = 2m` and every `j ≤ m`: `2^m ≤ 2^j deg_L + 2^{m-j} deg_R`. -/
theorem deg_ineq (m j : ℕ) (hjm : j ≤ m)
    (C : LinCircuit (BinStr (2 * m)) (PMCol (2 * m) (1 / 2 : ℝ)))
    (hC : ComputesOR C (pm (2 * m) (1 / 2 : ℝ))) :
    (2 : ℝ) ^ m ≤ 2 ^ j * (C.degL : ℝ) + 2 ^ (m - j) * (C.degR : ℝ) := by
  have h1 := key_count C hC (m + j) (by omega) m (floor_half m)
  have h2 := ones_cols (n := 2 * m) (s := (1 / 2 : ℝ)) m (floor_half m)
  have h3 := choose_bound m (m - j) j (by omega)
  have e1 : 2 * m - (m + j) = m - j := by omega
  have e2 : 2 * m - m = m := by omega
  rw [e1] at h1
  rw [e2] at h2
  rw [show 2 * m = m + m by ring] at h3
  set B := (2 * m).choose m with hB
  set b := (m + j).choose m
  set Y := Fintype.card (PMCol (2 * m) (1 / 2 : ℝ))
  set t := m - j with ht
  have hP : (2 : ℕ) ^ m = 2 ^ j * 2 ^ t := by rw [← pow_add]; congr 1; omega
  have hBpos : 0 < B := Nat.choose_pos (by omega)
  -- move to ℝ
  have r1 : ((2:ℝ) ^ m * 2 ^ m) * B ≤ b * ((2 ^ m * 2 ^ m) * C.degL) + 2 ^ t * (Y * C.degR) := by
    have : (2:ℕ) ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [← pow_add]; ring_nf
    rw [this] at h1
    exact_mod_cast h1
  have r2 : (Y : ℝ) * 2 ^ m = (2 ^ m * 2 ^ m) * B := by
    have : (2:ℕ) ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [← pow_add]; ring_nf
    rw [this] at h2
    exact_mod_cast h2
  have r3 : (b : ℝ) * 2 ^ t ≤ B := by
    rw [show m + m = 2 * m by ring] at h3
    exact_mod_cast h3
  have rP : (2 : ℝ) ^ m = 2 ^ j * 2 ^ t := by exact_mod_cast hP
  have Ppos : (0:ℝ) < 2 ^ m := by positivity
  have Tpos : (0:ℝ) < 2 ^ t := by positivity
  have Bpos : (0:ℝ) < B := by exact_mod_cast hBpos
  have dLnn : (0:ℝ) ≤ C.degL := Nat.cast_nonneg _
  have dRnn : (0:ℝ) ≤ C.degR := Nat.cast_nonneg _
  have hY : (Y : ℝ) = 2 ^ m * B := by
    have := r2
    field_simp at this
    nlinarith
  rw [hY] at r1
  -- P B ≤ b P dL + T B dR
  have r4 : (2:ℝ) ^ m * B ≤ b * (2 ^ m * C.degL) + 2 ^ t * (B * C.degR) := by
    have : (2:ℝ) ^ m * ((2:ℝ) ^ m * B) ≤ 2 ^ m * (b * (2 ^ m * C.degL) + 2 ^ t * (B * C.degR)) := by
      nlinarith
    exact le_of_mul_le_mul_left this Ppos
  -- multiply by T
  have r5 : (2:ℝ) ^ m * B * 2 ^ t ≤ B * (2 ^ m * C.degL) + 2 ^ t * 2 ^ t * (B * C.degR) := by
    have hb : (b:ℝ) * 2 ^ t * (2 ^ m * C.degL) ≤ B * (2 ^ m * C.degL) :=
      mul_le_mul_of_nonneg_right r3 (by positivity)
    nlinarith
  rw [rP] at r5 ⊢
  -- divide by B T
  have r6 : (B:ℝ) * 2 ^ t * (2 ^ j * 2 ^ t) ≤ B * 2 ^ t * (2 ^ j * C.degL + 2 ^ t * C.degR) := by
    calc (B:ℝ) * 2 ^ t * (2 ^ j * 2 ^ t) = (2 ^ j * 2 ^ t) * B * 2 ^ t := by ring
      _ ≤ _ := r5
      _ = _ := by ring
  exact le_of_mul_le_mul_left r6 (mul_pos Bpos Tpos)

end ORLB

theorem solution (l r : ℝ) (hl : 0 ≤ l) (hr : 0 ≤ r)
    (hcircuits : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ C : LinCircuit (BinStr n) (PMCol n (1 / 2 : ℝ)),
        ComputesOR C (pm n (1 / 2 : ℝ)) ∧
        (C.degL : ℝ) ≤ (2 : ℝ) ^ ((l + ε) * (n : ℝ)) ∧
        (C.degR : ℝ) ≤ (2 : ℝ) ^ ((r + ε) * (n : ℝ))) :
    1 / 2 ≤ l + r := by
  by_contra hcon
  push Not at hcon
  set δ : ℝ := (1 / 2 - l - r) / 4 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  obtain ⟨N, hN⟩ := hcircuits δ hδpos
  set m : ℕ := N + ⌈2 / δ⌉₊ + 1 with hm
  have hmN : N ≤ 2 * m := by omega
  have hδm : 2 ≤ δ * m := by
    have h1 : 2 / δ ≤ (⌈2 / δ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈2 / δ⌉₊ : ℝ) ≤ m := by rw [hm]; push_cast; linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
    have h3 : 2 / δ ≤ m := h1.trans h2
    rw [div_le_iff₀ hδpos] at h3
    linarith
  obtain ⟨C, hOR, hdL, hdR⟩ := hN (2 * m) hmN
  have hcast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
  replace hdL := hdL.trans_eq (by rw [hcast])
  replace hdR := hdR.trans_eq (by rw [hcast])
  set j : ℕ := ⌈(r + 2 * δ) * (2 * m)⌉₊ with hj
  have hj1 : (r + 2 * δ) * (2 * m) ≤ j := Nat.le_ceil _
  have hj2 : (j : ℝ) < (r + 2 * δ) * (2 * m) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hjm : j ≤ m := by
    have : (j : ℝ) ≤ m := by nlinarith
    exact_mod_cast this
  have key := ORLB.deg_ineq m j hjm C hOR
  have two_pos : (0:ℝ) < 2 := by norm_num
  have hJ : (2 : ℝ) ^ j = (2 : ℝ) ^ (j : ℝ) := (Real.rpow_natCast 2 j).symm
  have hT : (2 : ℝ) ^ (m - j) = (2 : ℝ) ^ ((m : ℝ) - j) := by
    rw [← Real.rpow_natCast, Nat.cast_sub hjm]
  have hM : (2 : ℝ) ^ m = (2 : ℝ) ^ (m : ℝ) := (Real.rpow_natCast 2 m).symm
  rw [hJ, hT, hM] at key
  set E : ℝ := (m : ℝ) - 2 * δ * m with hE
  have t1 : (2 : ℝ) ^ (j : ℝ) * C.degL ≤ 2 * 2 ^ E := by
    calc (2 : ℝ) ^ (j : ℝ) * C.degL ≤ 2 ^ (j : ℝ) * 2 ^ ((l + δ) * (2 * m)) :=
          mul_le_mul_of_nonneg_left hdL (by positivity)
      _ = 2 ^ ((j : ℝ) + (l + δ) * (2 * m)) := (Real.rpow_add two_pos _ _).symm
      _ ≤ 2 ^ (1 + E) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [hE]; nlinarith)
      _ = 2 * 2 ^ E := by rw [Real.rpow_add two_pos, Real.rpow_one]
  have t2 : (2 : ℝ) ^ ((m : ℝ) - j) * C.degR ≤ 2 ^ E := by
    calc (2 : ℝ) ^ ((m : ℝ) - j) * C.degR ≤ 2 ^ ((m : ℝ) - j) * 2 ^ ((r + δ) * (2 * m)) :=
          mul_le_mul_of_nonneg_left hdR (by positivity)
      _ = 2 ^ ((m : ℝ) - j + (r + δ) * (2 * m)) := (Real.rpow_add two_pos _ _).symm
      _ ≤ 2 ^ E := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [hE]; nlinarith)
  have t3 : (2 : ℝ) ^ E = 2 ^ (m : ℝ) * 2 ^ (-(2 * δ * m)) := by
    rw [← Real.rpow_add two_pos, hE]; ring_nf
  have t4 : (2 : ℝ) ^ (-(2 * δ * m)) ≤ 2 ^ (-4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have t5 : (2 : ℝ) ^ (-4 : ℝ) = 1 / 16 := by
    rw [Real.rpow_neg (by norm_num)]; norm_num
  have Mpos : (0 : ℝ) < 2 ^ (m : ℝ) := by positivity
  have : (2 : ℝ) ^ (m : ℝ) ≤ 3 * (2 ^ (m : ℝ) * (1 / 16)) := by
    calc (2 : ℝ) ^ (m : ℝ) ≤ 2 * 2 ^ E + 2 ^ E := key.trans (add_le_add t1 t2)
      _ = 3 * (2 ^ (m : ℝ) * 2 ^ (-(2 * δ * m))) := by rw [t3]; ring
      _ ≤ 3 * (2 ^ (m : ℝ) * (1 / 16)) := by
          rw [← t5]; gcongr
  linarith
