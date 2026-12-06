-- Prove2me | solution 1 for TreeEdgeRankPC.lemma_4_8
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-05T22:15:03.455974+00:00
-- url     : https://prove2.me/submissions/66a23381-de0d-40f1-a96c-f9eea8fd81a9

import Mathlib
import Definitions.hex_5e.hex_6d.Def_TreeEdgeRankPC_GreedyAllocation

namespace TreeEdgeRankPC

namespace GreedyProof

/-- Feasibility of a multiset of residuals with the weights `2^0, …, 2^(n-1)`, top weight first.
A residual may be `0`; the top weight goes to some residual, unless all residuals are already `0`. -/
def MF : ℕ → Multiset ℕ → Prop
  | 0, M => ∀ a ∈ M, a = 0
  | n + 1, M => (∀ a ∈ M, a = 0) ∨ ∃ a ∈ M, MF n ((M.erase a).cons (a - 2 ^ n))

theorem mf_zero (M : Multiset ℕ) : MF 0 M ↔ ∀ a ∈ M, a = 0 := Iff.rfl

theorem mf_succ (n : ℕ) (M : Multiset ℕ) :
    MF (n + 1) M ↔ (∀ a ∈ M, a = 0) ∨ ∃ a ∈ M, MF n ((M.erase a).cons (a - 2 ^ n)) := Iff.rfl

theorem mf_of_allZero : ∀ (n : ℕ) (M : Multiset ℕ), (∀ a ∈ M, a = 0) → MF n M
  | 0, _, h => h
  | _ + 1, _, h => Or.inl h

/-- The sum of a feasible multiset is below `2^n`. -/
theorem sum_lt : ∀ (n : ℕ) (M : Multiset ℕ), MF n M → M.sum < 2 ^ n
  | 0, M, h => by
    have : M.sum = 0 := Multiset.sum_eq_zero h
    simp [this]
  | n + 1, M, h => by
    rcases h with h | ⟨a, ha, h⟩
    · have : M.sum = 0 := Multiset.sum_eq_zero h
      rw [this]; positivity
    · have ih := sum_lt n _ h
      rw [Multiset.sum_cons] at ih
      have hM : M.sum = a + (M.erase a).sum := by
        rw [← Multiset.sum_cons, Multiset.cons_erase ha]
      rw [hM, pow_succ]
      omega

/-- Lowering one residual keeps feasibility. -/
theorem mf_lower : ∀ (n : ℕ) (N : Multiset ℕ) (a b : ℕ), b ≤ a → MF n (a ::ₘ N) → MF n (b ::ₘ N)
  | 0, N, a, b, hba, h => by
    intro x hx
    rcases Multiset.mem_cons.1 hx with rfl | hx
    · have := h a (Multiset.mem_cons_self _ _); omega
    · exact h x (Multiset.mem_cons_of_mem hx)
  | n + 1, N, a, b, hba, h => by
    rcases h with h | ⟨c, hc, h⟩
    · left
      intro x hx
      rcases Multiset.mem_cons.1 hx with rfl | hx
      · have := h a (Multiset.mem_cons_self _ _); omega
      · exact h x (Multiset.mem_cons_of_mem hx)
    · right
      by_cases hca : c = a
      · subst hca
        refine ⟨b, Multiset.mem_cons_self _ _, ?_⟩
        rw [Multiset.erase_cons_head] at h ⊢
        exact mf_lower n N _ _ (by omega) h
      · have hcN : c ∈ N := (Multiset.mem_cons.1 hc).resolve_left hca
        refine ⟨c, Multiset.mem_cons_of_mem hcN, ?_⟩
        rw [Multiset.erase_cons_tail_of_mem hcN] at h ⊢
        rw [Multiset.cons_swap] at h ⊢
        exact mf_lower n _ a b hba h

theorem mf_mono (n : ℕ) (M : Multiset ℕ) (h : MF n M) : MF (n + 1) M := by
  by_cases hz : ∀ a ∈ M, a = 0
  · exact Or.inl hz
  · push Not at hz
    obtain ⟨a, ha, _⟩ := hz
    refine Or.inr ⟨a, ha, ?_⟩
    rw [← Multiset.cons_erase ha] at h
    exact mf_lower n _ a _ (Nat.sub_le _ _) h

/-- Adding a zero residual does not change feasibility. -/
theorem mf_cons_zero : ∀ (n : ℕ) (M : Multiset ℕ), MF n (0 ::ₘ M) ↔ MF n M
  | 0, M => by
    simp only [mf_zero, Multiset.mem_cons, forall_eq_or_imp, true_and]
  | n + 1, M => by
    constructor
    · rintro (h | ⟨a, ha, h⟩)
      · exact Or.inl fun x hx => h x (Multiset.mem_cons_of_mem hx)
      · by_cases ha0 : a = 0
        · subst ha0
          rw [Multiset.erase_cons_head, Nat.zero_sub] at h
          exact mf_mono n M ((mf_cons_zero n M).1 h)
        · have haM : a ∈ M := (Multiset.mem_cons.1 ha).resolve_left ha0
          right
          refine ⟨a, haM, ?_⟩
          rw [Multiset.erase_cons_tail_of_mem haM, Multiset.cons_swap] at h
          exact (mf_cons_zero n _).1 h
    · rintro (h | ⟨a, ha, h⟩)
      · left
        intro x hx
        rcases Multiset.mem_cons.1 hx with rfl | hx
        · rfl
        · exact h x hx
      · right
        refine ⟨a, Multiset.mem_cons_of_mem ha, ?_⟩
        by_cases ha0 : a = 0
        · subst ha0
          rw [Multiset.erase_cons_head, Nat.zero_sub]
          have : (M.erase 0).cons (0 - 2 ^ n) = M := by
            rw [Nat.zero_sub]; exact Multiset.cons_erase ha
          rw [this] at h
          exact (mf_cons_zero n M).2 h
        · rw [Multiset.erase_cons_tail_of_mem ha, Multiset.cons_swap]
          exact (mf_cons_zero n _).2 h

theorem mf_add_filter (n : ℕ) (N : Multiset ℕ) :
    ∀ P : Multiset ℕ, MF n (P + N.filter (0 < ·)) ↔ MF n (P + N) := by
  induction N using Multiset.induction_on with
  | empty => intro P; simp
  | cons a N ih =>
    intro P
    by_cases ha : 0 < a
    · rw [Multiset.filter_cons_of_pos _ ha, Multiset.add_cons, Multiset.add_cons,
        ← Multiset.cons_add, ← Multiset.cons_add]
      exact ih _
    · have ha0 : a = 0 := by omega
      subst ha0
      rw [Multiset.filter_cons_of_neg _ ha, Multiset.add_cons, mf_cons_zero]
      exact ih P

theorem mf_filter (n : ℕ) (M : Multiset ℕ) : MF n (M.filter (0 < ·)) ↔ MF n M := by
  have := mf_add_filter n M 0
  simpa using this

/-! ### One clock of the greedy procedure -/

def Pos (M : Multiset ℕ) : Prop := ∀ a ∈ M, 0 < a

theorem countP_mul_le (w : ℕ) (M : Multiset ℕ) :
    M.countP (w ≤ ·) * w ≤ M.sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    rw [Multiset.countP_cons, Multiset.sum_cons]
    by_cases h : w ≤ a
    · simp only [h, if_true]; nlinarith
    · simp only [h, if_false, add_zero]; omega

theorem sup_mem (M : Multiset ℕ) (hM : M ≠ 0) : M.sup ∈ M := by
  induction M using Multiset.induction_on with
  | empty => exact absurd rfl hM
  | cons a M ih =>
    rw [Multiset.sup_cons]
    by_cases hM0 : M = 0
    · subst hM0; simp
    · rcases le_total a M.sup with h | h
      · rw [sup_eq_right.2 h]; exact Multiset.mem_cons_of_mem (ih hM0)
      · rw [sup_eq_left.2 h]; exact Multiset.mem_cons_self _ _

theorem greedyStep_pos (e : ℕ) (M M' : Multiset ℕ) (hM : Pos M)
    (h : greedyStep e M = some M') : Pos M' := by
  unfold greedyStep at h
  split_ifs at h with h1 h2
  · cases h
    intro a ha
    exact (Multiset.mem_filter.1 ha).2
  · cases h
    intro a ha
    exact hM a (Multiset.mem_of_mem_erase ha)

/-- One clock: feasibility with `n + 1` weights is feasibility after the greedy step. -/
theorem step (n : ℕ) (M : Multiset ℕ) (hM : Pos M) :
    MF (n + 1) M ↔ ∃ M', greedyStep n M = some M' ∧ MF n M' := by
  have hw : 0 < 2 ^ n := by positivity
  have hnz : ¬ (∀ a ∈ M, a = 0) → True := fun _ => trivial
  unfold greedyStep
  split_ifs with h1 h2
  · -- reject
    simp only [false_and, exists_false, iff_false]
    intro hf
    have hs := sum_lt _ _ hf
    rcases h1 with h1 | h1
    · obtain ⟨a, ha, hle⟩ := Multiset.countP_pos.1 (by omega : 0 < M.countP (2 ^ (n + 1) ≤ ·))
      have := Multiset.le_sum_of_mem ha
      omega
    · have := countP_mul_le (2 ^ n) M
      rw [pow_succ] at hs
      nlinarith
  · -- subtract
    simp only [Option.some.injEq, exists_eq_left']
    rw [mf_filter]
    push Not at h1
    obtain ⟨a, ha, hwa⟩ := Multiset.countP_pos.1 (by omega : 0 < M.countP (2 ^ n ≤ ·))
    have hrest : ∀ b ∈ M.erase a, b < 2 ^ n := by
      have hc := h2
      rw [← Multiset.cons_erase ha, Multiset.countP_cons, if_pos hwa] at hc
      have h0 : (M.erase a).countP (2 ^ n ≤ ·) = 0 := by omega
      intro b hb
      have := (Multiset.countP_eq_zero.1 h0) b hb
      omega
    have hmap : M.map (fun r => if 2 ^ n ≤ r then r - 2 ^ n else r) =
        (M.erase a).cons (a - 2 ^ n) := by
      conv_lhs => rw [← Multiset.cons_erase ha]
      rw [Multiset.map_cons, if_pos hwa]
      congr 1
      conv_rhs => rw [← Multiset.map_id (M.erase a)]
      apply Multiset.map_congr rfl
      intro b hb
      rw [if_neg (by have := hrest b hb; omega)]
      rfl
    rw [hmap]
    constructor
    · rintro (hz | ⟨b, hb, hf⟩)
      · have := hz a ha; omega
      · by_cases hba : b = a
        · subst hba; exact hf
        · exfalso
          have hs := sum_lt _ _ hf
          have hmem : a ∈ (M.erase b).cons (b - 2 ^ n) :=
            Multiset.mem_cons_of_mem ((Multiset.mem_erase_of_ne (Ne.symm hba)).2 ha)
          have := Multiset.le_sum_of_mem hmem
          omega
    · intro hf
      exact Or.inr ⟨a, ha, hf⟩
  · -- cover
    simp only [Option.some.injEq, exists_eq_left']
    have hc0 : M.countP (2 ^ n ≤ ·) = 0 := by omega
    have hlt : ∀ b ∈ M, b < 2 ^ n := by
      intro b hb
      have := (Multiset.countP_eq_zero.1 hc0) b hb
      omega
    by_cases hM0 : M = 0
    · subst hM0
      simp only [Multiset.sup_zero, Multiset.erase_zero]
      exact ⟨fun _ => mf_of_allZero _ _ (by simp), fun _ => Or.inl (by simp)⟩
    · have hm := sup_mem M hM0
      constructor
      · rintro (hz | ⟨b, hb, hf⟩)
        · exfalso
          obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hM0
          have := hz x hx; have := hM x hx; omega
        · have hb0 : b - 2 ^ n = 0 := by have := hlt b hb; omega
          rw [hb0, mf_cons_zero] at hf
          by_cases hbm : b = M.sup
          · rw [← hbm]; exact hf
          · have hmem : M.sup ∈ M.erase b := (Multiset.mem_erase_of_ne (Ne.symm hbm)).2 hm
            rw [← Multiset.cons_erase hmem] at hf
            have hmem' : b ∈ M.erase M.sup := (Multiset.mem_erase_of_ne hbm).2 hb
            rw [← Multiset.cons_erase hmem', Multiset.erase_comm]
            exact mf_lower n _ _ _ (Multiset.le_sup hb) hf
      · intro hf
        refine Or.inr ⟨M.sup, hm, ?_⟩
        have : M.sup - 2 ^ n = 0 := by have := hlt _ hm; omega
        rw [this, mf_cons_zero]
        exact hf

theorem run_iff : ∀ (n : ℕ) (M : Multiset ℕ), Pos M →
    (MF n M ↔ runClocksN n (n - 1) M = some 0)
  | 0, M, hM => by
    rw [mf_zero]
    simp only [runClocksN, Option.some.injEq]
    constructor
    · intro h
      exact Multiset.eq_zero_of_forall_notMem fun a ha => by
        have := h a ha; have := hM a ha; omega
    · rintro rfl; simp
  | n + 1, M, hM => by
    rw [step n M hM]
    simp only [runClocksN, Nat.add_sub_cancel, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨M', h1, h2⟩
      exact ⟨M', h1, (run_iff n M' (greedyStep_pos _ _ _ hM h1)).1 h2⟩
    · rintro ⟨M', h1, h2⟩
      exact ⟨M', h1, (run_iff n M' (greedyStep_pos _ _ _ hM h1)).2 h2⟩

theorem runClocksN_snoc : ∀ (n e : ℕ) (M : Multiset ℕ),
    runClocksN (n + 1) e M = (runClocksN n e M).bind (greedyStep (e - n))
  | 0, e, M => by
    simp [runClocksN]
  | n + 1, e, M => by
    have h1 : runClocksN (n + 1) e M = (greedyStep e M).bind (runClocksN n (e - 1)) := rfl
    have h2 : runClocksN (n + 1 + 1) e M =
        (greedyStep e M).bind (runClocksN (n + 1) (e - 1)) := rfl
    rw [h2, h1, Option.bind_assoc]
    congr 1
    funext M'
    rw [runClocksN_snoc n (e - 1) M', Nat.sub_sub, Nat.add_comm 1 n]

theorem runClocksN_pos : ∀ (n e : ℕ) (M M' : Multiset ℕ), Pos M →
    runClocksN n e M = some M' → Pos M'
  | 0, _, M, M', hM, h => by
    simp only [runClocksN, Option.some.injEq] at h; subst h; exact hM
  | n + 1, e, M, M', hM, h => by
    simp only [runClocksN, Option.bind_eq_some_iff] at h
    obtain ⟨M1, h1, h2⟩ := h
    exact runClocksN_pos n _ M1 M' (greedyStep_pos _ _ _ hM h1) h2

theorem greedyStep_zero (M M' : Multiset ℕ) (hM : Pos M) (h : greedyStep 0 M = some M') :
    M' = 0 := by
  unfold greedyStep at h
  split_ifs at h with h1 h2
  · cases h
    push Not at h1
    have hcard : M.countP (2 ^ 0 ≤ ·) = Multiset.card M :=
      Multiset.countP_eq_card.2 fun a ha => by simp only [pow_zero]; exact hM a ha
    rw [hcard] at h2
    obtain ⟨a, rfl⟩ := Multiset.card_eq_one.1 h2
    have ha : a < 2 := by
      have hc := Nat.lt_one_iff.1 h1.1
      have := Multiset.countP_eq_zero.1 hc a (Multiset.mem_singleton_self a)
      simp at this
      omega
    have ha1 : 0 < a := hM a (Multiset.mem_singleton_self a)
    have : a = 1 := by omega
    subst this
    simp
  · cases h
    push Not at h1
    have hcard : M.countP (2 ^ 0 ≤ ·) = Multiset.card M :=
      Multiset.countP_eq_card.2 fun a ha => by simp only [pow_zero]; exact hM a ha
    have hM0 : M = 0 := by
      rw [← Multiset.card_eq_zero]; omega
    subst hM0
    simp

theorem isSome_iff (K : ℕ) (hK : 1 ≤ K) (M : Multiset ℕ) (hM : Pos M) :
    (runClocksN K (K - 1) M).isSome = true ↔ runClocksN K (K - 1) M = some 0 := by
  constructor
  · intro h
    obtain ⟨M', hM'⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
    rw [hM']
    rw [runClocksN_snoc, Option.bind_eq_some_iff] at hM'
    obtain ⟨M1, h1, h2⟩ := hM'
    simp only [Nat.add_sub_cancel, Nat.sub_self] at h2
    rw [greedyStep_zero M1 M' (runClocksN_pos _ _ _ _ hM h1) h2]
  · intro h; rw [h]; rfl

/-! ### From partitions to the multiset recursion -/

def GF (n d : ℕ) (r : Fin d → ℕ) : Prop :=
  ∃ σ : Fin n → Fin d, ∀ j, r j ≤ ∑ x ∈ Finset.univ.filter (fun x => σ x = j), 2 ^ (x : ℕ)

theorem sum_split {n d : ℕ} (σ : Fin (n + 1) → Fin d) (j : Fin d) :
    (∑ x ∈ Finset.univ.filter (fun x => σ x = j), 2 ^ (x : ℕ)) =
      (∑ x ∈ Finset.univ.filter (fun x : Fin n => σ x.castSucc = j), 2 ^ (x : ℕ)) +
        if σ (Fin.last n) = j then 2 ^ n else 0 := by
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc]
  simp

theorem gf_succ (n d : ℕ) (r : Fin d → ℕ) :
    GF (n + 1) d r ↔ ∃ j, GF n d (Function.update r j (r j - 2 ^ n)) := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ (Fin.last n), fun x => σ x.castSucc, fun j => ?_⟩
    have := hσ j
    rw [sum_split] at this
    by_cases hj : j = σ (Fin.last n)
    · subst hj
      rw [Function.update_self]
      rw [if_pos rfl] at this
      beta_reduce
      omega
    · rw [Function.update_of_ne hj]
      rw [if_neg (Ne.symm hj), add_zero] at this
      exact this
  · rintro ⟨j0, σ, hσ⟩
    refine ⟨Fin.snoc (α := fun _ => Fin d) σ j0, fun j => ?_⟩
    rw [sum_split]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have := hσ j
    by_cases hj : j = j0
    · subst hj
      rw [Function.update_self] at this
      rw [if_pos rfl]
      omega
    · rw [Function.update_of_ne hj] at this
      rw [if_neg (Ne.symm hj), add_zero]
      exact this

theorem map_univ_erase {d : ℕ} (r : Fin d → ℕ) (j : Fin d) :
    Finset.univ.val.map r = r j ::ₘ (Finset.univ.val.erase j).map r := by
  have hj : j ∈ (Finset.univ : Finset (Fin d)).val := Finset.mem_univ j
  conv_lhs => rw [← Multiset.cons_erase hj]
  rw [Multiset.map_cons]

theorem map_update {d : ℕ} (r : Fin d → ℕ) (j : Fin d) (v : ℕ) :
    Finset.univ.val.map (Function.update r j v) =
      ((Finset.univ.val.map r).erase (r j)).cons v := by
  rw [map_univ_erase (Function.update r j v) j, map_univ_erase r j, Multiset.erase_cons_head,
    Function.update_self]
  congr 1
  apply Multiset.map_congr rfl
  intro i hi
  have hij : i ≠ j := by
    intro h
    subst h
    exact (Multiset.Nodup.notMem_erase Finset.univ.nodup) hi
  exact Function.update_of_ne hij _ _

theorem gf_iff : ∀ (n d : ℕ) (r : Fin d → ℕ), 0 < d →
    (GF n d r ↔ MF n (Finset.univ.val.map r))
  | 0, d, r, hd => by
    rw [mf_zero]
    constructor
    · rintro ⟨σ, hσ⟩ a ha
      obtain ⟨j, _, rfl⟩ := Multiset.mem_map.1 ha
      have := hσ j
      simpa using this
    · intro h
      refine ⟨Fin.elim0, fun j => ?_⟩
      have := h (r j) (Multiset.mem_map_of_mem _ (Finset.mem_univ j))
      omega
  | n + 1, d, r, hd => by
    rw [gf_succ, mf_succ]
    constructor
    · rintro ⟨j, hj⟩
      right
      refine ⟨r j, Multiset.mem_map_of_mem _ (Finset.mem_univ j), ?_⟩
      rw [← map_update]
      exact (gf_iff n d _ hd).1 hj
    · rintro (hz | ⟨a, ha, hf⟩)
      · refine ⟨⟨0, hd⟩, fun _ => ⟨0, hd⟩, fun j => ?_⟩
        have hzero : ∀ i, r i = 0 := fun i =>
          hz (r i) (Multiset.mem_map_of_mem _ (Finset.mem_univ i))
        by_cases hj : j = ⟨0, hd⟩
        · subst hj; simp [hzero]
        · rw [Function.update_of_ne hj, hzero]; exact Nat.zero_le _
      · obtain ⟨j, _, rfl⟩ := Multiset.mem_map.1 ha
        refine ⟨j, (gf_iff n d _ hd).2 ?_⟩
        rw [map_update]
        exact hf

end GreedyProof

open GreedyProof in
theorem lemma_4_8 (K : ℕ) (q : List ℕ) (h : GAValid K q) :
    GAFeasible K q ↔ (greedyRun K q).isSome = true := by
  obtain ⟨hK, hq, hpos⟩ := h
  have hd : 0 < q.length := List.length_pos_of_ne_nil hq
  have hM : Pos (q : Multiset ℕ) := fun a ha => hpos a (Multiset.mem_coe.1 ha)
  have hmap : Finset.univ.val.map (fun j : Fin q.length => q[j]) = (q : Multiset ℕ) := by
    rw [Fin.univ_val_map]
    exact congrArg _ List.ofFn_getElem
  have h1 : GAFeasible K q ↔ GF K q.length (fun j => q[j]) := Iff.rfl
  rw [h1, gf_iff K _ _ hd, hmap, run_iff K _ hM, greedyRun, isSome_iff K hK _ hM]

end TreeEdgeRankPC

open TreeEdgeRankPC in
theorem solution (K : ℕ) (q : List ℕ) (h : GAValid K q) :
    GAFeasible K q ↔ (greedyRun K q).isSome = true :=
  TreeEdgeRankPC.lemma_4_8 K q h
