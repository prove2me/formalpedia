-- Prove2me | solution 1 for HouseAllocLT.LowerBound.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:00:39.331647+00:00
-- url     : https://prove2.me/submissions/8aef9d42-2269-4460-8dd3-5557ca3d1017

import Definitions.hex_00.hex_94.Def_HouseAllocLT_LowerBound_prefixList

open scoped BigOperators
open Classical

namespace HouseAllocLT.LowerBound.AuxL31
open HouseAllocLT.LowerBound

lemma prefixList_classes {n : ℕ} (q : Fin n) (k : ℕ) (hk : k ≤ q.val) (hkn : k < n) :
    (prefixList q).classes k = {⟨k, hkn⟩} := by
  ext a
  simp only [prefixList, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    Fin.ext_iff]
  constructor <;> intro h <;> omega

lemma tcp_eq {n : ℕ} (φ : Mechanism n n) (i : Fin n) (q : Fin n) (R : Profile n n) (k : ℕ)
    (hk : k ≤ q.val) (hkn : k < n) :
    trueClassProb φ i (prefixList q) R k = marginal φ R i ⟨k, hkn⟩ := by
  unfold trueClassProb
  rw [prefixList_classes q k hk hkn, Finset.sum_singleton]

lemma lex_step (r : ℕ) (x y : ℕ → ℝ) (h : LexGE r x y) (k : ℕ) (hk : k < r)
    (hprev : ∀ m < k, x m = y m) : y k ≤ x k := by
  rcases h with h | ⟨m, hm, hlt, hbef⟩
  · exact (h k hk).ge
  · rcases lt_trichotomy m k with hmk | rfl | hmk
    · exact absurd (hprev m hmk) (ne_of_gt hlt)
    · exact hlt.le
    · exact (hbef k hmk).ge

lemma one_dir {n : ℕ} (φ : Mechanism n n) (hφ : IsLTOn φ (prefixDomain n)) (i : Fin n)
    (P : Profile n n) (hP : ∀ k, k ≠ i → P k ∈ prefixDomain n) (q q' : Fin n) (k : ℕ)
    (hkq : k ≤ q.val) (hkn : k < n)
    (hprev : ∀ m (hm : m < k),
      marginal φ (Function.update P i (prefixList q)) i ⟨m, lt_trans hm hkn⟩ =
        marginal φ (Function.update P i (prefixList q')) i ⟨m, lt_trans hm hkn⟩) :
    marginal φ (Function.update P i (prefixList q')) i ⟨k, hkn⟩ ≤
      marginal φ (Function.update P i (prefixList q)) i ⟨k, hkn⟩ := by
  have hdom : ∀ k', Function.update P i (prefixList q) k' ∈ prefixDomain n := by
    intro k'
    by_cases h : k' = i
    · subst h; rw [Function.update_self]; exact Set.mem_range_self q
    · rw [Function.update_of_ne h]; exact hP k' h
  have hlt := hφ _ hdom i (prefixList q') (Set.mem_range_self q')
  rw [Function.update_self, Function.update_idem] at hlt
  have := lex_step _ _ _ hlt k (by show k < q.val + 1; omega) (fun m hm => by
      rw [tcp_eq φ i q _ m (by omega) (lt_trans hm hkn),
        tcp_eq φ i q _ m (by omega) (lt_trans hm hkn)]
      exact hprev m hm)
  rwa [tcp_eq φ i q _ k hkq hkn, tcp_eq φ i q _ k hkq hkn] at this

end HouseAllocLT.LowerBound.AuxL31

open HouseAllocLT.LowerBound HouseAllocLT.LowerBound.AuxL31 in
theorem solution {n : ℕ} (hn : 1 ≤ n) (φ : Mechanism n n)
    (hφ : IsLTOn φ (prefixDomain n)) (i : Fin n) (P : Profile n n)
    (hP : ∀ k, k ≠ i → P k ∈ prefixDomain n)
    (j q q' : Fin n) (hq : j ≤ q) (hq' : j ≤ q') :
    marginal φ (Function.update P i (prefixList q)) i j =
      marginal φ (Function.update P i (prefixList q')) i j := by
  have hjq : j.val ≤ q.val := hq
  have hjq' : j.val ≤ q'.val := hq'
  have key : ∀ k : ℕ, ∀ hk : k ≤ j.val,
      marginal φ (Function.update P i (prefixList q)) i ⟨k, lt_of_le_of_lt hk j.isLt⟩ =
        marginal φ (Function.update P i (prefixList q')) i ⟨k, lt_of_le_of_lt hk j.isLt⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have hkn : k < n := lt_of_le_of_lt hk j.isLt
      apply le_antisymm
      · exact one_dir φ hφ i P hP q' q k (by omega) hkn
          (fun m hm => (ih m hm (by omega)).symm)
      · exact one_dir φ hφ i P hP q q' k (by omega) hkn
          (fun m hm => ih m hm (by omega))
  exact key j.val le_rfl
