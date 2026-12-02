-- Prove2me | solution 1 for Miyadera2026.symmetries
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-02T17:01:20.218766+00:00
-- url     : https://prove2.me/submissions/2d77f0d9-5d77-45ac-aad3-058abb8f537c

import Definitions.hex_12.hex_50.Def_Miyadera2026_Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Rev

namespace Miyadera2026

open Finset Matrix

theorem symmetries (n : ℕ) :
    (∀ ε ∈ adm n, (fun j => !ε j) ∈ adm n ∧ surplus (fun j => !ε j) = -surplus ε) ∧
    (∀ ε ∈ adm n, (fun j => ε j.rev) ∈ adm n ∧ surplus (fun j => ε j.rev) = surplus ε) ∧
    (∀ (w : ℕ → ℝ) (i : Fin n), Dw w n i = Dw w n i.rev) ∧
    (∀ i : Fin n, 2 * ∑ ε ∈ keys n, surplus ε * sgn (ε i) = W n i) := by
  have sgn_not (b : Bool) : sgn (!b) = -sgn b := by
    cases b <;> simp [sgn]
  have flip_adm (ε : Fin n → Bool) (hε : ε ∈ adm n) : (fun j => !ε j) ∈ adm n := by
    simp only [adm, mem_filter, mem_univ, true_and] at hε ⊢
    intro j hj h
    exact hε j hj ⟨Bool.not_inj h.1, Bool.not_inj h.2⟩
  have flip_surplus (ε : Fin n → Bool) : surplus (fun j => !ε j) = -surplus ε := by
    simp [surplus, sgn_not, sum_neg_distrib]
  have rev_adm (ε : Fin n → Bool) (hε : ε ∈ adm n) : (fun j => ε j.rev) ∈ adm n := by
    simp only [adm, mem_filter, mem_univ, true_and] at hε ⊢
    intro j hj h
    let k := (⟨j.val + 2, hj⟩ : Fin n).rev
    have hk : k.val + 2 < n := by
      change n - (j.val + 2 + 1) + 2 < n
      omega
    have h₁ : (⟨k.val + 1, by omega⟩ : Fin n) = (⟨j.val + 1, by omega⟩ : Fin n).rev := by
      apply Fin.ext
      change n - (j.val + 2 + 1) + 1 = n - (j.val + 1 + 1)
      omega
    have h₂ : (⟨k.val + 2, hk⟩ : Fin n) = j.rev := by
      apply Fin.ext
      change n - (j.val + 2 + 1) + 2 = n - (j.val + 1)
      omega
    apply hε k hk
    rw [h₁, h₂]
    exact ⟨h.2.symm, h.1.symm⟩
  have rev_surplus (ε : Fin n → Bool) : surplus (fun j => ε j.rev) = surplus ε := by
    unfold surplus
    exact Fintype.sum_equiv Fin.revPerm (fun j => sgn (ε j.rev))
      (fun j => sgn (ε j)) (fun _ => rfl)
  refine ⟨fun ε hε => ⟨flip_adm ε hε, flip_surplus ε⟩,
    fun ε hε => ⟨rev_adm ε hε, rev_surplus ε⟩, ?_, ?_⟩
  · intro w i
    let rev (ε : Fin n → Bool) (j : Fin n) := ε j.rev
    have rev_keys (ε : Fin n → Bool) (hε : ε ∈ keys n) : rev ε ∈ keys n := by
      rw [keys, mem_filter] at hε ⊢
      exact ⟨rev_adm ε hε.1, by simpa only [rev, rev_surplus] using hε.2⟩
    have rev_rev (ε : Fin n → Bool) : rev (rev ε) = ε := by
      funext j
      exact congrArg ε (Fin.rev_rev j)
    unfold Dw
    refine sum_nbij' rev rev rev_keys rev_keys (fun ε _ => rev_rev ε) (fun ε _ => rev_rev ε) ?_
    intro ε _
    simp [rev, rev_surplus]
  · intro i
    let flip (ε : Fin n → Bool) (j : Fin n) := !ε j
    let negKeys := (adm n).filter (fun ε => surplus ε < 0)
    let term (ε : Fin n → Bool) := surplus ε * sgn (ε i)
    have flip_flip (ε : Fin n → Bool) : flip (flip ε) = ε := by
      funext j
      exact Bool.not_not (ε j)
    have hneg : (∑ ε ∈ negKeys, term ε) = ∑ ε ∈ keys n, term ε := by
      refine sum_nbij' flip flip ?_ ?_ (fun ε _ => flip_flip ε) (fun ε _ => flip_flip ε) ?_
      · intro ε hε
        simp only [negKeys, mem_filter] at hε
        rw [keys, mem_filter]
        refine ⟨flip_adm ε hε.1, ?_⟩
        simp only [flip, flip_surplus]
        omega
      · intro ε hε
        rw [keys, mem_filter] at hε
        simp only [negKeys, mem_filter]
        refine ⟨flip_adm ε hε.1, ?_⟩
        simp only [flip, flip_surplus]
        omega
      · intro ε _
        simp [term, flip, flip_surplus, sgn_not]
    have hnonpos : (∑ ε ∈ negKeys, term ε) =
        ∑ ε ∈ (adm n).filter (fun ε => ¬ 0 < surplus ε), term ε := by
      apply sum_subset
      · intro ε hε
        simp only [negKeys, mem_filter] at hε
        exact mem_filter.mpr ⟨hε.1, by omega⟩
      · intro ε hε hn
        rw [mem_filter] at hε
        have h : ¬ surplus ε < 0 := fun hn' => hn (mem_filter.mpr ⟨hε.1, hn'⟩)
        have hz : surplus ε = 0 := by omega
        simp [term, hz]
    change 2 * (∑ ε ∈ keys n, term ε) = ∑ ε ∈ adm n, term ε
    rw [two_mul, ← sum_filter_add_sum_filter_not (adm n) (fun ε => 0 < surplus ε) term]
    change (∑ ε ∈ keys n, term ε) + (∑ ε ∈ keys n, term ε) =
      (∑ ε ∈ keys n, term ε) + ∑ ε ∈ (adm n).filter (fun ε => ¬ 0 < surplus ε), term ε
    rw [← hnonpos, hneg]

end Miyadera2026

open Finset Matrix Miyadera2026 in
theorem solution (n : ℕ) :
    (∀ ε ∈ adm n, (fun j => !ε j) ∈ adm n ∧ surplus (fun j => !ε j) = -surplus ε) ∧
    (∀ ε ∈ adm n, (fun j => ε j.rev) ∈ adm n ∧ surplus (fun j => ε j.rev) = surplus ε) ∧
    (∀ (w : ℕ → ℝ) (i : Fin n), Dw w n i = Dw w n i.rev) ∧
    (∀ i : Fin n, 2 * ∑ ε ∈ keys n, surplus ε * sgn (ε i) = W n i) :=
  Miyadera2026.symmetries n
