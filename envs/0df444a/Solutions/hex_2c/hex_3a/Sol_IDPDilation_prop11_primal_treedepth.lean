-- Prove2me | solution 1 for IDPDilation.prop11_primal_treedepth
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:54:10.516361+00:00
-- url     : https://prove2.me/submissions/e79d0eb5-8604-4fd0-9ede-c3b27caca883

import Mathlib
import Definitions.hex_4a.hex_1c.Def_IDPDilation_DualTreedepth
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions

namespace IDPDilation.TDAux.PR
open FourBlockIP.FPT

theorem mono_le {ρ τ : Type} [DecidableEq ρ] (A : Matrix ρ τ ℤ) {d : ℕ} {S : Finset ρ}
    (h : DualTDLe A d S) : ∀ k, DualTDLe A (d + k) S := by
  intro k
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have : ∀ {e : ℕ} {S : Finset ρ}, DualTDLe A e S → DualTDLe A (e + 1) S := by
      intro e S h
      induction h with
      | empty d => exact DualTDLe.empty _
      | split d S T hd hS hT hsep _ _ ih1 ih2 => exact DualTDLe.split _ S T hd hS hT hsep ih1 ih2
      | remove d S i hi _ ih => exact DualTDLe.remove _ S i hi ih
    simpa [Nat.add_assoc] using this ih

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)

theorem aug_cast (i : Fin m) (c : Fin n) : augment A i (Fin.castAdd m c) = A i c := by
  simp [augment]

theorem aug_nat (i : Fin m) (k : Fin m) :
    augment A i (Fin.natAdd n k) = if k = i then 1 else 0 := by
  simp [augment, Fin.ext_iff]

theorem idpart (R : Finset (Fin m)) :
    DualTDLe (augment A).transpose 1 (R.map (Fin.natAddEmb n)) := by
  induction R using Finset.induction_on with
  | empty => exact DualTDLe.empty _
  | insert k R hk ih =>
    rw [Finset.map_insert]
    by_cases hR : R = ∅
    · subst hR
      simpa using DualTDLe.remove 0 ∅ (Fin.natAdd n k) (by simp) (DualTDLe.empty 0)
    · have h1 : DualTDLe (augment A).transpose 1 {Fin.natAdd n k} := by
        simpa using DualTDLe.remove 0 ∅ (Fin.natAdd n k) (by simp) (DualTDLe.empty 0)
      have e : insert (Fin.natAdd n k) (R.map (Fin.natAddEmb n)) =
          {Fin.natAdd n k} ∪ R.map (Fin.natAddEmb n) := by
        ext x; simp
      change DualTDLe _ 1 (insert (Fin.natAdd n k) _)
      rw [e]
      refine DualTDLe.split 1 _ _ ?_ (by simp) ?_ ?_ h1 ih
      · simp only [Finset.disjoint_singleton_left, Finset.mem_map]
        rintro ⟨k', hk', e'⟩
        simp only [Fin.natAddEmb_apply] at e'
        exact hk ((Fin.natAdd_inj _).1 e' ▸ hk')
      · obtain ⟨k', hk'⟩ := Finset.nonempty_iff_ne_empty.2 hR
        exact ⟨_, Finset.mem_map_of_mem _ hk'⟩
      · intro x hx y hy i
        simp only [Finset.mem_singleton] at hx
        obtain ⟨k', hk', rfl⟩ := Finset.mem_map.1 hy
        subst hx
        simp only [Matrix.transpose_apply, Fin.natAddEmb_apply, aug_nat]
        have : k ≠ k' := fun e => hk (e ▸ hk')
        by_cases h : k = i
        · subst h; right; simp [Ne.symm this]
        · left; simp [h]

theorem main {d : ℕ} {S : Finset (Fin n)} (h : DualTDLe A.transpose d S) :
    ∀ R : Finset (Fin m), DualTDLe (augment A).transpose (d + 1)
      (S.map (Fin.castAddEmb m) ∪ R.map (Fin.natAddEmb n)) := by
  induction h with
  | empty d =>
    intro R
    simpa [Nat.add_comm] using mono_le _ (idpart A R) d
  | split d S T hd hS hT hsep _ _ ih1 ih2 =>
    intro R
    classical
    let R1 := R.filter (fun k => ∃ c ∈ S, A k c ≠ 0)
    let R2 := R.filter (fun k => ¬ ∃ c ∈ S, A k c ≠ 0)
    have e : (S ∪ T).map (Fin.castAddEmb m) ∪ R.map (Fin.natAddEmb n) =
        (S.map (Fin.castAddEmb m) ∪ R1.map (Fin.natAddEmb n)) ∪
          (T.map (Fin.castAddEmb m) ∪ R2.map (Fin.natAddEmb n)) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, R1, R2]
      constructor
      · rintro ((⟨c, hc | hc, rfl⟩) | ⟨k, hk, rfl⟩)
        · exact Or.inl (Or.inl ⟨c, hc, rfl⟩)
        · exact Or.inr (Or.inl ⟨c, hc, rfl⟩)
        · by_cases hh : ∃ c ∈ S, A k c ≠ 0
          · exact Or.inl (Or.inr ⟨k, ⟨hk, hh⟩, rfl⟩)
          · exact Or.inr (Or.inr ⟨k, ⟨hk, hh⟩, rfl⟩)
      · rintro ((⟨c, hc, rfl⟩ | ⟨k, ⟨hk, _⟩, rfl⟩) | (⟨c, hc, rfl⟩ | ⟨k, ⟨hk, _⟩, rfl⟩))
        · exact Or.inl ⟨c, Or.inl hc, rfl⟩
        · exact Or.inr ⟨k, hk, rfl⟩
        · exact Or.inl ⟨c, Or.inr hc, rfl⟩
        · exact Or.inr ⟨k, hk, rfl⟩
    rw [e]
    refine DualTDLe.split (d + 1) _ _ ?_ ?_ ?_ ?_ (ih1 R1) (ih2 R2)
    · rw [Finset.disjoint_left]
      simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, R1, R2,
        Fin.castAddEmb_apply, Fin.natAddEmb_apply]
      rintro x (⟨c, hc, rfl⟩ | ⟨k, ⟨_, hk⟩, rfl⟩) (⟨c', hc', e'⟩ | ⟨k', ⟨_, hk'⟩, e'⟩)
      · exact Finset.disjoint_left.1 hd hc (Fin.castAdd_inj.1 e' ▸ hc')
      · have := congrArg Fin.val e'; simp at this; omega
      · have := congrArg Fin.val e'; simp at this; omega
      · exact hk' ((Fin.natAdd_inj _).1 e' ▸ hk)
    · exact (hS.map).mono Finset.subset_union_left
    · exact (hT.map).mono Finset.subset_union_left
    · intro x hx y hy i
      simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, R1, R2,
        Fin.castAddEmb_apply, Fin.natAddEmb_apply] at hx hy
      simp only [Matrix.transpose_apply]
      rcases hx with ⟨c, hc, rfl⟩ | ⟨k, ⟨_, hk⟩, rfl⟩ <;>
        rcases hy with ⟨c', hc', rfl⟩ | ⟨k', ⟨_, hk'⟩, rfl⟩
      · simpa [aug_cast] using hsep c hc c' hc' i
      · rw [aug_cast, aug_nat]
        by_cases h : k' = i
        · subst h; left
          first
          | exact hk' c hc
          | (by_contra hne; exact hk' ⟨c, hc, hne⟩)
        · right; simp [h]
      · rw [aug_nat, aug_cast]
        by_cases h : k = i
        · subst h; right
          obtain ⟨c0, hc0, hne⟩ := hk
          rcases hsep c0 hc0 c' hc' k with h0 | h0
          · exact absurd h0 hne
          · simpa using h0
        · left; simp [h]
      · rw [aug_nat, aug_nat]
        have : k ≠ k' := fun e => hk' (e ▸ hk)
        by_cases h : k = i
        · subst h; right; simp [Ne.symm this]
        · left; simp [h]
  | remove d S j hj _ ih =>
    intro R
    have e : (insert j S).map (Fin.castAddEmb m) ∪ R.map (Fin.natAddEmb n) =
        insert (Fin.castAdd m j) (S.map (Fin.castAddEmb m) ∪ R.map (Fin.natAddEmb n)) := by
      rw [Finset.map_insert, Finset.insert_union]; rfl
    rw [e]
    refine DualTDLe.remove (d + 1) _ _ ?_ (ih R)
    simp only [Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply, not_or]
    refine ⟨?_, ?_⟩
    · rintro ⟨c, hc, e'⟩; exact hj (Fin.castAdd_inj.1 e' ▸ hc)
    · rintro ⟨k, _, e'⟩; have := congrArg Fin.val e'; simp at this; omega

theorem augment_primal (d : ℕ) (h : DualTDLe A.transpose d Finset.univ) :
    DualTDLe (augment A).transpose (d + 1) Finset.univ := by
  have := main A h Finset.univ
  convert this using 1
  ext x
  simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply,
    Fin.natAddEmb_apply, true_and, true_iff]
  refine Fin.addCases (fun c => ?_) (fun k => ?_) x
  · exact Or.inl ⟨c, rfl⟩
  · exact Or.inr ⟨k, rfl⟩

theorem col_nnz {ρ τ : Type} [DecidableEq ρ] (A : Matrix ρ τ ℤ) {d : ℕ} {S : Finset ρ}
    (h : DualTDLe A d S) (j : τ) : (S.filter (fun i => A i j ≠ 0)).card ≤ d := by
  induction h with
  | empty d => simp
  | split d S T hd hS hT hsep _ _ ih1 ih2 =>
    by_cases hx : ∃ i ∈ S, A i j ≠ 0
    · obtain ⟨i, hi, hij⟩ := hx
      have hT0 : T.filter (fun i => A i j ≠ 0) = ∅ := by
        apply Finset.filter_eq_empty_iff.2
        intro i' hi'
        rcases hsep i hi i' hi' j with h | h
        · exact absurd h hij
        · simp [h]
      rw [Finset.filter_union, hT0, Finset.union_empty]; exact ih1
    · push_neg at hx
      have hS0 : S.filter (fun i => A i j ≠ 0) = ∅ := by
        apply Finset.filter_eq_empty_iff.2
        intro i hi; simp [hx i hi]
      rw [Finset.filter_union, hS0, Finset.empty_union]; exact ih2
  | remove d S i hi _ ih =>
    rw [Finset.filter_insert]
    split_ifs
    · exact (Finset.card_insert_le _ _).trans (by omega)
    · omega

end IDPDilation.TDAux.PR

open FourBlockIP.FPT IDPDilation in
theorem solution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (d : ℕ)
    (h : DualTDLe A.transpose d Finset.univ) :
    ((Finset.univ : Finset (Fin m × Fin n)).filter (fun ij => A ij.1 ij.2 ≠ 0)).card ≤ d * m ∧
      DualTDLe (augment A).transpose (d + 1) Finset.univ := by
  classical
  refine ⟨?_, IDPDilation.TDAux.PR.augment_primal A d h⟩
  have e : ((Finset.univ : Finset (Fin m × Fin n)).filter (fun ij => A ij.1 ij.2 ≠ 0)).card =
      ∑ i : Fin m, ((Finset.univ : Finset (Fin n)).filter (fun c => A i c ≠ 0)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    simp only [Finset.card_filter]
  rw [e]
  calc ∑ i : Fin m, ((Finset.univ : Finset (Fin n)).filter (fun c => A i c ≠ 0)).card
      ≤ ∑ _i : Fin m, d := Finset.sum_le_sum fun i _ => by
        have hh := IDPDilation.TDAux.PR.col_nnz A.transpose h i
        refine le_trans (le_of_eq ?_) hh
        congr 1
    _ = d * m := by simp [mul_comm]
