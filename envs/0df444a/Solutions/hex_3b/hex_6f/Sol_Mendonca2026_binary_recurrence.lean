-- Prove2me | solution 1 for Mendonca2026.binary_recurrence
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:49:56.203051+00:00
-- url     : https://prove2.me/submissions/8dd182c6-688c-467d-9c76-01bacff12630

import Theorems.hex_4e.hex_fb.Thm_Mendonca2026_root_plus
import Theorems.hex_ed.hex_52.Thm_Mendonca2026_val_bounds
import Theorems.hex_01.hex_25.Thm_Mendonca2026_defect_zero
import Mathlib

open Mendonca2026
open Finset hiding val

private lemma pair_count {α : Type} [Fintype α] [DecidableEq α] (d : α → ℕ) (j : ℕ)
    (hj : 1 ≤ j) (C : ℕ → ℕ) (hc : ∀ a, #{x | d x = a} = C a) (hz : C 0 = 1) :
    #{s : Sym α 2 | (s.1.map d).sum = j} = C j +
      (∑ a ∈ (range j).filter (fun a => 1 ≤ a ∧ a < j - a), C a * C (j - a)) +
      (if 2 ∣ j then (C (j / 2) + 1).choose 2 else 0) := by
  classical
  let S : Finset (Sym α 2) := {s : Sym α 2 | (s.1.map d).sum = j}
  let U (s : Sym α 2) := ∃ x y, s.1 = {x,y} ∧ d x < d y
  let I := (range j).filter (fun a => a < j-a)
  let T (a : ℕ) : Finset (α × α) := univ.filter (fun x => d x = a) ×ˢ univ.filter (fun y => d y = j-a)
  have ht : #(I.sigma T) = C j + ∑ a ∈ (range j).filter (fun a => 1 ≤ a ∧ a < j-a), C a * C (j-a) := by
    have hI : I = insert 0 ((range j).filter (fun a => 1 ≤ a ∧ a < j-a)) := by
      ext a; simp [I]; omega
    rw [card_sigma, hI, sum_insert (by simp)]
    simp only [T, card_product, hc, hz, one_mul, Nat.sub_zero]
  have uniq (x y u v : α) (h : ({x,y} : Multiset α) = {u,v}) :
      x = u ∧ y = v ∨ x = v ∧ y = u := by
    have hx : x ∈ ({u,v} : Multiset α) := h ▸ (by simp : x ∈ ({x,y} : Multiset α))
    simp at hx
    rcases hx with rfl | rfl
    · exact Or.inl ⟨rfl, Multiset.singleton_inj.mp ((Multiset.cons_inj_right x).mp h)⟩
    · rw [Multiset.pair_comm u x] at h
      exact Or.inr ⟨rfl, Multiset.singleton_inj.mp ((Multiset.cons_inj_right x).mp h)⟩
  have pairs (s : Sym α 2) (hs : s ∈ S) : ∃ x y, s.1 = {x,y} ∧ d x + d y = j ∧ d x ≤ d y := by
    obtain ⟨x,y,h⟩ := Multiset.card_eq_two.mp s.2
    have e := (mem_filter.mp hs).2
    rw [h] at e
    simp at e
    rcases le_total (d x) (d y) with hxy | hyx
    · exact ⟨x,y,h,e,hxy⟩
    · exact ⟨y,x,h.trans (Multiset.pair_comm x y), (add_comm _ _).trans e,hyx⟩
  rw [← card_filter_add_card_filter_not (s := S) U, ← ht]
  congr 1
  · symm
    refine card_bij (fun p _ => ⟨{p.2.1,p.2.2}, Multiset.card_pair _ _⟩) ?_ ?_ ?_
    · rintro ⟨a,x,y⟩ hp
      simp [I,T] at hp
      refine mem_filter.mpr ⟨?_, x,y,rfl, by omega⟩
      exact mem_filter.mpr ⟨mem_univ _, by simp; omega⟩
    · rintro ⟨a,x,y⟩ hp ⟨b,u,v⟩ hq e
      simp [I,T] at hp hq
      rcases uniq x y u v (congrArg Subtype.val e) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · have : a = b := by omega
        subst b; rfl
      · omega
    · intro s hs
      obtain ⟨hm,x,y,h,hxy⟩ := mem_filter.mp hs
      have e := (mem_filter.mp hm).2
      rw [h] at e
      simp at e
      exact ⟨⟨d x, x,y⟩, by simp [I,T]; omega, Sym.ext h.symm⟩
  · have same (s : Sym α 2) (hs : s ∈ S.filter (fun s => ¬ U s)) :
        ∃ x y, s.1 = {x,y} ∧ d x = j / 2 ∧ d y = j / 2 ∧ 2 ∣ j := by
      obtain ⟨hm,hn⟩ := mem_filter.mp hs
      obtain ⟨x,y,h,e,hxy⟩ := pairs s hm
      have := not_lt.mp (fun he => hn ⟨x,y,h,he⟩)
      exact ⟨x,y,h,by omega,by omega,by omega⟩
    split_ifs with h
    · let B := {x // d x = j/2}
      have hB : Fintype.card B = C (j/2) := (Fintype.card_subtype _).trans (hc _)
      have card : Fintype.card (Sym B 2) = (C (j/2) + 1).choose 2 := by
        rw [Sym.card_sym_eq_multichoose, hB, Nat.multichoose_eq]; rfl
      rw [← card, ← card_univ]
      symm
      refine card_bij (fun b _ => Sym.map Subtype.val b) ?_ ?_ ?_
      · intro b _
        obtain ⟨x,y,e⟩ := Multiset.card_eq_two.mp b.2
        have he : (Sym.map Subtype.val b).1 = {x.val,y.val} := by
          change b.1.map Subtype.val = _
          rw [e]
          simp
        refine mem_filter.mpr ⟨?_, ?_⟩
        · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          rw [he]
          simp [x.property,y.property]; omega
        · rintro ⟨u,v,hp,huv⟩
          rcases uniq _ _ _ _ (he.symm.trans hp) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
            simp [x.property,y.property] at huv
      · exact fun _ _ _ _ e => Sym.ext (Multiset.map_injective Subtype.val_injective (congrArg Subtype.val e))
      · intro s hs
        obtain ⟨x,y,e,hx,hy,_⟩ := same s hs
        refine ⟨⟨{⟨x,hx⟩,⟨y,hy⟩}, Multiset.card_pair _ _⟩,mem_univ _,Sym.ext ?_⟩
        exact e.symm
    · apply card_eq_zero.mpr
      exact eq_empty_iff_forall_notMem.mpr fun s hs => by
        obtain ⟨_,_,_,_,_,he⟩ := same s hs
        exact h he

theorem solution (N j : ℕ) (hj : 1 ≤ j) (hjN : j < 2 ^ N) :
    A 2 (N + 1) j = A 2 N j +
      (∑ a ∈ (Finset.range j).filter (fun a => 1 ≤ a ∧ a < j - a), A 2 N a * A 2 N (j - a)) +
      (if 2 ∣ j then (A 2 N (j / 2) + 1).choose 2 else 0) := by
  let d (x : Cls 2 N) := 2 ^ N - val 2 N x
  have hc (a : ℕ) : #{x | d x = a} = A 2 N a := by
    unfold A
    congr 1
    ext x
    have := (val_bounds 2 N (by decide) x).2
    simp [d]; omega
  rw [← pair_count d j hj (A 2 N) hc (defect_zero 2 N (by decide))]
  have eq (s : Sym (Cls 2 N) 2) : val 2 (N+1) (Op.plus, s) + (2-1) * j = 2 ^ (N+1) ↔ (s.1.map d).sum = j := by
    obtain ⟨x,y,e⟩ := Multiset.card_eq_two.mp s.2
    have := (val_bounds 2 N (by decide) x).2
    have := (val_bounds 2 N (by decide) y).2
    rw [val,e]
    simp [pow_succ,d]; omega
  symm
  refine card_bij (fun s _ => (Op.plus, s)) ?_ ?_ ?_
  · exact fun s h => mem_filter.mpr ⟨mem_univ _, (eq s).mpr (mem_filter.mp h).2⟩
  · exact fun _ _ _ _ h => (Prod.mk.inj h).2
  · rintro ⟨op,s⟩ h
    have H := (mem_filter.mp h).2
    obtain rfl := root_plus 2 N j (by decide) hj hjN op s H
    exact ⟨s, mem_filter.mpr ⟨mem_univ _, (eq s).mp H⟩, rfl⟩
