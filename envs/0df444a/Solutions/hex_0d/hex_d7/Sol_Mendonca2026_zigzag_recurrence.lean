-- Prove2me | solution 1 for Mendonca2026.zigzag_recurrence
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:50:04.131479+00:00
-- url     : https://prove2.me/submissions/937528df-9ab3-4055-88e5-2fd57c852fcb

import Definitions.hex_81.hex_21.Def_Mendonca2026_Defs
import Mathlib

open Mendonca2026 Finset Equiv

namespace ZigzagSplit

variable {n : ℕ}

private def alt (p : ℕ) (σ : Perm (Fin n)) :=
  ∀ i j : Fin n, i.val + 1 = j.val → (σ i < σ j ↔ i.val % 2 = p)

private noncomputable def alts (n p : ℕ) : Finset (Perm (Fin n)) := by
  classical exact univ.filter (alt p)

private lemma mem_alts (p : ℕ) (σ : Perm (Fin n)) : σ ∈ alts n p ↔ alt p σ := by
  classical simp [alts]

private lemma count_alts (p : ℕ) (hp : p ≤ 1) : #(alts n p) = zigzag n := by
  have h0 : #(alts n 0) = zigzag n := by
    unfold zigzag
    congr 1
    ext σ
    rw [mem_alts, mem_filter, and_iff_right (mem_univ _)]
    constructor
    · intro h i hi
      let j : Fin n := ⟨i.val+1,hi⟩
      have hh := h i j rfl
      split_ifs with he
      · exact hh.mpr he
      · exact lt_of_le_of_ne (not_lt.mp (mt hh.mp he)) (σ.injective.ne (show j ≠ i by simp [j,Fin.ext_iff]))
    · intro h i j e
      have hh := h i (by omega)
      rw [show (⟨i.val+1,by omega⟩ : Fin n) = j from Fin.ext e] at hh
      split at hh <;> grind
  interval_cases p
  · exact h0
  refine Eq.trans ?_ h0
  let r (σ : Perm (Fin n)) := σ.trans Fin.revPerm
  have hr : Function.Involutive r := by intro σ; ext i; simp [r]
  refine card_bijective r hr.bijective ?_
  intro σ
  rw [mem_alts, mem_alts]
  have rev (i j : Fin n) (e : i.val+1 = j.val) : r σ i < r σ j ↔ ¬ σ i < σ j := by
    change (σ i).rev < (σ j).rev ↔ _
    rw [Fin.rev_lt_rev, not_lt]
    exact (lt_iff_le_and_ne.trans (and_iff_left (σ.injective.ne (show j ≠ i by omega))))
  constructor
  · intro h i j e; rw [rev i j e, h i j e]; omega
  · intro h i j e
    have H := h i j e
    rw [rev i j e] at H
    omega

private abbrev Label (k : Fin (n+1)) := {s : Finset (Fin n) // #s = k.val}
private abbrev Block (k : Fin (n+1)) := Label k × Perm (Fin k.val) × Perm (Fin (n-k.val))
private abbrev Code (n : ℕ) := Σ k : Fin (n+1), Block k

private def L (k : Fin (n+1)) (u : Fin k.val) : Fin (n+1) := ⟨u.val,by omega⟩
private def R (k : Fin (n+1)) (u : Fin (n-k.val)) : Fin (n+1) := ⟨k.val+1+u.val,by omega⟩

private lemma positions (k i : Fin (n+1)) :
    (∃ u, i = L k u) ∨ i = k ∨ (∃ u, i = R k u) := by
  rcases lt_trichotomy i k with h|h|h
  · exact .inl ⟨⟨i.val,h⟩,rfl⟩
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨⟨i.val-(k.val+1), by omega⟩, Fin.ext (by simp [R]; omega)⟩)

private lemma compl_size (k : Fin (n+1)) (s : Label k) : #s.valᶜ = n-k.val := by
  rw [card_compl, Fintype.card_fin, s.property]

private def paste (k : Fin (n+1)) (b : Block k) (i : Fin (n+1)) : Fin (n+1) :=
  if hi : i.val < k.val then (b.1.val.orderEmbOfFin b.1.property (b.2.1 ⟨i.val,hi⟩)).succ
  else if hi' : k.val < i.val then
    (b.1.valᶜ.orderEmbOfFin (compl_size k b.1) (b.2.2 ⟨i.val-(k.val+1),by omega⟩)).succ
  else 0

private lemma atL (k : Fin (n+1)) (b : Block k) (u : Fin k.val) :
    paste k b (L k u) = (b.1.val.orderEmbOfFin b.1.property (b.2.1 u)).succ := by
  simp [paste,L]

private lemma atR (k : Fin (n+1)) (b : Block k) (u : Fin (n-k.val)) :
    paste k b (R k u) = (b.1.valᶜ.orderEmbOfFin (compl_size k b.1) (b.2.2 u)).succ := by
  unfold paste
  rw [dif_neg (show ¬ (R k u).val < k.val by simp [R]; omega),
      dif_pos (show k.val < (R k u).val by simp [R]; omega)]
  simp [R]

private lemma atK (k : Fin (n+1)) (b : Block k) : paste k b k = 0 := by simp [paste]

private lemma paste_inj (k : Fin (n+1)) (b : Block k) : Function.Injective (paste k b) := by
  have diff (u : Fin k.val) (v : Fin (n-k.val)) : paste k b (L k u) ≠ paste k b (R k v) := by
    rw [atL,atR]
    intro h
    have e := Fin.succ_injective _ h
    have hm := b.1.val.orderEmbOfFin_mem b.1.property (b.2.1 u)
    rw [e] at hm
    exact (mem_compl.mp (b.1.valᶜ.orderEmbOfFin_mem (compl_size k b.1) (b.2.2 v))) hm
  intro i j h
  rcases positions k i with ⟨u,hi⟩|hi|⟨u,hi⟩ <;> subst i <;>
    rcases positions k j with ⟨v,hj⟩|hj|⟨v,hj⟩ <;> subst j
  · rw [atL,atL] at h
    exact congrArg (L k) (b.2.1.injective ((b.1.val.orderEmbOfFin b.1.property).injective (Fin.succ_injective _ h)))
  · simp [atL,atK] at h
  · exact (diff _ _ h).elim
  · rw [atK,atL] at h; exact (Fin.succ_ne_zero _ h.symm).elim
  · rfl
  · rw [atK,atR] at h; exact (Fin.succ_ne_zero _ h.symm).elim
  · exact (diff _ _ h.symm).elim
  · simp [atR,atK] at h
  · rw [atR,atR] at h
    exact congrArg (R k) (b.2.2.injective ((b.1.valᶜ.orderEmbOfFin (compl_size k b.1)).injective (Fin.succ_injective _ h)))

private noncomputable def decode (c : Code n) : Perm (Fin (n+1)) :=
  Equiv.ofBijective (paste c.1 c.2) ⟨paste_inj _ _,Finite.surjective_of_injective (paste_inj _ _)⟩

private lemma decode_bij : Function.Bijective (decode (n := n)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro ⟨k,s,a,b⟩ ⟨l,t,c,d⟩ h
    have e (i : Fin (n+1)) : paste k (s,a,b) i = paste l (t,c,d) i := DFunLike.congr_fun h i
    have kl := paste_inj l (t,c,d) ((e k).symm.trans ((atK _ _).trans (atK l (t,c,d)).symm))
    subst l
    have el (u : Fin k.val) : s.val.orderEmbOfFin s.property (a u) = t.val.orderEmbOfFin t.property (c u) := by
      have hh := e (L k u)
      rw [atL,atL] at hh
      exact Fin.succ_injective _ hh
    have st : s = t := by
      apply Subtype.ext
      apply eq_of_subset_of_card_le _ (by rw [s.property,t.property])
      intro x hx
      obtain ⟨u,hu⟩ := (s.val.orderIsoOfFin s.property).surjective ⟨x,hx⟩
      obtain ⟨v,rfl⟩ := a.surjective u
      have ex : s.val.orderEmbOfFin s.property (a v) = x := congrArg Subtype.val hu
      rw [← ex,el]
      exact t.val.orderEmbOfFin_mem _ _
    subst t
    have ac : a = c := Equiv.ext fun u => (s.val.orderEmbOfFin s.property).injective (el u)
    have bd : b = d := by
      apply Equiv.ext; intro u
      have hh := e (R k u)
      rw [atR,atR] at hh
      exact (s.valᶜ.orderEmbOfFin (compl_size k s)).injective (Fin.succ_injective _ hh)
    subst c; subst d; rfl
  · rw [Fintype.card_sigma, Fintype.card_perm, Fintype.card_fin]
    trans ∑ _ : Fin (n+1), n.factorial
    · refine sum_congr rfl (fun k _ => ?_)
      simp only [Block, Label, Fintype.card_prod, Fintype.card_perm, Fintype.card_finset_len,
        Fintype.card_fin, ← mul_assoc]
      exact Nat.choose_mul_factorial_mul_factorial (by omega)
    · simp [Nat.factorial_succ]

private lemma pattern (k : Fin (n+1)) (b : Block k) (hn : 1 ≤ n) :
    alt 0 (decode ⟨k,b⟩) ∨ alt 1 (decode ⟨k,b⟩) ↔
      alt (k.val%2) b.2.1 ∧ alt 1 b.2.2 := by
  let σ := decode (n := n) ⟨k,b⟩
  have l (u v : Fin k.val) : σ (L k u) < σ (L k v) ↔ b.2.1 u < b.2.1 v := by
    change paste k b _ < paste k b _ ↔ _
    rw [atL,atL,Fin.succ_lt_succ_iff,OrderEmbedding.lt_iff_lt]
  have r (u v : Fin (n-k.val)) : σ (R k u) < σ (R k v) ↔ b.2.2 u < b.2.2 v := by
    change paste k b _ < paste k b _ ↔ _
    rw [atR,atR,Fin.succ_lt_succ_iff,OrderEmbedding.lt_iff_lt]
  have z : σ k = 0 := atK k b
  have phase (p : ℕ) (hp : p ≤ 1) (h : alt p σ) : p = k.val%2 := by
    by_cases hk : k.val < n
    · exact ((h k ⟨k.val+1,by omega⟩ rfl).mp (by
        have ne := σ.injective.ne (show (⟨k.val+1,by omega⟩ : Fin (n+1)) ≠ k by simp [Fin.ext_iff])
        rw [z] at ne ⊢; exact Fin.pos_of_ne_zero ne)).symm
    · let i : Fin (n+1) := ⟨k.val-1,by omega⟩
      have H := h i k (by simp [i]; omega)
      rw [z] at H
      have ne : (k.val-1)%2 ≠ p := fun e => (Fin.not_lt_zero _ (H.mpr e))
      omega
  constructor
  · intro ha
    have h : alt (k.val%2) σ := by
      rcases ha with h|h
      · rw [← phase 0 (by decide) h]; exact h
      · rw [← phase 1 (by decide) h]; exact h
    constructor
    · intro u v e; rw [← l,h _ _ e]; rfl
    · intro u v e
      rw [← r,h _ _ (by simp [R]; omega)]
      simp only [R]; omega
  · rintro ⟨hl,hr⟩
    have h : alt (k.val%2) σ := by
      intro i j e
      rcases positions k i with ⟨u,hi⟩|hi|⟨u,hi⟩ <;> subst i <;>
        rcases positions k j with ⟨v,hj⟩|hj|⟨v,hj⟩ <;> subst j <;>
        (try simp only [L,R] at e)
      · rw [l,hl u v e]; rfl
      · rw [z]
        have ne (a b : ℕ) (hab : a+1 = b) : a%2 ≠ b%2 := by subst b; omega
        exact iff_of_false (Fin.not_lt_zero _) (ne _ _ e)
      · omega
      · omega
      · omega
      · rw [z,iff_true_intro (rfl : k.val%2 = k.val%2),iff_true]
        exact Fin.pos_of_ne_zero (by rw [← z]; exact σ.injective.ne (by simp [R,Fin.ext_iff]; omega))
      · omega
      · omega
      · rw [r,hr u v (by omega)]; simp only [R]; omega
    rcases (show k.val%2 = 0 ∨ k.val%2 = 1 by omega) with H|H
    · rw [H] at h; exact Or.inl h
    · rw [H] at h; exact Or.inr h
end ZigzagSplit

open ZigzagSplit

theorem solution (n : ℕ) (hn : 1 ≤ n) :
    2 * zigzag (n + 1) = ∑ k ∈ Finset.range (n + 1), n.choose k * zigzag k * zigzag (n - k) := by
  classical
  let T (k : Fin (n+1)) : Finset (Block k) :=
    univ ×ˢ (alts k.val (k.val%2) ×ˢ alts (n-k.val) 1)
  have dis : Disjoint (alts (n+1) 0) (alts (n+1) 1) := by
    refine disjoint_left.mpr ?_
    intro σ h g
    have h0 := (mem_alts _ _).mp h ⟨0,by omega⟩ ⟨1,by omega⟩ rfl
    have h1 := (mem_alts _ _).mp g ⟨0,by omega⟩ ⟨1,by omega⟩ rfl
    exact absurd (h1.mp (h0.mpr rfl)) (by simp)
  have e : #(univ.sigma T) = #(alts (n+1) 0 ∪ alts (n+1) 1) := by
    refine card_bijective decode decode_bij ?_
    rintro ⟨k,b⟩
    simp only [mem_union,mem_alts,mem_sigma,mem_univ,true_and,T,mem_product]
    exact (pattern k b hn).symm
  rw [card_union_of_disjoint dis,count_alts 0 (by decide),count_alts 1 (by decide),← two_mul] at e
  rw [← e,card_sigma,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl (fun k _ => ?_)
  simp only [T,card_product,card_univ,Label,Fintype.card_finset_len,Fintype.card_fin,
    count_alts _ (show k.val%2 ≤ 1 by omega),count_alts 1 (by decide),mul_assoc]
