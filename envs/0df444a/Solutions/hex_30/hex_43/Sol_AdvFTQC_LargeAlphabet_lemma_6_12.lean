-- Prove2me | solution 1 for AdvFTQC.LargeAlphabet.lemma_6_12
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:52:04.139035+00:00
-- url     : https://prove2.me/submissions/ca02abfc-fc24-4766-85d6-e79794e5ef35

import Mathlib
import Definitions.hex_dc.hex_7a.Def_AdvFTQC_LargeAlphabet_Compilation

open scoped BigOperators Matrix

open Equiv

abbrev Cube (s : ℕ) := Fin s → Fin 2

namespace Benes

lemma f2_add_self : ∀ u : Fin 2, u + u = 0 := by decide
lemma f2_cases : ∀ u : Fin 2, u = 0 ∨ u = 1 := by decide
lemma f2_ne : ∀ u v : Fin 2, u ≠ v → u + v = 1 := by decide
lemma f2_one_add_ne : ∀ u : Fin 2, 1 + u ≠ u := by decide

/-- switch map -/
def sw {s : ℕ} (c : Cube s → Fin 2) (x : Cube (s+1)) : Cube (s+1) :=
  Fin.cons (x 0 + c (Fin.tail x)) (Fin.tail x)

/-- block permutation -/
def Phi {s : ℕ} (τ : Fin 2 → Perm (Cube s)) : Perm (Cube (s+1)) where
  toFun x := Fin.cons (x 0) (τ (x 0) (Fin.tail x))
  invFun x := Fin.cons (x 0) ((τ (x 0)).symm (Fin.tail x))
  left_inv x := by
    simp only [Fin.cons_zero, Fin.tail_cons, Equiv.symm_apply_apply]
    exact Fin.cons_self_tail x
  right_inv x := by
    simp only [Fin.cons_zero, Fin.tail_cons, Equiv.apply_symm_apply]
    exact Fin.cons_self_tail x

lemma Phi_apply {s : ℕ} (τ : Fin 2 → Perm (Cube s)) (x : Cube (s+1)) :
    Phi τ x = Fin.cons (x 0) (τ (x 0) (Fin.tail x)) := rfl

lemma Phi_mul {s : ℕ} (τ τ' : Fin 2 → Perm (Cube s)) : Phi (τ * τ') = Phi τ * Phi τ' := by
  ext x : 1
  simp [Phi_apply, Perm.mul_apply]

lemma Phi_one {s : ℕ} : Phi (1 : Fin 2 → Perm (Cube s)) = 1 := by
  ext x : 1
  simp [Phi_apply, Fin.cons_self_tail]

lemma block_eq_Phi {s : ℕ} (π : Perm (Cube (s+1))) (h : ∀ x, π x 0 = x 0) :
    ∃ τ, π = Phi τ := by
  have h' : ∀ y, π.symm y 0 = y 0 := by
    intro y; have := h (π.symm y); simp at this; exact this.symm
  refine ⟨fun b => ⟨fun a => Fin.tail (π (Fin.cons b a)), fun a => Fin.tail (π.symm (Fin.cons b a)),
    ?_, ?_⟩, ?_⟩
  · intro a
    have e : (Fin.cons b (Fin.tail (π (Fin.cons b a))) : Cube (s+1)) = π (Fin.cons b a) := by
      conv_rhs => rw [← Fin.cons_self_tail (π (Fin.cons b a))]
      rw [h]; simp
    simp only [e, Equiv.symm_apply_apply, Fin.tail_cons]
  · intro a
    have e : (Fin.cons b (Fin.tail (π.symm (Fin.cons b a))) : Cube (s+1)) = π.symm (Fin.cons b a) := by
      conv_rhs => rw [← Fin.cons_self_tail (π.symm (Fin.cons b a))]
      rw [h']; simp
    simp only [e, Equiv.apply_symm_apply, Fin.tail_cons]
  · ext x : 1
    rw [Phi_apply]
    conv_lhs => rw [← Fin.cons_self_tail (π x)]
    rw [h]
    congr 1
    show _ = Fin.tail (π (Fin.cons (x 0) (Fin.tail x)))
    rw [Fin.cons_self_tail]

lemma route {s : ℕ} (π : Perm (Cube (s+1))) :
    ∃ c₁ c₂ : Cube s → Fin 2, ∀ x, sw c₂ (π (sw c₁ x)) 0 = x 0 := by
  classical
  let t : Cube s → Finset (Cube s) := fun a =>
    {Fin.tail (π (Fin.cons 0 a)), Fin.tail (π (Fin.cons 1 a))}
  have hall : ∀ S : Finset (Cube s), S.card ≤ (S.biUnion t).card := by
    intro S
    have h1 : (S ×ˢ (Finset.univ : Finset (Fin 2))).card ≤
        ((Finset.univ : Finset (Fin 2)) ×ˢ (S.biUnion t)).card := by
      refine Finset.card_le_card_of_injOn
        (fun p => ((π (Fin.cons p.2 p.1)) 0, Fin.tail (π (Fin.cons p.2 p.1)))) ?_ ?_
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_biUnion] at hp ⊢
        refine ⟨p.1, hp.1, ?_⟩
        rcases f2_cases p.2 with h | h <;> simp [t, h]
      · intro p _ q _ hpq
        simp only [Prod.mk.injEq] at hpq
        have : π (Fin.cons p.2 p.1) = π (Fin.cons q.2 q.1) := by
          rw [← Fin.cons_self_tail (π (Fin.cons p.2 p.1)), ← Fin.cons_self_tail (π (Fin.cons q.2 q.1)),
            hpq.1, hpq.2]
        have := π.injective this
        rw [Fin.cons_inj] at this
        exact Prod.ext this.2 this.1
    simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h1
    omega
  obtain ⟨f, hfi, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  have hfb : Function.Bijective f := hfi.bijective_of_finite
  let fe := Equiv.ofBijective f hfb
  let β : Cube s → Fin 2 := fun a => if Fin.tail (π (Fin.cons 0 a)) = f a then 0 else 1
  have hβ : ∀ a, Fin.tail (π (Fin.cons (β a) a)) = f a := by
    intro a
    have := hft a
    simp only [t, Finset.mem_insert, Finset.mem_singleton] at this
    by_cases h0 : Fin.tail (π (Fin.cons 0 a)) = f a
    · simp [β, h0]
    · simp only [β, h0, if_false]
      rcases this with h | h
      · exact absurd h.symm h0
      · exact h.symm
  refine ⟨β, fun a' => π (Fin.cons (β (fe.symm a')) (fe.symm a')) 0, ?_⟩
  intro x
  have hx : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
  set b := x 0
  set a := Fin.tail x
  rw [hx]
  simp only [sw, Fin.cons_zero, Fin.tail_cons]
  set z := π (Fin.cons (b + β a) a)
  rcases f2_cases b with hb | hb
  · -- routed through subnetwork 0
    have hz : z = π (Fin.cons (β a) a) := by simp [z, hb]
    have ht : Fin.tail z = f a := by rw [hz, hβ]
    have hfa : fe.symm (Fin.tail z) = a := by
      rw [ht]; exact fe.symm_apply_apply a
    rw [hfa, ← hz, hb, f2_add_self]
  · set a' := fe.symm (Fin.tail z)
    have hw : Fin.tail (π (Fin.cons (β a') a')) = Fin.tail z := by
      rw [hβ]; exact fe.apply_symm_apply _
    rw [hb]
    have hne : z 0 ≠ π (Fin.cons (β a') a') 0 := by
      intro heq
      have : z = π (Fin.cons (β a') a') := by
        rw [← Fin.cons_self_tail z, ← Fin.cons_self_tail (π (Fin.cons (β a') a')), heq, hw]
      have := π.injective this
      rw [Fin.cons_inj] at this
      obtain ⟨h1, h2⟩ := this
      rw [← h2, hb] at h1
      exact f2_one_add_ne _ h1
    exact f2_ne _ _ hne


def layerPerm {X : Type} [DecidableEq X] (l : List (X × X)) : Perm X :=
  (l.map fun p => swap p.1 p.2).prod

def circ {X : Type} [DecidableEq X] (Ls : List (List (X × X))) : Perm X :=
  Ls.foldl (fun acc l => layerPerm l * acc) 1

lemma circ_foldl {X : Type} [DecidableEq X] (Ls : List (List (X × X))) (acc : Perm X) :
    Ls.foldl (fun acc l => layerPerm l * acc) acc = circ Ls * acc := by
  induction Ls generalizing acc with
  | nil => simp [circ]
  | cons l Ls ih =>
    simp only [List.foldl_cons, circ]
    rw [ih, ih (layerPerm l * 1), mul_one, mul_assoc]

lemma circ_cons {X : Type} [DecidableEq X] (l : List (X × X)) (Ls : List (List (X × X))) :
    circ (l :: Ls) = circ Ls * layerPerm l := by
  rw [circ, List.foldl_cons, circ_foldl, mul_one]

lemma circ_append {X : Type} [DecidableEq X] (L₁ L₂ : List (List (X × X))) :
    circ (L₁ ++ L₂) = circ L₂ * circ L₁ := by
  rw [circ, List.foldl_append, circ_foldl]; rfl

noncomputable def swList {s : ℕ} (c : Cube s → Fin 2) : List (Cube (s+1) × Cube (s+1)) :=
  (Finset.univ.filter (fun a => c a = 1)).toList.map (fun a => (Fin.cons 0 a, Fin.cons 1 a))

lemma layerPerm_sw_aux {s : ℕ} (l : List (Cube s)) (hl : l.Nodup) (x : Cube (s+1)) :
    layerPerm (l.map (fun a => ((Fin.cons 0 a : Cube (s+1)), (Fin.cons 1 a : Cube (s+1))))) x =
      if Fin.tail x ∈ l then Fin.cons (x 0 + 1) (Fin.tail x) else x := by
  induction l with
  | nil => simp [layerPerm]
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    have ih' := ih hl.2
    simp only [layerPerm, List.map_cons, List.prod_cons, Perm.mul_apply] at ih' ⊢
    rw [ih']
    by_cases hx : Fin.tail x = a
    · have hn : Fin.tail x ∉ l := hx ▸ hl.1
      simp only [hn, if_false, List.mem_cons, hx, true_or, if_true]
      rw [← Fin.cons_self_tail x, hx]
      rcases f2_cases (x 0) with h | h <;> simp [h, hl.1, swap_apply_left, swap_apply_right]
    · simp only [List.mem_cons, hx, false_or]
      have hne : ∀ y : Cube (s+1), Fin.tail y ≠ a → swap (Fin.cons 0 a : Cube (s+1)) (Fin.cons 1 a) y = y := by
        intro y hy
        apply swap_apply_of_ne_of_ne
        · intro h; apply hy; rw [h]; simp
        · intro h; apply hy; rw [h]; simp
      split_ifs with h
      · apply hne; simpa using hx
      · exact hne x hx

lemma layerPerm_swList {s : ℕ} (c : Cube s → Fin 2) (x : Cube (s+1)) :
    layerPerm (swList c) x = sw c x := by
  rw [swList, layerPerm_sw_aux _ (Finset.nodup_toList _)]
  simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and, sw]
  rcases f2_cases (c (Fin.tail x)) with h | h
  · simp [h, Fin.cons_self_tail]
  · simp [h]

lemma sw_sw {s : ℕ} (c : Cube s → Fin 2) (x : Cube (s+1)) : sw c (sw c x) = x := by
  simp only [sw, Fin.cons_zero, Fin.tail_cons, add_assoc, f2_add_self, add_zero, Fin.cons_self_tail]

lemma layerPerm_swList_sq {s : ℕ} (c : Cube s → Fin 2) :
    layerPerm (swList c) * layerPerm (swList c) = 1 := by
  ext x : 1
  simp [Perm.mul_apply, layerPerm_swList, sw_sw]

def lift {s : ℕ} (b : Fin 2) (p : Cube s × Cube s) : Cube (s+1) × Cube (s+1) :=
  (Fin.cons b p.1, Fin.cons b p.2)

lemma swap_lift {s : ℕ} (b : Fin 2) (p q : Cube s) :
    swap (Fin.cons b p : Cube (s+1)) (Fin.cons b q) = Phi (Pi.mulSingle b (swap p q)) := by
  ext x : 1
  rw [Phi_apply]
  conv_lhs => rw [← Fin.cons_self_tail x]
  by_cases hb : x 0 = b
  · rw [hb, Pi.mulSingle_eq_same]
    simp only [swap_apply_def, Fin.cons_inj, true_and]
    split_ifs <;> rfl
  · rw [Pi.mulSingle_eq_of_ne hb]
    simp only [Perm.coe_one, id_eq]
    apply swap_apply_of_ne_of_ne
    · intro h; rw [Fin.cons_inj] at h; exact hb h.1
    · intro h; rw [Fin.cons_inj] at h; exact hb h.1

lemma layerPerm_lift {s : ℕ} (b : Fin 2) (l : List (Cube s × Cube s)) :
    layerPerm (l.map (lift b)) = Phi (Pi.mulSingle b (layerPerm l)) := by
  induction l with
  | nil => simp [layerPerm, Phi_one]
  | cons p l ih =>
    simp only [layerPerm, List.map_map, List.map_cons, List.prod_cons] at ih ⊢
    rw [Function.comp_def] at ih ⊢
    rw [ih, Pi.mulSingle_mul, Phi_mul]
    simp only [lift, swap_lift]

def comb {s : ℕ} (a b : List (Cube s × Cube s)) : List (Cube (s+1) × Cube (s+1)) :=
  a.map (lift 0) ++ b.map (lift 1)

lemma layerPerm_comb {s : ℕ} (a b : List (Cube s × Cube s)) :
    layerPerm (comb a b) = Phi ![layerPerm a, layerPerm b] := by
  have : (![layerPerm a, layerPerm b] : Fin 2 → Perm (Cube s)) =
      Pi.mulSingle (0 : Fin 2) (layerPerm a) * Pi.mulSingle (1 : Fin 2) (layerPerm b) := by
    funext i; fin_cases i <;> simp
  rw [this, Phi_mul, ← layerPerm_lift, ← layerPerm_lift, comb, layerPerm, layerPerm, layerPerm,
    List.map_append, List.prod_append]

lemma circ_zip {s : ℕ} (A B : List (List (Cube s × Cube s))) (h : A.length = B.length) :
    circ (List.zipWith comb A B) = Phi ![circ A, circ B] := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil =>
      simp only [List.zipWith_nil_left]
      rw [show circ ([] : List (List (Cube (s+1) × Cube (s+1)))) = 1 from rfl, ← Phi_one]
      congr 1
      funext i; fin_cases i <;> rfl
    | cons _ _ => simp at h
  | cons a A ih =>
    cases B with
    | nil => simp at h
    | cons b B =>
      simp only [List.length_cons, add_left_inj] at h
      rw [List.zipWith_cons_cons, circ_cons, ih B h, layerPerm_comb, ← Phi_mul, circ_cons, circ_cons]
      congr 1
      funext i; fin_cases i <;> simp


def DisjP {X : Type} (p p' : X × X) : Prop := p.1 ≠ p'.1 ∧ p.1 ≠ p'.2 ∧ p.2 ≠ p'.1 ∧ p.2 ≠ p'.2

def Good (s : ℕ) (i : ℕ) (l : List (Cube s × Cube s)) : Prop :=
  i < s ∧ (∀ p ∈ l, p.1 ≠ p.2 ∧ ∀ i' : Fin s, i'.val ≠ i → p.1 i' = p.2 i') ∧ l.Pairwise DisjP

lemma good_swList {s : ℕ} (c : Cube s → Fin 2) : Good (s+1) 0 (swList c) := by
  refine ⟨Nat.succ_pos _, ?_, ?_⟩
  · intro p hp
    simp only [swList, List.mem_map] at hp
    obtain ⟨a, _, rfl⟩ := hp
    refine ⟨?_, ?_⟩
    · intro h; rw [Fin.cons_inj] at h; exact absurd h.1 (by decide)
    · intro i' hi'
      cases i' using Fin.cases with
      | zero => exact absurd rfl hi'
      | succ j => simp
  · unfold swList
    rw [List.pairwise_map]
    refine List.Pairwise.imp ?_ (Finset.nodup_toList _)
    intro a b hab
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> rw [Fin.cons_inj] at h
    · exact hab h.2
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · exact hab h.2

lemma good_comb {s i : ℕ} (a b : List (Cube s × Cube s)) (ha : Good s i a) (hb : Good s i b) :
    Good (s+1) (i+1) (comb a b) := by
  have hl : ∀ (c : Fin 2) (l : List (Cube s × Cube s)), Good s i l →
      (∀ p ∈ l.map (lift c), p.1 ≠ p.2 ∧ ∀ i' : Fin (s+1), i'.val ≠ i+1 → p.1 i' = p.2 i') ∧
      (l.map (lift c)).Pairwise DisjP := by
    intro c l hg
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨h1, h2⟩ := hg.2.1 q hq
      refine ⟨?_, ?_⟩
      · intro h; rw [lift, Fin.cons_inj] at h; exact h1 h.2
      · intro i' hi'
        refine Fin.cases ?_ (fun j hj => ?_) i' hi'
        · intro _; simp [lift]
        · simp only [lift, Fin.cons_succ]
          apply h2
          intro h; apply hj; simp [h]
    · rw [List.pairwise_map]
      refine List.Pairwise.imp ?_ hg.2.2
      intro p q ⟨h1, h2, h3, h4⟩
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> simp only [lift, Fin.cons_inj] at h
      · exact h1 h.2
      · exact h2 h.2
      · exact h3 h.2
      · exact h4 h.2
  obtain ⟨ha1, ha2⟩ := hl 0 a ha
  obtain ⟨hb1, hb2⟩ := hl 1 b hb
  refine ⟨by have := ha.1; omega, ?_, ?_⟩
  · intro p hp
    rw [comb, List.mem_append] at hp
    rcases hp with hp | hp
    · exact ha1 p hp
    · exact hb1 p hp
  · rw [comb, List.pairwise_append]
    refine ⟨ha2, hb2, ?_⟩
    intro p hp q hq
    simp only [List.mem_map] at hp hq
    obtain ⟨p', _, rfl⟩ := hp
    obtain ⟨q', _, rfl⟩ := hq
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> simp only [lift, Fin.cons_inj] at h <;>
      exact absurd h.1 (by decide)

theorem net (s : ℕ) : ∃ dl : List ℕ, dl.length ≤ 2 * s ∧ ∀ π : Perm (Cube s),
    ∃ Ls : List (ℕ × List (Cube s × Cube s)), Ls.map Prod.fst = dl ∧
      (∀ x ∈ Ls, Good s x.1 x.2) ∧ circ (Ls.map Prod.snd) = π := by
  induction s with
  | zero =>
    refine ⟨[], by simp, fun π => ⟨[], rfl, by simp, ?_⟩⟩
    ext x : 1
    exact Subsingleton.elim _ _
  | succ s ih =>
    obtain ⟨dl, hdl, hnet⟩ := ih
    refine ⟨0 :: dl.map (· + 1) ++ [0], by simp; omega, fun π => ?_⟩
    obtain ⟨c₁, c₂, hc⟩ := route π
    set π' := layerPerm (swList c₂) * π * layerPerm (swList c₁) with hπ'
    have hblock : ∀ x, π' x 0 = x 0 := by
      intro x; simp only [π', Perm.mul_apply, layerPerm_swList]; exact hc x
    obtain ⟨τ, hτ⟩ := block_eq_Phi π' hblock
    obtain ⟨A, hA1, hA2, hA3⟩ := hnet (τ 0)
    obtain ⟨B, hB1, hB2, hB3⟩ := hnet (τ 1)
    have hlen : A.length = B.length := by
      rw [← List.length_map (f := Prod.fst), hA1, ← hB1, List.length_map]
    refine ⟨(0, swList c₁) :: List.zipWith (fun x y => (x.1 + 1, comb x.2 y.2)) A B ++
      [(0, swList c₂)], ?_, ?_, ?_⟩
    · simp only [List.cons_append, List.map_cons, List.map_append, List.map_zipWith]
      congr 1
      congr 1
      rw [← hA1]
      apply List.ext_getElem
      · simp [hlen]
      · intro n h1 h2
        simp
    · intro x hx
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton] at hx
      rcases hx with rfl | hx | rfl | hx
      · exact good_swList c₁
      · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hx
        rw [List.getElem_zipWith]
        have hnA : n < A.length := by simp at hn; omega
        have hnB : n < B.length := by simp at hn; omega
        have hfst : (A[n]).1 = (B[n]).1 := by
          have e1 := congrArg (fun l => l[n]?) hA1
          have e2 := congrArg (fun l => l[n]?) hB1
          simp [hnA, hnB] at e1 e2
          exact Option.some_injective _ (e1.trans e2.symm)
        apply good_comb
        · exact hA2 _ (List.getElem_mem hnA)
        · rw [hfst]; exact hB2 _ (List.getElem_mem hnB)
      · exact good_swList c₂
      · cases hx
    · simp only [List.cons_append, List.map_cons, List.map_append, List.map_zipWith]
      rw [circ_cons, circ_append]
      have hz : List.zipWith (fun x y => comb x.2 y.2) A B =
          List.zipWith comb (A.map Prod.snd) (B.map Prod.snd) := by
        rw [List.zipWith_map]
      rw [hz, circ_zip _ _ (by simp [hlen]), hA3, hB3]
      have hτ' : (![τ 0, τ 1] : Fin 2 → Perm (Cube s)) = τ := by
        funext i; fin_cases i <;> rfl
      rw [hτ', ← hτ, hπ']
      have h2 : circ (swList c₂ :: List.map Prod.snd
          ([] : List (ℕ × List (Cube (s+1) × Cube (s+1))))) = layerPerm (swList c₂) := by
        simp [circ]
      rw [h2]
      simp only [mul_assoc]
      rw [layerPerm_swList_sq, mul_one, ← mul_assoc, layerPerm_swList_sq, one_mul]


section Sem

open AdvFTQC.LargeAlphabet

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {S : Type} [Fintype S] [DecidableEq S]

noncomputable def permMat {X : Type} [Fintype X] [DecidableEq X] (φ : (X → F) → (X → F)) : Op F X :=
  Matrix.of fun y x => if y = φ x then 1 else 0

lemma sandwich_permMat {X : Type} [Fintype X] [DecidableEq X] (φ ψ : (X → F) → (X → F))
    (h : ∀ a b, a = φ b ↔ b = ψ a) (ρ : Op F X) :
    sandwich (permMat φ) (permMat φ)ᴴ ρ = Matrix.of fun a a' => ρ (ψ a) (ψ a') := by
  ext a a'
  simp only [sandwich, LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, permMat,
    Matrix.of_apply, h, Matrix.of_apply]
  simp [ite_mul, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq, eq_comm]

lemma swapSup_eq (a b : S) : (swapSup a b : SupOp F S S) = relabelSup (swap a b) := by
  apply LinearMap.ext; intro ρ
  have h : ∀ u v : S → F, (u = v ∘ swap a b) ↔ (v = u ∘ swap a b) := by
    intro u v
    constructor
    · rintro rfl; funext w; simp [Function.comp]
    · rintro rfl; funext w; simp [Function.comp]
  show sandwich (permMat fun x : S → F => x ∘ swap a b) (permMat fun x : S → F => x ∘ swap a b)ᴴ ρ = _
  rw [sandwich_permMat _ (fun x : S → F => x ∘ swap a b) h]
  rfl

lemma relabel_mul (σ τ : Perm S) :
    (relabelSup σ : SupOp F S S) ∘ₗ relabelSup τ = relabelSup (σ * τ) := by
  apply LinearMap.ext; intro ρ; rfl

lemma relabel_one : (relabelSup (1 : Perm S) : SupOp F S S) = LinearMap.id := by
  apply LinearMap.ext; intro ρ; rfl

lemma swapLayerSup_eq (ps : List (S × S)) :
    (swapLayerSup ps : SupOp F S S) = relabelSup (layerPerm ps) := by
  induction ps with
  | nil => simp [swapLayerSup, layerPerm, relabel_one]
  | cons p ps ih =>
    simp only [swapLayerSup, List.foldr_cons] at ih ⊢
    rw [ih, swapSup_eq, relabel_mul]
    simp [layerPerm]

lemma swapCircuitSup_eq {T : ℕ} (layers : Fin T → List (S × S)) :
    (swapCircuitSup layers : SupOp F S S) = relabelSup (circ (List.ofFn layers)) := by
  have gen : ∀ (l : List (Fin T)) (σ : Perm S),
      l.foldl (fun acc t => (swapLayerSup (layers t) : SupOp F S S) ∘ₗ acc) (relabelSup σ) =
        relabelSup ((l.map layers).foldl (fun acc l => layerPerm l * acc) σ) := by
    intro l
    induction l with
    | nil => intro σ; rfl
    | cons t l ih =>
      intro σ
      simp only [List.foldl_cons, List.map_cons]
      rw [swapLayerSup_eq, relabel_mul, ih]
  unfold swapCircuitSup
  rw [← relabel_one, gen, circ, List.ofFn_eq_map]

end Sem

end Benes

open Benes in
theorem solution : ∃ C : ℝ, 0 < C ∧
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (s : ℕ)
      (π : Equiv.Perm (Fin s → Fin 2)),
      ∃ (T : ℕ) (layers : Fin T → List ((Fin s → Fin 2) × (Fin s → Fin 2))),
        (T : ℝ) ≤ C * (s : ℝ) ^ 2 ∧
        (∀ t, (∀ p ∈ layers t, p.1 ≠ p.2) ∧
          (layers t).Pairwise fun p p' => p.1 ≠ p'.1 ∧ p.1 ≠ p'.2 ∧ p.2 ≠ p'.1 ∧ p.2 ≠ p'.2) ∧
        (∀ t, ∃ i : Fin s, ∀ p ∈ layers t, ∀ i' : Fin s, i' ≠ i → p.1 i' = p.2 i') ∧
        (AdvFTQC.LargeAlphabet.swapCircuitSup layers :
          AdvFTQC.LargeAlphabet.SupOp F (Fin s → Fin 2) (Fin s → Fin 2)) =
          AdvFTQC.LargeAlphabet.relabelSup π := by
  refine ⟨2, by norm_num, ?_⟩
  intro F _ _ _ s π
  obtain ⟨dl, hdl, h⟩ := net s
  obtain ⟨Ls, h1, h2, h3⟩ := h π
  have hT : Ls.length = dl.length := by rw [← h1, List.length_map]
  have hgood : ∀ t : Fin Ls.length, Good s (Ls[t]).1 (Ls[t]).2 :=
    fun t => h2 _ (List.getElem_mem t.2)
  refine ⟨Ls.length, fun t => (Ls[t]).2, ?_, ?_, ?_, ?_⟩
  · have h' : (Ls.length : ℝ) ≤ 2 * s := by exact_mod_cast (hT ▸ hdl)
    have h'' : (s : ℝ) ≤ (s : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos s with hs | hs
      · simp [hs]
      · have : (1 : ℝ) ≤ s := by exact_mod_cast hs
        nlinarith
    nlinarith
  · intro t
    obtain ⟨_, hp, hpw⟩ := hgood t
    exact ⟨fun p hp' => (hp p hp').1, hpw.imp fun h => h⟩
  · intro t
    obtain ⟨hi, hp, _⟩ := hgood t
    refine ⟨⟨_, hi⟩, fun p hp' i' hi' => (hp p hp').2 i' ?_⟩
    intro h; apply hi'; exact Fin.ext h
  · rw [swapCircuitSup_eq]
    have : List.ofFn (fun t : Fin Ls.length => (Ls[t]).2) = Ls.map Prod.snd := by
      apply List.ext_getElem <;> simp
    rw [this, h3]
