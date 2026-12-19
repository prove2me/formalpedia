-- Prove2me | solution 1 for Erdos617.q19_six
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:44:06.520723+00:00
-- url     : https://prove2.me/submissions/b416ef43-5fc8-42e1-8cd5-a378d32c8a9f

import Mathlib
import Definitions.hex_3d.hex_f3.Def_E617_Pairs
import Theorems.hex_b2.hex_e7.Thm_Erdos617_cover_two
import Theorems.hex_1f.hex_fe.Thm_Erdos617_cover_two_strong
import Theorems.hex_bb.hex_46.Thm_Erdos617_clq_of_P
import Theorems.hex_f6.hex_be.Thm_Erdos617_cover_two_alpha2

section
open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

variable {G}

lemma dg_eq_card (v : V) (W : Finset V) : dg G v W = (W.filter (G.Adj v)).card := by
  rw [dg, Finset.card_filter]

lemma dg_union {v : V} {A B : Finset V} (h : Disjoint A B) :
    dg G v (A ∪ B) = dg G v A + dg G v B := by
  unfold dg; rw [Finset.sum_union h]

lemma dg_le_card (v : V) (W : Finset V) : dg G v W ≤ W.card := by
  rw [dg_eq_card]; exact Finset.card_filter_le _ _

lemma dg_mono {v : V} {A B : Finset V} (h : A ⊆ B) : dg G v A ≤ dg G v B := by
  rw [dg_eq_card, dg_eq_card]; exact Finset.card_le_card (Finset.filter_subset_filter _ h)

lemma dg_singleton (v w : V) : dg G v {w} = if G.Adj v w then 1 else 0 := by
  unfold dg; rw [Finset.sum_singleton]

lemma dg_self_insert {v : V} {W : Finset V} : dg G v (insert v W) = dg G v W := by
  by_cases hv : v ∈ W
  · rw [Finset.insert_eq_of_mem hv]
  · unfold dg; rw [Finset.sum_insert hv]; simp

lemma dg_erase_self (v : V) (W : Finset V) : dg G v (W.erase v) = dg G v W := by
  by_cases hv : v ∈ W
  · conv_rhs => rw [← Finset.insert_erase hv]
    rw [dg_self_insert]
  · rw [Finset.erase_eq_of_notMem hv]

lemma dg_le_card_erase {v : V} {W : Finset V} (hv : v ∈ W) : dg G v W ≤ W.card - 1 := by
  rw [← dg_erase_self, ← Finset.card_erase_of_mem hv]; exact dg_le_card _ _

lemma dg_eq_card_of_clq {v : V} {W : Finset V} (h : ∀ w ∈ W, G.Adj v w) : dg G v W = W.card := by
  rw [dg_eq_card, Finset.filter_true_of_mem h]

lemma cr_symm (A B : Finset V) : cr G A B = cr G B A := by
  unfold cr dg
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => ?_))
  simp [G.adj_comm]

lemma cr_union_left {A B C : Finset V} (h : Disjoint A B) :
    cr G (A ∪ B) C = cr G A C + cr G B C := by
  unfold cr; rw [Finset.sum_union h]

lemma cr_union_right {A B C : Finset V} (h : Disjoint B C) :
    cr G A (B ∪ C) = cr G A B + cr G A C := by
  unfold cr; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun a _ => dg_union h)

lemma cr_singleton_left (v : V) (B : Finset V) : cr G {v} B = dg G v B := by
  simp [cr]

lemma P_union {A B : Finset V} (h : Disjoint A B) :
    P G (A ∪ B) = P G A + P G B + 2 * cr G A B := by
  unfold P
  rw [cr_union_left h, cr_union_right h, cr_union_right h, cr_symm B A]
  ring

lemma P_singleton (v : V) : P G {v} = 0 := by
  simp [P, cr, dg]

lemma P_le (W : Finset V) : P G W ≤ W.card * (W.card - 1) := by
  unfold P cr
  calc ∑ a ∈ W, dg G a W ≤ ∑ _a ∈ W, (W.card - 1) :=
        Finset.sum_le_sum (fun a ha => dg_le_card_erase ha)
    _ = W.card * (W.card - 1) := by rw [Finset.sum_const, smul_eq_mul]

lemma P_of_clq {W : Finset V} (h : Clq G W) : P G W = W.card * (W.card - 1) := by
  unfold P cr
  calc ∑ a ∈ W, dg G a W = ∑ _a ∈ W, (W.card - 1) := by
        refine Finset.sum_congr rfl (fun a ha => ?_)
        rw [← dg_erase_self, dg_eq_card_of_clq, Finset.card_erase_of_mem ha]
        intro w hw
        exact h a ha w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw).symm
    _ = W.card * (W.card - 1) := by rw [Finset.sum_const, smul_eq_mul]

lemma P_of_indep {W : Finset V} (h : Indep G W) : P G W = 0 := by
  unfold P cr
  refine Finset.sum_eq_zero (fun a ha => ?_)
  refine Finset.sum_eq_zero (fun b hb => ?_)
  by_cases hab : a = b
  · subst hab; simp
  · simp [h a ha b hb hab]

lemma Clq.mono {S T : Finset V} (h : Clq G T) (hST : S ⊆ T) : Clq G S :=
  fun x hx y hy hxy => h x (hST hx) y (hST hy) hxy

lemma hasK6_of_clq {W B : Finset V} (hB : B ⊆ W) (hc : 6 ≤ B.card) (hq : Clq G B) :
    HasK6 G W := by
  obtain ⟨B', hB', hc'⟩ := Finset.exists_subset_card_eq hc
  exact ⟨B', hB'.trans hB, hc', hq.mono hB'⟩

lemma indep_insert {v : V} {S : Finset V} (hS : Indep G S) (hv : ∀ x ∈ S, ¬ G.Adj v x) :
    Indep G (insert v S) := by
  intro x hx y hy hxy
  rw [Finset.mem_insert] at hx hy
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact absurd rfl hxy
  · exact hv y hy
  · exact fun h => hv x hx h.symm
  · exact hS x hx y hy hxy

lemma clq_insert {v : V} {S : Finset V} (hS : Clq G S) (hv : ∀ x ∈ S, x ≠ v → G.Adj v x) :
    Clq G (insert v S) := by
  intro x hx y hy hxy
  rw [Finset.mem_insert] at hx hy
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact absurd rfl hxy
  · exact hv y hy (Ne.symm hxy)
  · exact (hv x hx hxy).symm
  · exact hS x hx y hy hxy

end Erdos617
end

section
open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma nb_subset (v : V) (W : Finset V) : nb G v W ⊆ W :=
  (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)

lemma nn_subset (v : V) (W : Finset V) : nn G v W ⊆ W :=
  (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)

lemma mem_nb {v x : V} {W : Finset V} : x ∈ nb G v W ↔ x ∈ W ∧ G.Adj v x := by
  unfold nb; rw [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩; exact ⟨⟨fun e => by subst e; exact G.irrefl h', h⟩, h'⟩

lemma mem_nn {v x : V} {W : Finset V} : x ∈ nn G v W ↔ x ∈ W ∧ x ≠ v ∧ ¬ G.Adj v x := by
  unfold nn; rw [Finset.mem_filter, Finset.mem_erase]; tauto

lemma v_not_mem_nb (v : V) (W : Finset V) : v ∉ nb G v W := by
  rw [mem_nb]; exact fun h => G.irrefl h.2

lemma v_not_mem_nn (v : V) (W : Finset V) : v ∉ nn G v W := by
  rw [mem_nn]; exact fun h => h.2.1 rfl

lemma disjoint_nb_nn (v : V) (W : Finset V) : Disjoint (nb G v W) (nn G v W) := by
  rw [Finset.disjoint_left]; intro x h1 h2; rw [mem_nb] at h1; rw [mem_nn] at h2; exact h2.2.2 h1.2

lemma card_nb (v : V) (W : Finset V) : (nb G v W).card = dg G v W := by
  rw [← dg_erase_self, dg_eq_card]; rfl

lemma split_eq {v : V} {W : Finset V} (hv : v ∈ W) :
    W = insert v (nb G v W ∪ nn G v W) := by
  ext x
  rw [Finset.mem_insert, Finset.mem_union, mem_nb, mem_nn]
  constructor
  · intro hx
    by_cases h : x = v
    · left; exact h
    · right; by_cases ha : G.Adj v x
      · left; exact ⟨hx, ha⟩
      · right; exact ⟨hx, h, ha⟩
  · rintro (rfl | ⟨h, _⟩ | ⟨h, _⟩) <;> assumption

lemma dg_split {v x : V} {W : Finset V} (hv : v ∈ W) (hx : x ∈ nb G v W) :
    dg G x W = 1 + dg G x (nb G v W) + dg G x (nn G v W) := by
  conv_lhs => rw [split_eq (G := G) hv]
  have hvn : v ∉ nb G v W ∪ nn G v W := by
    rw [Finset.mem_union, not_or]; exact ⟨v_not_mem_nb v W, v_not_mem_nn v W⟩
  unfold dg
  rw [Finset.sum_insert hvn, Finset.sum_union (disjoint_nb_nn v W)]
  have : G.Adj x v := (mem_nb.mp hx).2.symm
  simp [this]; ring

end Erdos617
end

section
open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma rest2_eq {N : Finset V} {p q : V} (hp : p ∈ N) (hq : q ∈ N) (hpq : p ≠ q) :
    N = insert p (insert q (rest2 N p q)) := by
  unfold rest2
  rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hpq.symm, hq⟩), Finset.insert_erase hp]

lemma p_not_mem_rest2 (N : Finset V) (p q : V) : p ∉ rest2 N p q := by
  unfold rest2; simp

lemma q_not_mem_rest2 (N : Finset V) (p q : V) : q ∉ rest2 N p q := by
  unfold rest2; simp

lemma rest2_subset (N : Finset V) (p q : V) : rest2 N p q ⊆ N :=
  (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)

lemma card_rest2 {N : Finset V} {p q : V} (hp : p ∈ N) (hq : q ∈ N) (hpq : p ≠ q) :
    (rest2 N p q).card + 2 = N.card := by
  have h := rest2_eq hp hq hpq
  have hpn : p ∉ insert q (rest2 N p q) := by
    rw [Finset.mem_insert, not_or]; exact ⟨hpq, p_not_mem_rest2 N p q⟩
  conv_rhs => rw [h]
  rw [Finset.card_insert_of_notMem hpn, Finset.card_insert_of_notMem (q_not_mem_rest2 N p q)]

/-- A vertex with fewer neighbours in `O` than `|O|` has a non-neighbour there. -/
lemma exists_nonadj {v : V} {O : Finset V} (h : dg G v O < O.card) : ∃ r ∈ O, ¬ G.Adj v r := by
  by_contra hcon
  push Not at hcon
  rw [dg_eq_card_of_clq hcon] at h
  omega

lemma exists_nonadj_pair {S : Finset V} (h : ¬ Clq G S) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ¬ G.Adj a b := by
  unfold Clq at h; push Not at h
  obtain ⟨a, ha, b, hb, hab, h⟩ := h
  exact ⟨a, ha, b, hb, hab, h⟩

end Erdos617
end

section
open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Five pairwise adjacent neighbours of `v` give a `K6`. -/
lemma k6_of_nb {W S : Finset V} {v : V} (hv : v ∈ W) (hS : S ⊆ nb G v W) (hc : 5 ≤ S.card)
    (hq : Clq G S) : HasK6 G W := by
  have hvS : v ∉ S := fun h => v_not_mem_nb v W (hS h)
  have hq' : Clq G (insert v S) := clq_insert hq (fun x hx _ => (mem_nb.mp (hS hx)).2)
  exact hasK6_of_clq (Finset.insert_subset hv (hS.trans (nb_subset v W)))
    (by rw [Finset.card_insert_of_notMem hvS]; omega) hq'

lemma all_adj_of_dg {v : V} {O : Finset V} (h : dg G v O = O.card) : ∀ r ∈ O, G.Adj v r := by
  intro r hr
  by_contra hn
  have h2 : dg G v O = dg G v (O.erase r) := by
    conv_lhs => rw [← Finset.insert_erase hr]
    unfold dg; rw [Finset.sum_insert (Finset.notMem_erase r O)]; simp [hn]
  have := dg_le_card (G := G) v (O.erase r)
  rw [Finset.card_erase_of_mem hr] at this
  have : 0 < O.card := Finset.card_pos.mpr ⟨r, hr⟩
  omega

lemma dg_clq_self {O : Finset V} (hq : Clq G O) {r : V} (hr : r ∈ O) : dg G r O = O.card - 1 := by
  rw [← dg_erase_self, dg_eq_card_of_clq, Finset.card_erase_of_mem hr]
  intro w hw
  exact hq r hr w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw).symm

end Erdos617
end

section
open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma dg_pos_of_adj {v y : V} {S : Finset V} (hy : y ∈ S) (h : G.Adj v y) : 1 ≤ dg G v S := by
  rw [dg_eq_card]; exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, h⟩⟩

lemma sum_three {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : V → ℕ) :
    ∑ x ∈ ({a, b, c} : Finset V), f x = f a + f b + f c := by
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton]; ring

lemma sum_two {a b : V} (hab : a ≠ b) (f : V → ℕ) :
    ∑ x ∈ ({a, b} : Finset V), f x = f a + f b := by
  rw [Finset.sum_insert (by simp [hab]), Finset.sum_singleton]

lemma card_three {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset V).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]

lemma not_adj_of_dg_zero {v y : V} {S : Finset V} (h : dg G v S = 0) (hy : y ∈ S) :
    ¬ G.Adj v y := fun hadj => by have := dg_pos_of_adj hy hadj; omega

end Erdos617
end

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem solution {W : Finset V} {v : V} (hv : v ∈ W) (hd : dg G v W = 6)
    (hUc : (nn G v W).card = 12) (hmin : ∀ x ∈ W, 6 ≤ dg G x W) (hα : AlphaLe G W 3)
    (hK : ¬ HasK6 G W) (hcap : P G (nb G v W) ≤ 20)
    (hbud : P G (nb G v W) + 2 * cr G (nb G v W) (nn G v W) ≤ 48) : False := by
  -- facts about `N = nb v W` and `U = nn v W`
  have hNc : (nb G v W).card = 6 := by rw [card_nb, hd]
  have hNW : nb G v W ⊆ W := nb_subset v W
  have hUW : nn G v W ⊆ W := nn_subset v W
  have hdisj : Disjoint (nb G v W) (nn G v W) := disjoint_nb_nn v W
  have hx : ∀ a ∈ nb G v W, 5 ≤ dg G a (nn G v W) + dg G a (nb G v W) := by
    intro a ha
    have := dg_split (G := G) hv ha
    have := hmin a (hNW ha)
    omega
  have cov2 : ∀ a ∈ nb G v W, ∀ b ∈ nb G v W, a ≠ b → ¬ G.Adj a b →
      7 ≤ dg G a (nn G v W) + dg G b (nn G v W) := by
    intro a ha b hb hab nab
    have := cover_two hUW (hNW ha) (hNW hb) (Finset.disjoint_left.mp hdisj ha)
      (Finset.disjoint_left.mp hdisj hb) hab nab hα hK
    omega
  have cov2s : ∀ a ∈ nb G v W, ∀ b ∈ nb G v W, ∀ c ∈ nb G v W, a ≠ b → a ≠ c → b ≠ c →
      ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c →
      8 ≤ dg G a (nn G v W) + dg G c (nn G v W) := by
    intro a ha b hb c hc hab hac hbc nab nac nbc
    have := cover_two_strong hUW (hNW ha) (hNW hb) (hNW hc) (Finset.disjoint_left.mp hdisj ha)
      (Finset.disjoint_left.mp hdisj hb) (Finset.disjoint_left.mp hdisj hc) hab hac hbc
      nab nac nbc hα hK
    omega
  have k6 : ∀ S ⊆ nb G v W, 5 ≤ S.card → Clq G S → False :=
    fun S hS hc hq => hK (k6_of_nb hv hS hc hq)
  have α4 : ∀ S ⊆ nb G v W, Indep G S → S.card ≤ 3 :=
    fun S hS hI => hα S (hS.trans hNW) hI
  have hXsum : cr G (nb G v W) (nn G v W) = ∑ a ∈ nb G v W, dg G a (nn G v W) := rfl
  -- generalise
  generalize nb G v W = N at *
  generalize nn G v W = U at *
  -- Case A: three pairwise non-adjacent neighbours
  by_cases hA : ∃ a ∈ N, ∃ b ∈ N, ∃ c ∈ N, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c
  · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, nab, nac, nbc⟩ := hA
    have hTN : ({a, b, c} : Finset V) ⊆ N := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> assumption
    have hTc := card_three hab hac hbc
    have hTind : Indep G ({a, b, c} : Finset V) := by
      intro p hp q hq hpq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      all_goals first
        | exact absurd rfl hpq
        | exact nab | exact nac | exact nbc
        | exact fun h => nab h.symm | exact fun h => nac h.symm | exact fun h => nbc h.symm
    obtain ⟨T, hT⟩ : ∃ T : Finset V, T = {a, b, c} := ⟨_, rfl⟩
    rw [← hT] at hTN hTc hTind
    obtain ⟨R, hR⟩ : ∃ R : Finset V, R = N \ T := ⟨_, rfl⟩
    have hRc : R.card = 3 := by
      have := Finset.card_sdiff_add_card_eq_card hTN; rw [← hR] at this; omega
    have hTR : Disjoint T R := hR ▸ Finset.disjoint_sdiff
    have hNTR : T ∪ R = N := hR ▸ Finset.union_sdiff_of_subset hTN
    have hRN : R ⊆ N := hR ▸ Finset.sdiff_subset
    have hPN : P G N = P G R + 2 * cr G T R := by
      rw [← hNTR, P_union hTR, P_of_indep hTind]; ring
    have hXs : ∑ y ∈ N, dg G y U = (dg G a U + dg G b U + dg G c U) + ∑ y ∈ R, dg G y U := by
      rw [← hNTR, Finset.sum_union hTR, hT, sum_three hab hac hbc]
    have hcrRN : cr G R N = cr G T R + P G R := by
      rw [← hNTR, cr_union_right hTR, cr_symm R T]; rfl
    have hRx : ∀ r ∈ R, 5 ≤ dg G r U + dg G r N := fun r hr => hx r (hRN hr)
    have hRsum : 5 * 3 ≤ ∑ r ∈ R, (dg G r U + dg G r N) := by
      calc 5 * 3 = ∑ _r ∈ R, 5 := by rw [Finset.sum_const, smul_eq_mul, hRc]
        _ ≤ _ := Finset.sum_le_sum hRx
    rw [Finset.sum_add_distrib] at hRsum
    have hcrRN' : ∑ r ∈ R, dg G r N = cr G R N := rfl
    have hPR := P_le (G := G) R
    rw [hRc] at hPR
    have p1 := cov2s a ha b hb c hc hab hac hbc nab nac nbc
    have p2 := cov2s a ha c hc b hb hac hab (Ne.symm hbc) nac nab (fun h => nbc h.symm)
    have p3 := cov2s b hb a ha c hc (Ne.symm hab) hbc hac (fun h => nab h.symm) nbc nac
    have hPR6 : P G R = 6 := by omega
    have hRq : Clq G R := clq_of_P (by rw [hRc]; omega)
    have hxa : dg G a U = 4 := by omega
    have hxb : dg G b U = 4 := by omega
    have hxc : dg G c U = 4 := by omega
    -- equality on `R`
    have hReq : ∀ r ∈ R, dg G r U + dg G r N = 5 := by
      have hle : ∀ r ∈ R, 5 ≤ dg G r U + dg G r N := hRx
      have hs : ∑ r ∈ R, (dg G r U + dg G r N) = ∑ _r ∈ R, 5 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hRc]; omega
      intro r hr
      exact ((Finset.sum_eq_sum_iff_of_le hle).mp hs.symm r hr).symm
    -- a cross non-edge
    have hcrTR : cr G T R = dg G a R + dg G b R + dg G c R := by
      unfold cr; rw [hT, sum_three hab hac hbc]
    have key : ∀ t ∈ T, t ∈ N → dg G t U = 4 → dg G t R < 3 → False := by
      intro t htT htN ht4 ht3
      obtain ⟨r, hr, ntr⟩ := exists_nonadj (G := G) (v := t) (O := R) (by omega)
      have hrN : r ∈ N := hRN hr
      have hrT : r ∉ T := (Finset.mem_sdiff.mp (hR ▸ hr)).2
      have htr : t ≠ r := fun h => hrT (h ▸ htT)
      have hdrN : dg G r N = dg G r T + dg G r R := by rw [← hNTR, dg_union hTR]
      have hdrR : dg G r R = 2 := by rw [dg_clq_self hRq hr, hRc]
      have hdrT : 1 ≤ dg G r T := by
        by_contra h0
        have h0' : dg G r T = 0 := by omega
        have hI : Indep G (insert r T) :=
          indep_insert hTind (fun y hy => not_adj_of_dg_zero h0' hy)
        have := α4 _ (Finset.insert_subset hrN hTN) hI
        rw [Finset.card_insert_of_notMem hrT] at this
        omega
      have := cov2 t htN r hrN htr ntr
      have := hReq r hr
      omega
    have hmem : ∀ y, y ∈ ({a, b, c} : Finset V) ↔ y = a ∨ y = b ∨ y = c := by
      intro y; simp
    by_cases h1 : dg G a R < 3
    · exact key a (by rw [hT]; simp) ha hxa h1
    by_cases h2 : dg G b R < 3
    · exact key b (by rw [hT]; simp) hb hxb h2
    by_cases h3 : dg G c R < 3
    · exact key c (by rw [hT]; simp) hc hxc h3
    omega
  -- Case B: no three pairwise non-adjacent neighbours
  have hα2 : AlphaLe G N 2 := by
    intro S hS hI
    by_contra h
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := (Finset.two_lt_card (s := S)).mp (by omega)
    exact hA ⟨a, hS ha, b, hS hb, c, hS hc, hab, hac, hbc, hI a ha b hb hab, hI a ha c hc hac,
      hI b hb c hc hbc⟩
  -- two disjoint non-adjacent pairs are impossible
  have B1 : ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N, ∀ d ∈ N, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      c ≠ d → ¬ G.Adj a b → ¬ G.Adj c d → False := by
    intro a ha b hb c hc d hd hab hac had hbc hbd hcd nab ncd
    obtain ⟨Q, hQ⟩ : ∃ Q : Finset V, Q = {a, b, c, d} := ⟨_, rfl⟩
    have hQN : Q ⊆ N := by
      intro y hy; simp only [hQ, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> assumption
    have hQc : Q.card = 4 := by
      rw [hQ, Finset.card_insert_of_notMem (by simp [hab, hac, had]),
        Finset.card_insert_of_notMem (by simp [hbc, hbd]),
        Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]
    obtain ⟨R, hR⟩ : ∃ R : Finset V, R = N \ Q := ⟨_, rfl⟩
    have hRc : R.card = 2 := by
      have := Finset.card_sdiff_add_card_eq_card hQN; rw [← hR] at this; omega
    have hQR : Disjoint Q R := hR ▸ Finset.disjoint_sdiff
    have hNQR : Q ∪ R = N := hR ▸ Finset.union_sdiff_of_subset hQN
    have hRN : R ⊆ N := hR ▸ Finset.sdiff_subset
    obtain ⟨e, f, hef, hRef⟩ := Finset.card_eq_two.mp hRc
    have heR : e ∈ R := by rw [hRef]; simp
    have hfR : f ∈ R := by rw [hRef]; simp
    have heN : e ∈ N := hRN heR
    have hfN : f ∈ N := hRN hfR
    have hsQ : ∀ g : V → ℕ, ∑ y ∈ Q, g y = g a + g b + g c + g d := by
      intro g
      rw [hQ, Finset.sum_insert (by simp [hab, hac, had]), Finset.sum_insert (by simp [hbc, hbd]),
        Finset.sum_insert (by simp [hcd]), Finset.sum_singleton]; ring
    have hsR : ∀ g : V → ℕ, ∑ y ∈ R, g y = g e + g f := by
      intro g; rw [hRef, sum_two hef]
    have hsN : ∀ g : V → ℕ, ∑ y ∈ N, g y = (g a + g b + g c + g d) + (g e + g f) := by
      intro g; rw [← hNQR, Finset.sum_union hQR, hsQ, hsR]
    have hX := hsN (fun y => dg G y U)
    have q1 := cov2 a ha b hb hab nab
    have q2 := cov2 c hc d hd hcd ncd
    -- degree domination inside `N`
    have dom : ∀ y ∈ N, ∀ z ∈ N, y ≠ z → ¬ G.Adj y z → 4 ≤ dg G y N + dg G z N := by
      intro y hy z hz hyz nyz
      have := cover_two_alpha2 (rest2_subset N y z) hy hz (p_not_mem_rest2 N y z)
        (q_not_mem_rest2 N y z) hyz nyz hα2
      have := card_rest2 hy hz hyz
      have := dg_mono (G := G) (v := y) (rest2_subset N y z)
      have := dg_mono (G := G) (v := z) (rest2_subset N y z)
      omega
    by_cases hadj : G.Adj e f
    · -- `P N = P Q + 2 + 2 cr Q R`
      have hPR : P G R = 2 := by
        rw [hRef, Finset.insert_eq, P_union (Finset.disjoint_singleton.mpr hef), P_singleton,
          P_singleton, cr_singleton_left, dg_singleton]; simp [hadj]
      have hPN : P G N = P G Q + P G R + 2 * cr G Q R := by rw [← hNQR, P_union hQR]
      have hcrRN : cr G R N = cr G Q R + P G R := by
        rw [← hNQR, cr_union_right hQR, cr_symm R Q]; rfl
      have hRx : 10 ≤ (dg G e U + dg G e N) + (dg G f U + dg G f N) := by
        have := hx e heN; have := hx f hfN; omega
      have hcrRN' : cr G R N = dg G e N + dg G f N := by unfold cr; rw [hsR]
      -- `P Q ≥ 4`
      have hab_cd : 2 ≤ dg G a {c, d} + dg G b {c, d} := by
        have := cover_two_alpha2 (A := {c, d}) (S := N)
          (Finset.insert_subset hc (Finset.singleton_subset_iff.mpr hd)) ha hb
          (by simp [hac, had]) (by simp [hbc, hbd]) hab nab hα2
        rwa [Finset.card_pair hcd] at this
      have hPQ : 4 ≤ P G Q := by
        have hdisj2 : Disjoint ({a, b} : Finset V) {c, d} := by
          simp [hac, had, hbc, hbd, Ne.symm hac, Ne.symm had, Ne.symm hbc, Ne.symm hbd]
        have hQ2 : Q = ({a, b} : Finset V) ∪ {c, d} := by
          rw [hQ]; ext y
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]; tauto
        rw [hQ2, P_union hdisj2]
        have : cr G ({a, b} : Finset V) {c, d} = dg G a {c, d} + dg G b {c, d} := by
          unfold cr; rw [sum_two hab]
        omega
      omega
    · -- `e`, `f` non-adjacent: three disjoint non-adjacent pairs
      have q3 := cov2 e heN f hfN hef hadj
      have hPN := hsN (fun y => dg G y N)
      have d1 := dom a ha b hb hab nab
      have d2 := dom c hc d hd hcd ncd
      have d3 := dom e heN f hfN hef hadj
      have : P G N = ∑ y ∈ N, dg G y N := rfl
      omega
  -- a non-adjacent pair
  have hNq : ¬ Clq G N := by
    intro hq; have := P_of_clq hq; rw [hNc] at this; omega
  obtain ⟨p, hp, q, hq, hpq, npq⟩ := exists_nonadj_pair hNq
  have hOc : (rest2 N p q).card = 4 := by have := card_rest2 hp hq hpq; omega
  have hON := rest2_subset N p q
  have hpO := p_not_mem_rest2 N p q
  have hqO := q_not_mem_rest2 N p q
  by_cases hOq : Clq G (rest2 N p q)
  · by_cases hp4 : dg G p (rest2 N p q) = 4
    · exact k6 (insert p (rest2 N p q)) (Finset.insert_subset hp hON)
        (by rw [Finset.card_insert_of_notMem hpO]; omega)
        (clq_insert hOq (fun y hy _ => all_adj_of_dg (by rw [hp4, hOc]) y hy))
    by_cases hq4 : dg G q (rest2 N p q) = 4
    · exact k6 (insert q (rest2 N p q)) (Finset.insert_subset hq hON)
        (by rw [Finset.card_insert_of_notMem hqO]; omega)
        (clq_insert hOq (fun y hy _ => all_adj_of_dg (by rw [hq4, hOc]) y hy))
    have hp3 := dg_le_card (G := G) p (rest2 N p q)
    have hq3 := dg_le_card (G := G) q (rest2 N p q)
    obtain ⟨r, hr, npr⟩ := exists_nonadj (G := G) (v := p) (O := rest2 N p q) (by omega)
    obtain ⟨s, hs, nqs⟩ := exists_nonadj (G := G) (v := q) (O := rest2 N p q) (by omega)
    have hpr : p ≠ r := fun h => hpO (h ▸ hr)
    have hqs : q ≠ s := fun h => hqO (h ▸ hs)
    have hps : p ≠ s := fun h => hpO (h ▸ hs)
    have hqr : q ≠ r := fun h => hqO (h ▸ hr)
    have hrs : r ≠ s := by
      rintro rfl
      exact hA ⟨p, hp, q, hq, r, hON hr, hpq, hpr, hqr, npq, npr, nqs⟩
    exact B1 p hp r (hON hr) q hq s (hON hs) hpr hpq hps (Ne.symm hqr) hrs hqs npr nqs
  · obtain ⟨c, hc, d, hd, hcd, ncd⟩ := exists_nonadj_pair hOq
    have hpc : p ≠ c := fun h => hpO (h ▸ hc)
    have hpd : p ≠ d := fun h => hpO (h ▸ hd)
    have hqc : q ≠ c := fun h => hqO (h ▸ hc)
    have hqd : q ≠ d := fun h => hqO (h ▸ hd)
    exact B1 p hp q hq c (hON hc) d (hON hd) hpq hpc hpd hqc hqd hcd npq ncd
