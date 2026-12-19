-- Prove2me | solution 1 for Erdos617.T31
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:47:13.706622+00:00
-- url     : https://prove2.me/submissions/579dea42-3067-4d0e-bf27-545f1bf237aa

import Mathlib
import Definitions.hex_3d.hex_f3.Def_E617_Pairs
import Theorems.hex_98.hex_c1.Thm_Erdos617_P_split
import Theorems.hex_fa.hex_49.Thm_Erdos617_accounting
import Theorems.hex_52.hex_80.Thm_Erdos617_nn_clq
import Theorems.hex_59.hex_b0.Thm_Erdos617_peel_alpha
import Theorems.hex_e5.hex_81.Thm_Erdos617_local_cap
import Theorems.hex_62.hex_5c.Thm_Erdos617_terminal
import Theorems.hex_5c.hex_f8.Thm_Erdos617_Q19
import Theorems.hex_96.hex_33.Thm_Erdos617_avg_apply
import Theorems.hex_e2.hex_ad.Thm_Erdos617_H25
import Theorems.hex_4a.hex_60.Thm_Erdos617_P4
import Theorems.hex_f6.hex_37.Thm_Erdos617_no_k6_thirteen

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

lemma dg_self_insert {v : V} {W : Finset V} : dg G v (insert v W) = dg G v W := by
  by_cases hv : v ∈ W
  · rw [Finset.insert_eq_of_mem hv]
  · unfold dg; rw [Finset.sum_insert hv]; simp

lemma dg_erase_self (v : V) (W : Finset V) : dg G v (W.erase v) = dg G v W := by
  by_cases hv : v ∈ W
  · conv_rhs => rw [← Finset.insert_erase hv]
    rw [dg_self_insert]
  · rw [Finset.erase_eq_of_notMem hv]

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

lemma P_empty : P G (∅ : Finset V) = 0 := by simp [P, cr]

lemma P_singleton (v : V) : P G {v} = 0 := by
  simp [P, cr, dg]

lemma P_insert {v : V} {W : Finset V} (hv : v ∉ W) : P G (insert v W) = P G W + 2 * dg G v W := by
  rw [Finset.insert_eq, P_union (Finset.disjoint_singleton_left.mpr hv), P_singleton,
    cr_singleton_left]
  ring

lemma P_even (W : Finset V) : Even (P G W) := by
  induction W using Finset.induction_on with
  | empty => simp [P_empty]
  | insert v W hv ih =>
    rw [P_insert hv]; exact ih.add (even_two_mul _)

lemma P_eq_sum (W : Finset V) : P G W = ∑ v ∈ W, dg G v W := rfl

lemma P_of_clq {W : Finset V} (h : Clq G W) : P G W = W.card * (W.card - 1) := by
  unfold P cr
  calc ∑ a ∈ W, dg G a W = ∑ _a ∈ W, (W.card - 1) := by
        refine Finset.sum_congr rfl (fun a ha => ?_)
        rw [← dg_erase_self, dg_eq_card_of_clq, Finset.card_erase_of_mem ha]
        intro w hw
        exact h a ha w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw).symm
    _ = W.card * (W.card - 1) := by rw [Finset.sum_const, smul_eq_mul]

lemma Clq.mono {S T : Finset V} (h : Clq G T) (hST : S ⊆ T) : Clq G S :=
  fun x hx y hy hxy => h x (hST hx) y (hST hy) hxy

lemma AlphaLe.mono {W W' : Finset V} {s : ℕ} (h : AlphaLe G W s) (hW : W' ⊆ W) :
    AlphaLe G W' s :=
  fun S hS hI => h S (hS.trans hW) hI

lemma HasK6.mono {W W' : Finset V} (h : HasK6 G W') (hW : W' ⊆ W) : HasK6 G W := by
  obtain ⟨B, hB, hc, hq⟩ := h
  exact ⟨B, hB.trans hW, hc, hq⟩

lemma Adm.mono {W W' : Finset V} (h : Adm G W) (hW : W' ⊆ W) : Adm G W' :=
  fun S hS hc => h S (hS.trans hW) hc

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

lemma card_split {v : V} {W : Finset V} (hv : v ∈ W) :
    W.card = 1 + dg G v W + (nn G v W).card := by
  conv_lhs => rw [split_eq (G := G) hv]
  rw [Finset.card_insert_of_notMem, Finset.card_union_of_disjoint (disjoint_nb_nn v W), card_nb]
  · ring
  · rw [Finset.mem_union, not_or]; exact ⟨v_not_mem_nb v W, v_not_mem_nn v W⟩

lemma dg_split {v x : V} {W : Finset V} (hv : v ∈ W) (hx : x ∈ nb G v W) :
    dg G x W = 1 + dg G x (nb G v W) + dg G x (nn G v W) := by
  conv_lhs => rw [split_eq (G := G) hv]
  have hvn : v ∉ nb G v W ∪ nn G v W := by
    rw [Finset.mem_union, not_or]; exact ⟨v_not_mem_nb v W, v_not_mem_nn v W⟩
  unfold dg
  rw [Finset.sum_insert hvn, Finset.sum_union (disjoint_nb_nn v W)]
  have : G.Adj x v := (mem_nb.mp hx).2.symm
  simp [this]; ring

/-- Summing the minimum degree over the neighbourhood. -/
lemma mindeg_sum {v : V} {W : Finset V} {d : ℕ} (hv : v ∈ W) (hmin : ∀ x ∈ W, d ≤ dg G x W) :
    dg G v W * d ≤ dg G v W + P G (nb G v W) + cr G (nb G v W) (nn G v W) := by
  have : ∑ x ∈ nb G v W, d ≤ ∑ x ∈ nb G v W,
      (1 + dg G x (nb G v W) + dg G x (nn G v W)) := by
    refine Finset.sum_le_sum (fun x hx => ?_)
    rw [← dg_split hv hx]; exact hmin x (nb_subset v W hx)
  rw [Finset.sum_const, smul_eq_mul, card_nb, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, smul_eq_mul, card_nb] at this
  unfold P cr; simpa using this

lemma alpha_nn {v : V} {W : Finset V} {s : ℕ} (hv : v ∈ W) (h : AlphaLe G W (s + 1)) :
    AlphaLe G (nn G v W) s := by
  intro S hS hI
  have hvS : v ∉ S := fun hvS => v_not_mem_nn v W (hS hvS)
  have := h (insert v S) (Finset.insert_subset hv (hS.trans (nn_subset v W)))
    (indep_insert hI (fun x hx => (mem_nn.mp (hS hx)).2.2))
  rw [Finset.card_insert_of_notMem hvS] at this; omega

/-- Existence of a minimum-degree vertex. -/
lemma exists_mindeg {W : Finset V} (hW : W.Nonempty) :
    ∃ v ∈ W, ∀ x ∈ W, dg G v W ≤ dg G x W :=
  W.exists_min_image (fun x => dg G x W) hW

/-- The doubled edge count bounds the minimum degree. -/
lemma mindeg_le {v : V} {W : Finset V} (hv : v ∈ W) (hmin : ∀ x ∈ W, dg G v W ≤ dg G x W) :
    W.card * dg G v W ≤ P G W := by
  rw [P_eq_sum]
  calc W.card * dg G v W = ∑ _x ∈ W, dg G v W := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ x ∈ W, dg G x W := Finset.sum_le_sum hmin

lemma card_nn_le_five {x : V} {U : Finset V} (hx : x ∈ U) (hα : AlphaLe G U 2)
    (hK : ¬ HasK6 G U) : (nn G x U).card ≤ 5 := by
  by_contra h
  exact hK (hasK6_of_clq (nn_subset x U) (by omega) (nn_clq hx hα))

lemma dg_ge_of_alpha2 {x : V} {U : Finset V} (hx : x ∈ U) (hα : AlphaLe G U 2)
    (hK : ¬ HasK6 G U) : U.card ≤ dg G x U + 6 := by
  have := card_split (G := G) hx
  have := card_nn_le_five hx hα hK
  omega

lemma peel_P {W B : Finset V} (hBW : B ⊆ W) (hB : B.card = 6) (hq : Clq G B) :
    P G (W \ B) + 30 ≤ P G W := by
  have := P_union (G := G) (Finset.disjoint_sdiff : Disjoint B (W \ B))
  rw [Finset.union_sdiff_of_subset hBW, P_of_clq hq, hB] at this
  omega

lemma peel_card {W B : Finset V} (hBW : B ⊆ W) (hB : B.card = 6) :
    (W \ B).card + 6 = W.card := by
  have := Finset.card_sdiff_add_card_eq_card hBW
  omega

end Erdos617
end

section
open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Removing a `K6` from an admissible set. -/
lemma peel {W : Finset V} {s : ℕ} (hA : Adm G W) (hα : AlphaLe G W (s + 1)) (hs : s ≤ 4)
    (hK : HasK6 G W) :
    ∃ W' ⊆ W, W'.card + 6 = W.card ∧ AlphaLe G W' s ∧ P G W' + 30 ≤ P G W := by
  obtain ⟨B, hBW, hBc, hBq⟩ := hK
  exact ⟨W \ B, Finset.sdiff_subset, peel_card hBW hBc, peel_alpha hA hα hs hBW hBc hBq,
    peel_P hBW hBc hBq⟩

end Erdos617
end

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem solution {W : Finset V} (hA : Adm G W) (hc : W.card = 31) (hα : AlphaLe G W 5) :
    194 ≤ P G W := by
  by_contra hlt
  have hP : P G W ≤ 192 := by
    obtain ⟨k, hk⟩ := P_even (G := G) W; omega
  -- a first `K6`
  have hK1 : HasK6 G W := by
    by_contra hK
    obtain ⟨v, hv, hmin⟩ := exists_mindeg (G := G) (W := W) (Finset.card_pos.mp (by omega))
    have hmd := mindeg_le (G := G) hv hmin
    rw [hc] at hmd
    have hUα : AlphaLe G (nn G v W) 4 := alpha_nn hv hα
    have hUA : Adm G (nn G v W) := hA.mono (nn_subset v W)
    have hUc : (nn G v W).card = 30 - dg G v W := by have := card_split (G := G) hv; omega
    have hacc := accounting (G := G) hv hmin
    have hUK : ¬ HasK6 G (nn G v W) := fun h => hK (h.mono (nn_subset v W))
    have L25 : ∀ S ⊆ nn G v W, S.card = 25 → P G S ≤ 162 → HasK6 G S :=
      fun S hS hSc hSP => H25 (hUA.mono hS) hSc (hUα.mono hS) hSP
    have hd6 : dg G v W ≤ 6 := by omega
    by_cases hd5 : dg G v W ≤ 5
    · apply hUK
      refine avg_apply 25 (by omega) 162 ?_ L25
      rw [hUc]
      generalize dg G v W = d at hacc hd5
      interval_cases d <;> simp at hacc ⊢ <;> omega
    have hd6' : dg G v W = 6 := by omega
    have hcap := local_cap hA hv hd6'
    have hms := mindeg_sum (G := G) hv hmin
    have hsplit := P_split (G := G) hv
    rw [hd6'] at hms hsplit hUc
    exact hUK (P4 hUA hUc hUα (by omega))
  -- peel three cliques
  obtain ⟨W1, hW1, hW1c, hW1α, hW1P⟩ := peel hA (s := 4) hα (by omega) hK1
  have hA1 : Adm G W1 := hA.mono hW1
  have hK2 := H25 hA1 (by omega) hW1α (by omega)
  obtain ⟨W2, hW2, hW2c, hW2α, hW2P⟩ := peel hA1 (s := 3) hW1α (by omega) hK2
  have hA2 : Adm G W2 := hA1.mono hW2
  have hK3 := Q19 hA2 (by omega) hW2α (by omega)
  obtain ⟨C, hC, hCc, hCα, hCP⟩ := peel hA2 (s := 2) hW2α (by omega) hK3
  have hAC : Adm G C := hA2.mono hC
  have hCc' : C.card = 13 := by omega
  have hCK := no_k6_thirteen hAC hCc' hCα
  -- every vertex of `C` has at least seven neighbours, and some has exactly seven
  have hdeg : ∀ x ∈ C, 7 ≤ dg G x C := by
    intro x hx; have := dg_ge_of_alpha2 hx hCα hCK; omega
  by_cases hex : ∃ x ∈ C, dg G x C = 7
  · obtain ⟨x, hx, hx7⟩ := hex
    have hx5 : (nn G x C).card = 5 := by have := card_split (G := G) hx; omega
    exact terminal hAC hCα hCK hx hx5 (by omega)
  · push Not at hex
    have : 8 * 13 ≤ P G C := by
      rw [P_eq_sum]
      calc 8 * 13 = ∑ _x ∈ C, 8 := by rw [Finset.sum_const, smul_eq_mul, hCc']
        _ ≤ _ := Finset.sum_le_sum (fun x hx => by have := hdeg x hx; have := hex x hx; omega)
    omega
