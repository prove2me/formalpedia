-- Prove2me | solution 1 for LefebvreVariations.sidorenko_k2t
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-11-29T17:11:24.089293+00:00
-- url     : https://prove2.me/submissions/7aa645e9-2d7e-44ab-8b2e-5639a22b177f

import Mathlib
import Definitions.hex_32.hex_fb.Def_TenChallenges_Sidorenko

set_option autoImplicit false

open Finset

namespace SidAux

variable {V : Type} [Fintype V] (G : SimpleGraph V)

open Classical in
/-- The number of common neighbours of `u` and `v`. -/
noncomputable def codeg (u v : V) : ℕ := (univ.filter fun w => G.Adj u w ∧ G.Adj v w).card

open Classical in
/-- The number of neighbours of `w`. -/
noncomputable def deg (w : V) : ℕ := (univ.filter fun u => G.Adj u w).card

open Classical in
theorem sum_codeg : ∑ u : V, ∑ v : V, codeg G u v = ∑ w : V, deg G w ^ 2 := by
  have h1 : ∀ u v : V, codeg G u v =
      ∑ w : V, (if G.Adj u w then 1 else 0) * (if G.Adj v w then 1 else 0) := by
    intro u v
    unfold codeg
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h1 : G.Adj u w <;> by_cases h2 : G.Adj v w <;> simp [h1, h2]
  have h2 : ∀ w : V, deg G w = ∑ u : V, (if G.Adj u w then 1 else 0) := by
    intro w
    unfold deg
    rw [Finset.card_filter]
  simp only [h1, h2]
  calc ∑ u : V, ∑ v : V, ∑ w : V, (if G.Adj u w then 1 else 0) * (if G.Adj v w then 1 else 0)
      = ∑ u : V, ∑ w : V, ∑ v : V, (if G.Adj u w then 1 else 0) * (if G.Adj v w then 1 else 0) :=
        Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ w : V, ∑ u : V, ∑ v : V, (if G.Adj u w then 1 else 0) * (if G.Adj v w then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ w : V, (∑ u : V, (if G.Adj u w then 1 else 0)) ^ 2 := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [pow_two, Finset.sum_mul_sum]

open Classical in
theorem sum_adj : ∑ u : V, ∑ v : V, (if G.Adj u v then (1 : ℕ) else 0) = ∑ w : V, deg G w := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  unfold deg
  rw [Finset.card_filter]

open Classical in
/-- The inequality, in terms of the two counts. -/
theorem core (hn : 0 < Fintype.card V) (t : ℕ) :
    ((∑ u : V, ∑ v : V, (if G.Adj u v then (1 : ℕ) else 0) : ℕ) /
        (Fintype.card V : ℝ) ^ 2) ^ (2 * t) ≤
      ((∑ u : V, ∑ v : V, codeg G u v ^ t : ℕ) : ℝ) / (Fintype.card V : ℝ) ^ (2 + t) := by
  set n : ℝ := (Fintype.card V : ℝ) with hndef
  have hn0 : 0 < n := by
    rw [hndef]
    exact_mod_cast hn
  set D : ℝ := ∑ w : V, (deg G w : ℝ) with hD
  set S2 : ℝ := ∑ w : V, (deg G w : ℝ) ^ 2 with hS2
  have hA : ((∑ u : V, ∑ v : V, (if G.Adj u v then (1 : ℕ) else 0) : ℕ) : ℝ) = D := by
    rw [sum_adj]
    push_cast
    rfl
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun w _ => Nat.cast_nonneg _
  have hCS : D ^ 2 ≤ n * S2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := fun w => (deg G w : ℝ))
    rwa [Finset.card_univ] at h
  rw [hA]
  rcases t with _ | s
  · have hone : ((∑ u : V, ∑ v : V, codeg G u v ^ 0 : ℕ) : ℝ) = n ^ 2 := by
      simp [Finset.sum_const, Finset.card_univ, hndef]
      ring
    have hdiv : n ^ 2 / n ^ (2 + 0) = 1 := by
      rw [add_zero]
      exact div_self (pow_ne_zero 2 hn0.ne')
    rw [hone, hdiv, Nat.mul_zero, pow_zero]
  · have hPM := pow_sum_div_card_le_sum_pow (s := (univ : Finset (V × V)))
      (f := fun p : V × V => (codeg G p.1 p.2 : ℝ)) (fun _ _ => Nat.cast_nonneg _) s
    have e1 : ∑ p : V × V, (codeg G p.1 p.2 : ℝ) = S2 := by
      rw [Fintype.sum_prod_type]
      have h := congrArg (fun k : ℕ => (k : ℝ)) (sum_codeg G)
      push_cast at h
      exact h
    have e2 : ((univ : Finset (V × V)).card : ℝ) = n ^ 2 := by
      rw [Finset.card_univ, Fintype.card_prod]
      push_cast
      ring
    have e3 : ∑ p : V × V, (codeg G p.1 p.2 : ℝ) ^ (s + 1) =
        ((∑ u : V, ∑ v : V, codeg G u v ^ (s + 1) : ℕ) : ℝ) := by
      rw [Fintype.sum_prod_type]
      push_cast
      rfl
    rw [e1, e2, e3] at hPM
    have hS20 : 0 ≤ S2 := Finset.sum_nonneg fun w _ => by positivity
    have h1 : (D ^ 2 / n) ^ (s + 1) ≤ S2 ^ (s + 1) := by
      refine pow_le_pow_left₀ (by positivity) ?_ _
      rw [div_le_iff₀ hn0]
      linarith
    have key : (D / n ^ 2) ^ (2 * (s + 1)) =
        (D ^ 2 / n) ^ (s + 1) / (n ^ 2) ^ s / n ^ (2 + (s + 1)) := by
      have ex1 : 2 * (2 * (s + 1)) = 4 * (s + 1) := by omega
      have ex2 : s + 1 + (2 * s + (2 + (s + 1))) = 4 * (s + 1) := by omega
      have l : (D / n ^ 2) ^ (2 * (s + 1)) = D ^ (2 * (s + 1)) / n ^ (4 * (s + 1)) := by
        rw [div_pow, ← pow_mul, ex1]
      have r : (D ^ 2 / n) ^ (s + 1) / (n ^ 2) ^ s / n ^ (2 + (s + 1)) =
          D ^ (2 * (s + 1)) / n ^ (4 * (s + 1)) := by
        rw [div_pow, ← pow_mul D 2 (s + 1), ← pow_mul n 2 s, div_div, div_div, ← pow_add,
          ← pow_add, ex2]
      rw [l, r]
    rw [key]
    have hpos : 0 < n ^ (2 + (s + 1)) := by positivity
    have hpos2 : 0 < (n ^ 2) ^ s := by positivity
    refine div_le_div_of_nonneg_right ?_ hpos.le
    exact (div_le_div_of_nonneg_right h1 hpos2.le).trans hPM

/-! ### Counting homomorphisms -/

open Classical in
/-- Homomorphisms from an edge: ordered pairs of adjacent vertices. -/
theorem card_hom_edge :
    Nat.card {f : Fin 2 → V // ∀ ⦃a b : Fin 2⦄, (SimpleGraph.completeGraph (Fin 2)).Adj a b →
      G.Adj (f a) (f b)} = ∑ u : V, ∑ v : V, (if G.Adj u v then (1 : ℕ) else 0) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  rw [Fintype.sum_equiv (finTwoArrowEquiv V) _
    (fun p : V × V => if G.Adj p.1 p.2 then (1 : ℕ) else 0) (fun f => ?_), Fintype.sum_prod_type]
  have hiff : (∀ ⦃a b : Fin 2⦄, (SimpleGraph.completeGraph (Fin 2)).Adj a b → G.Adj (f a) (f b)) ↔
      G.Adj (f 0) (f 1) := by
    constructor
    · intro h
      exact h (a := 0) (b := 1) (by simp)
    · intro h a b hab
      fin_cases a <;> fin_cases b
      · simp at hab
      · exact h
      · exact h.symm
      · simp at hab
  show (if (∀ ⦃a b : Fin 2⦄, (SimpleGraph.completeGraph (Fin 2)).Adj a b → G.Adj (f a) (f b)) then 1 else 0) =
    if G.Adj (f 0) (f 1) then (1 : ℕ) else 0
  rw [if_congr hiff rfl rfl]

open Classical in
/-- Homomorphisms from `K_{2,t}`: a pair of vertices and `t` common neighbours. -/
theorem card_hom_bip (t : ℕ) :
    Nat.card {f : Fin 2 ⊕ Fin t → V // ∀ ⦃a b : Fin 2 ⊕ Fin t⦄,
      (completeBipartiteGraph (Fin 2) (Fin t)).Adj a b → G.Adj (f a) (f b)} =
      ∑ u : V, ∑ v : V, codeg G u v ^ t := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  rw [Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow (Fin 2) (Fin t) V) _
    (fun p : (Fin 2 → V) × (Fin t → V) => if ∀ i j, G.Adj (p.1 i) (p.2 j) then (1 : ℕ) else 0)
    (fun f => ?_), Fintype.sum_prod_type]
  · rw [Fintype.sum_equiv (finTwoArrowEquiv V) _
      (fun q : V × V => codeg G q.1 q.2 ^ t) (fun g => ?_), Fintype.sum_prod_type]
    show ∑ h : Fin t → V, (if ∀ i j, G.Adj (g i) (h j) then (1 : ℕ) else 0) =
      codeg G (g 0) (g 1) ^ t
    unfold codeg
    rw [← Finset.card_filter, ← Fintype.card_piFinset_const]
    congr 1
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hh j
      exact ⟨hh 0 j, hh 1 j⟩
    · intro hh i j
      fin_cases i
      · exact (hh j).1
      · exact (hh j).2
  · have hiff : (∀ ⦃a b : Fin 2 ⊕ Fin t⦄, (completeBipartiteGraph (Fin 2) (Fin t)).Adj a b →
        G.Adj (f a) (f b)) ↔ ∀ i j, G.Adj (f (Sum.inl i)) (f (Sum.inr j)) := by
      constructor
      · intro h i j
        exact h (a := Sum.inl i) (b := Sum.inr j) (by simp)
      · intro h a b hab
        rcases a with i | j <;> rcases b with i' | j'
        · simp at hab
        · exact h i j'
        · exact (h i' j).symm
        · simp at hab
    show (if (∀ ⦃a b : Fin 2 ⊕ Fin t⦄, (completeBipartiteGraph (Fin 2) (Fin t)).Adj a b →
        G.Adj (f a) (f b)) then 1 else 0) =
      if ∀ i j, G.Adj (f (Sum.inl i)) (f (Sum.inr j)) then (1 : ℕ) else 0
    rw [if_congr hiff rfl rfl]

theorem card_edges (t : ℕ) :
    Nat.card (completeBipartiteGraph (Fin 2) (Fin t)).edgeSet = 2 * t := by
  rw [Nat.card_coe_set_eq, Set.ncard, SimpleGraph.encard_edgeSet_completeBipartiteGraph]
  simp

end SidAux

open SidAux in
theorem solution (t : ℕ) {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    SidorenkoFor (completeBipartiteGraph (Fin 2) (Fin t)) G := by
  unfold SidorenkoFor homDensity
  rw [card_hom_edge, card_hom_bip, card_edges, ge_iff_le]
  have hn : 0 < Fintype.card V := Fintype.card_pos
  have h := core G hn t
  simpa using h


