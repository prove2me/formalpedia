-- Prove2me | solution 1 for Ilic2026.line_graph_theorem
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T02:52:32.763643+00:00
-- url     : https://prove2.me/submissions/44155ada-51df-4690-8dc0-2083544f2b23

import Theorems.hex_b7.hex_94.Thm_Ilic2026_line_degree
import Theorems.hex_5c.hex_15.Thm_Ilic2026_index_chain
import Theorems.hex_76.hex_e1.Thm_Ilic2026_line_modRandic_ge
import Theorems.hex_d0.hex_6a.Thm_Ilic2026_line_harmonic_eq_iff
import Definitions.hex_f8.hex_57.Def_Ilic2026_Defs
import Mathlib

open SimpleGraph

namespace Ilic2026.GGen

variable {V : Type*}

lemma dg_eq_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    dg G v = G.degree v := by
  unfold dg
  rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]

lemma dg_eq_sum [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    dg G v = ∑ w, if G.Adj v w then (1 : ℝ) else 0 := by
  rw [dg_eq_degree, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter,
    Finset.natCast_card_filter]

lemma sum_darts_prod [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : V → V → ℝ) :
    ∑ d : G.Dart, F d.fst d.snd = ∑ v, ∑ w, if G.Adj v w then F v w else 0 := by
  rw [← Fintype.sum_prod_type' (f := fun v w => if G.Adj v w then F v w else 0),
    ← Finset.sum_filter]
  have himg : (Finset.univ.filter fun p : V × V => G.Adj p.1 p.2)
      = Finset.univ.image (Dart.toProd : G.Dart → V × V) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      exact ⟨⟨p, h⟩, rfl⟩
    · rintro ⟨d, rfl⟩
      exact d.adj
  rw [himg, Finset.sum_image (fun x _ y _ h => Dart.toProd_injective h)]

lemma sum_darts_edge2 [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : V → V → ℝ) (hF : ∀ u v, F u v = F v u) :
    ∑ d : G.Dart, F d.fst d.snd = 2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨F, hF⟩ e := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := G.edgeFinset)
    (g := fun d : G.Dart => d.edge) (fun d _ => by simp) (fun d => F d.fst d.snd),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  induction e using Sym2.ind with
  | _ u v =>
    have h : G.Adj u v := by simpa using he
    have hfib : (Finset.univ.filter fun d' : G.Dart => d'.edge = s(u, v))
        = {(⟨(u, v), h⟩ : G.Dart), (⟨(u, v), h⟩ : G.Dart).symm} :=
      Dart.edge_fiber (⟨(u, v), h⟩ : G.Dart)
    rw [hfib, Finset.sum_pair (Dart.symm_ne _).symm]
    simp only [Dart.symm_mk, Prod.swap_prod_mk, Sym2.lift_mk]
    rw [hF v u]
    ring

lemma sum_edges_eq_half [Fintype V] (G : SimpleGraph V) {_ : Fintype G.edgeSet}
    [DecidableRel G.Adj] (F : V → V → ℝ) (hF : ∀ u v, F u v = F v u) :
    ∑ e ∈ G.edgeFinset, Sym2.lift ⟨F, hF⟩ e
      = 1 / 2 * ∑ v, ∑ w, if G.Adj v w then F v w else 0 := by
  classical
  have h1 := sum_darts_edge2 G F hF
  have h2 := sum_darts_prod G F
  rw [← h2, h1, ← mul_assoc, show (1 : ℝ) / 2 * 2 = 1 by norm_num, one_mul]
  congr!


end Ilic2026.GGen

open SimpleGraph

namespace Ilic2026.LineThm

open Ilic2026 Ilic2026.GGen

variable {V : Type*}

lemma sum_dg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v, dg G v = 2 * (Nat.card G.edgeSet : ℝ) := by
  have h := G.sum_degrees_eq_twice_card_edges
  rw [edgeFinset_card, ← Nat.card_eq_fintype_card] at h
  have h' : ((∑ v, G.degree v : ℕ) : ℝ) = ((2 * Nat.card G.edgeSet : ℕ) : ℝ) := by
    exact_mod_cast congrArg (Nat.cast (R := ℝ)) h
  push_cast at h'
  rw [← h']
  exact Finset.sum_congr rfl fun v _ => dg_eq_degree G v

/-- The Randić index of a regular graph of positive degree is half its order. -/
lemma randic_regular [Fintype V] (G : SimpleGraph V) (c : ℝ) (hc : 0 < c)
    (h : ∀ v, dg G v = c) : Ilic2026.randic G = (Fintype.card V : ℝ) / 2 := by
  classical
  unfold Ilic2026.randic
  rw [sum_edges_eq_half G (fun u v => 1 / Real.sqrt (dg G u * dg G v))
    (fun u v => by simp only [mul_comm])]
  have h1 : ∀ v : V, ∑ w, (if G.Adj v w then 1 / Real.sqrt (dg G v * dg G w) else 0) = 1 := by
    intro v
    have hs := dg_eq_sum G v
    rw [h v] at hs
    have h3 : ∀ w : V, (if G.Adj v w then 1 / Real.sqrt (dg G v * dg G w) else 0)
        = 1 / c * (if G.Adj v w then (1 : ℝ) else 0) := by
      intro w
      rw [h v, h w, Real.sqrt_mul_self hc.le]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun w _ => h3 w), ← Finset.mul_sum, ← hs]
    field_simp
  rw [Finset.sum_congr rfl (fun v _ => h1 v)]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  ring

end Ilic2026.LineThm

open Ilic2026 Ilic2026.GGen Ilic2026.LineThm

theorem solution {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hδ : ∀ v, 2 ≤ G.degree v) :
    Ilic2026.harmonic G.lineGraph ≤ Ilic2026.randic G.lineGraph ∧
    Ilic2026.modRandic G.lineGraph ≤ Ilic2026.harmonic G.lineGraph ∧
    (Fintype.card V : ℝ) / 2 ≤ Ilic2026.modRandic G.lineGraph ∧
    Ilic2026.randic G ≤ (Fintype.card V : ℝ) / 2 ∧
    (Ilic2026.harmonic G.lineGraph = (Fintype.card V : ℝ) / 2 ↔ ∀ v, G.degree v = 2) ∧
    (Ilic2026.randic G.lineGraph = Ilic2026.randic G ↔ ∀ v, G.degree v = 2) := by
  classical
  obtain ⟨hL1, hL2, -⟩ := Ilic2026.index_chain G.lineGraph
  obtain ⟨-, -, hG3⟩ := Ilic2026.index_chain G
  have hlow := Ilic2026.line_modRandic_ge G hδ
  have hiff := Ilic2026.line_harmonic_eq_iff G hδ
  refine ⟨hL2, hL1, hlow, hG3, hiff, ?_⟩
  constructor
  · intro h
    exact hiff.mp (le_antisymm (by linarith) (by linarith))
  · intro h
    have h2 : ∀ v, dg G v = 2 := fun v => by rw [dg_eq_degree, h v]; norm_num
    have hx : ∀ e : G.edgeSet, dg G.lineGraph e = 2 := by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        rw [Ilic2026.line_degree G ⟨s(u, v), he⟩ u v rfl, h2 u, h2 v]
        norm_num
    have hs := sum_dg G
    rw [Finset.sum_congr rfl (fun v _ => h2 v), Nat.card_eq_fintype_card] at hs
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    rw [randic_regular G 2 (by norm_num) h2, randic_regular G.lineGraph 2 (by norm_num) hx]
    linarith
