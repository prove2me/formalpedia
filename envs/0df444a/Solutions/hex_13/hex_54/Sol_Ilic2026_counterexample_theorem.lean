-- Prove2me | solution 1 for Ilic2026.counterexample_theorem
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T02:41:48.904621+00:00
-- url     : https://prove2.me/submissions/e8d493f3-c6a1-4569-8d92-0113d0f2cfbf

import Theorems.hex_3d.hex_42.Thm_Ilic2026_Gsk_structure
import Theorems.hex_53.hex_1a.Thm_Ilic2026_Gsk_randic_lt
import Theorems.hex_ca.hex_2d.Thm_Ilic2026_zwF_gt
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


/-! ### Transport along a relabelling of the vertices -/

lemma dg_comap {V W : Type*} (G : SimpleGraph W) (f : V ≃ W) (v : V) :
    dg (G.comap f) v = dg G (f v) := by
  unfold dg
  congr 1
  exact Nat.card_congr (f.subtypeEquiv (fun w => by simp))

lemma randic_comap {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph W) (f : V ≃ W) :
    Ilic2026.randic (G.comap f) = Ilic2026.randic G := by
  classical
  unfold Ilic2026.randic
  rw [sum_edges_eq_half (G.comap f) (fun u v => 1 / Real.sqrt (dg _ u * dg _ v))
      (fun u v => by simp only [mul_comm]),
    sum_edges_eq_half G (fun u v => 1 / Real.sqrt (dg _ u * dg _ v))
      (fun u v => by simp only [mul_comm])]
  congr 1
  refine Fintype.sum_equiv f _ _ fun v => ?_
  refine Fintype.sum_equiv f _ _ fun w => ?_
  simp only [comap_adj, dg_comap]

lemma clawFree_comap {V W : Type*} (G : SimpleGraph W) (f : V ≃ W) (h : IsClawFree G) :
    IsClawFree (G.comap f) := by
  intro x a b c hxa hxb hxc hab hac hbc
  simp only [comap_adj] at *
  exact h (f x) (f a) (f b) (f c) hxa hxb hxc (f.injective.ne hab) (f.injective.ne hac)
    (f.injective.ne hbc)

end Ilic2026.GGen

open Ilic2026 Ilic2026.GGen

theorem solution :
    (∀ s k : ℕ, 1 ≤ s → 1 ≤ k → 1 / Real.sqrt s + 1 / Real.sqrt k ≤ 1 / 12 →
      (Gsk s k).Connected ∧ IsClawFree (Gsk s k) ∧ Nat.card (GV s k (3 * k)) = 7 * s * k ∧
        Ilic2026.randic (Gsk s k) < 7 * (s * k : ℝ) / 4) ∧
    ¬ ZhangWuConj4 ∧ ¬ ZhangWuConj3 := by
  have main : ∀ s k : ℕ, 1 ≤ s → 1 ≤ k → 1 / Real.sqrt s + 1 / Real.sqrt k ≤ 1 / 12 →
      (Gsk s k).Connected ∧ IsClawFree (Gsk s k) ∧ Nat.card (GV s k (3 * k)) = 7 * s * k ∧
        Ilic2026.randic (Gsk s k) < 7 * (s * k : ℝ) / 4 := by
    intro s k hs hk h
    obtain ⟨h1, h2, h3, -⟩ := Ilic2026.Gsk_structure s k hs hk
    exact ⟨h1, h2, h3, Ilic2026.Gsk_randic_lt s k hs hk h⟩
  have key : ∃ (n : ℕ) (G : SimpleGraph (Fin n)), 3 ≤ n ∧ G.Connected ∧ IsClawFree G ∧
      Ilic2026.randic G < (n : ℝ) / 4 := by
    have hyp : 1 / Real.sqrt ((576 : ℕ) : ℝ) + 1 / Real.sqrt ((576 : ℕ) : ℝ) ≤ 1 / 12 := by
      rw [show ((576 : ℕ) : ℝ) = 24 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    obtain ⟨h1, h2, h3, h4⟩ := main 576 576 (by norm_num) (by norm_num) hyp
    have hcard : Fintype.card (GV 576 576 (3 * 576)) = 7 * 576 * 576 := by
      rw [← Nat.card_eq_fintype_card]; exact h3
    let e : Fin (7 * 576 * 576) ≃ GV 576 576 (3 * 576) := (Fintype.equivFinOfCardEq hcard).symm
    refine ⟨7 * 576 * 576, (Gsk 576 576).comap e, by norm_num, ?_, ?_, ?_⟩
    · exact (Iso.comap e (Gsk 576 576)).connected_iff.mpr h1
    · exact clawFree_comap _ e h2
    · rw [randic_comap]
      push_cast at h4 ⊢
      linarith
  obtain ⟨n, G, hn, hc, hcf, hlt⟩ := key
  refine ⟨main, ?_, ?_⟩
  · intro hconj
    have := hconj n G (by omega) hc hcf
    linarith
  · intro hconj
    have h1 := hconj n G (by omega) hc hcf
    have h2 := Ilic2026.zwF_gt n hn
    linarith
