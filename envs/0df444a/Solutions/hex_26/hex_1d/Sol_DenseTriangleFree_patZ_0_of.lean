-- Prove2me | solution 1 for DenseTriangleFree.patZ_0_of
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T22:54:16.103802+00:00
-- url     : https://prove2.me/submissions/93a062e2-a303-4d28-89b1-94a7a5a8d3f5

module
public import Mathlib
public import Definitions.hex_e7.hex_98.Def_JinLib_Pairs
public import Definitions.hex_d4.hex_8a.Def_JinLib_Maximal
public import Definitions.hex_b8.hex_96.Def_JinLib_Patterns
public import Theorems.hex_27.hex_92.Thm_DenseTriangleFree_patZ_0
public import Theorems.hex_47.hex_b5.Thm_DenseTriangleFree_mem_sSet


set_option autoImplicit true
@[expose] public section
public section
open DenseTriangleFree
open SimpleGraph
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (h3 : G.CliqueFree 3) (hmax : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
  (hδ : 10 * Fintype.card V < 29 * G.minDegree)
include h3 hmax hδ
namespace DenseTriangleFree
theorem _root_.solution
    (hbest : ∀ (b : V) (W : Fin 5 → V), IsPair G b W → (sSet G b W).card ≤ 1)
    (a : V) (U : Fin 5 → V) (hp : IsPair G a U)
    (hS : sSet G a U = ({0} : Finset (Fin 5))) :
    False := by
  obtain ⟨hU, hn⟩ := hp
  have hin : ∀ j, j ∈ ({0} : Finset (Fin 5)) →
      ∃ t, G.Adj a t ∧ G.Adj (U (j - 1)) t ∧ G.Adj (U (j + 1)) t :=
    fun j hj => (mem_sSet G).1 (by rw [hS]; exact hj)
  have hout : ∀ j, j ∉ ({0} : Finset (Fin 5)) →
      ∀ t, G.Adj a t → G.Adj (U (j - 1)) t → G.Adj (U (j + 1)) t → False :=
    fun j hj t h1 h2 h3 => hj (by rw [← hS]; exact (mem_sSet G).2 ⟨t, h1, h2, h3⟩)
  obtain ⟨v0, hv0a, hv0b, hv0c⟩ := hin 0 (by decide)
  exact patZ_0 G h3 hmax hδ hbest a (U 0) (U 1) (U 2) (U 3) (U 4) v0 (hU 0) (hU 1) (hU 2) (hU 3)
    (hU 4) (hn 1) (hn 2) (hn 3) (hn 4) hv0a hv0b hv0c (hout 1 (by decide)) (hout 2 (by decide))
    (hout 3 (by decide)) (hout 4 (by decide))
end DenseTriangleFree
