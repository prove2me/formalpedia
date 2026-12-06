-- Prove2me | solution 1 for DirKECC1549.Main.Supplement.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T02:48:12.495571+00:00
-- url     : https://prove2.me/submissions/701f5e34-7eb5-4c73-a061-4f7753f1396e

import Mathlib
import Definitions.hex_66.hex_7d.Def_DirKECC1549_Main_Supplement_VertexConn

set_option autoImplicit false

open Finset
open Finset DirKECC1549.Main.Supplement

theorem solution {n m : ℕ} (k : ℕ) (hk : 1 ≤ k) (G : Fin m → Fin n × Fin n)
    (B S X T : Finset (Fin n))
    (hSX : Disjoint S X) (hST : Disjoint S T) (hXT : Disjoint X T) (hcover : S ∪ X ∪ T = univ)
    (hXcard : X.card < k) (x y : Fin n) (hx : x ∈ B ∩ S) (hy : y ∈ B ∩ T)
    (hprop : ∀ u ∈ S, ∀ v ∈ T, ¬ KVertexConnected k G u v)
    (K : Finset (Fin n)) (hK : IsKBlock k G K) (hKB : K ⊆ B) :
    K ⊆ (B ∩ S) ∪ (B ∩ X) ∨ K ⊆ (B \ ((B ∩ S) ∪ (B ∩ X))) ∪ (B ∩ X) := by
  classical
  by_cases left : K ⊆ (B ∩ S) ∪ (B ∩ X)
  · exact Or.inl left
  · right
    obtain ⟨v,hv,hvout⟩ := Finset.not_subset.mp left
    have hvB := hKB hv
    have hvT : v ∈ T := by
      have e : v ∈ S ∪ X ∪ T := hcover.symm ▸ mem_univ v
      simp only [mem_union] at e; simp only [mem_union,mem_inter,hvB,true_and,not_or] at hvout; tauto
    intro u hu
    by_cases hx : u ∈ X
    · exact mem_union_right _ (mem_inter.mpr ⟨hKB hu,hx⟩)
    · have hs : u ∉ S := fun h => hprop u h v hvT (hK.2.1 u hu v hv)
      exact mem_union_left _ (mem_sdiff.mpr ⟨hKB hu,by simp [hs,hx]⟩)
