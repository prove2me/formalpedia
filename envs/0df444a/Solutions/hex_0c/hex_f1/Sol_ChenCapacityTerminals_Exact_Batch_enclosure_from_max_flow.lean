-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Batch.enclosure_from_max_flow
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:58:49.017416+00:00
-- url     : https://prove2.me/submissions/3e43b790-a2b8-4aa6-b312-3d0d034685ae

import Theorems.hex_d0.hex_0b.Thm_ChenCapacityTerminals_Exact_Oracle_residual_reachability_min_cut
import Theorems.hex_44.hex_3f.Thm_ChenCapacityTerminals_Exact_optimal_augmented_projection

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (G : Network) (r : ℕ) (J : Finset ℕ) (U : ℝ) (z : ℕ)
    (hG : G.Valid) (hr : r ∈ G.vertices) (hJ : J ⊆ G.vertices \ {r}) (hz : z ∉ G.vertices)
    -- g is a flow from r to the supersink z in the augmented network D + {t → z : t ∈ J} ...
    (g : ℕ → ℕ → ℝ) (val : ℝ)
    (hb : ∀ u v, 0 ≤ g u v ∧ g u v ≤ weight (enclosureNetwork G J U z) {u} {v})
    (hc : ∀ v ∈ (enclosureNetwork G J U z).vertices, v ≠ r → v ≠ z →
      ((enclosureNetwork G J U z).vertices.sum fun u => g u v) -
        ((enclosureNetwork G J U z).vertices.sum fun w => g v w) = 0)
    (hval : ((enclosureNetwork G J U z).vertices.sum fun u => g u z) -
      ((enclosureNetwork G J U z).vertices.sum fun w => g z w) = val)
    -- ... and it is a maximum flow
    (hmax : ∃ X, PairSide (enclosureNetwork G J U z) r z X ∧ cut (enclosureNetwork G J U z) X = val) :
    -- the residual-unreachable set Z, with z removed, minimizes f(X) - U |J ∩ X|
    ∃ Z : Finset ℕ,
      (∀ v, v ∈ Z ↔ v ∈ (enclosureNetwork G J U z).vertices ∧ ¬ Relation.ReflTransGen
        (fun u w => u ∈ (enclosureNetwork G J U z).vertices ∧ w ∈ (enclosureNetwork G J U z).vertices ∧
          (g u w < weight (enclosureNetwork G J U z) {u} {w} ∨ 0 < g w u)) r v) ∧
      cut (enclosureNetwork G J U z) Z = val ∧ Enclosure G r J U (Z.erase z) := by
  have hzV : z ∈ (enclosureNetwork G J U z).vertices := by
    unfold enclosureNetwork; exact mem_insert_self _ _
  obtain ⟨Z, hZ, hopt, hcut⟩ :=
    Oracle.residual_reachability_min_cut (enclosureNetwork G J U z) r z hzV g val hb hc hval hmax
  exact ⟨Z, hZ, hcut, optimal_augmented_projection G r J U z hG hr hJ hz Z hopt⟩
