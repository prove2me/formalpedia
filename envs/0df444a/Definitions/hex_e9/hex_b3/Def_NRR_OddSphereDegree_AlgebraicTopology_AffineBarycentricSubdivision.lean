-- Prove2me | Definitions.hex_e9.hex_b3.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineBarycentricSubdivision
-- name    : NRR_OddSphereDegree_AlgebraicTopology_AffineBarycentricSubdivision
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T21:11:23.280487+00:00
-- url     : https://prove2.me/theorems/e9b377d0-1b3c-4df9-93cb-46d26bf1215b
-- title:
--   Affine Barycentric Subdivision
-- statement:
--   Definitions and structural lemmas for Affine Barycentric Subdivision, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AffineBarycentricSubdivision.lean

import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Tactic
set_option autoImplicit true
open scoped BigOperators
open Finset
namespace SphereOddDegree
namespace AffineBarycentricSubdivision
abbrev Delta (n : ℕ) := ↑(stdSimplex ℝ (Fin (n + 1)))
def prefixVertex (n : ℕ) (π : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    Fin (k.val + 1) → Fin (n + 1) :=
  fun i => π ⟨i.val, by
    have hi : i.val < k.val + 1 := i.isLt
    have hk : k.val < n + 1 := k.isLt
    omega⟩
noncomputable def prefixBarycenter (n : ℕ) (π : Equiv.Perm (Fin (n + 1)))
    (k : Fin (n + 1)) : Delta n :=
  stdSimplex.map (S := ℝ) (prefixVertex n π k)
    (stdSimplex.barycenter (X := Fin (k.val + 1)) (𝕜 := ℝ))
noncomputable def affineSubdivMapFun (n : ℕ) (π : Equiv.Perm (Fin (n + 1)))
    (x : Delta n) : Fin (n + 1) → ℝ :=
  fun j => ∑ k : Fin (n + 1), (x k) * (prefixBarycenter n π k j)
theorem affineSubdivMapFun_nonneg (n : ℕ) (π : Equiv.Perm (Fin (n + 1)))
    (x : Delta n) (j : Fin (n + 1)) :
    0 ≤ affineSubdivMapFun n π x j := by
  unfold affineSubdivMapFun
  exact Finset.sum_nonneg fun k _ =>
    mul_nonneg (stdSimplex.zero_le x k) (stdSimplex.zero_le (prefixBarycenter n π k) j)
theorem affineSubdivMapFun_sum_eq_one (n : ℕ) (π : Equiv.Perm (Fin (n + 1)))
    (x : Delta n) :
    (∑ j : Fin (n + 1), affineSubdivMapFun n π x j) = 1 := by
  unfold affineSubdivMapFun
  rw [Finset.sum_comm]
  have hk : ∀ k : Fin (n + 1),
      (∑ j : Fin (n + 1), x k * prefixBarycenter n π k j) = x k := by
    intro k
    rw [← Finset.mul_sum, stdSimplex.sum_eq_one, mul_one]
  rw [Finset.sum_congr rfl (fun k _ => hk k)]
  exact stdSimplex.sum_eq_one x
noncomputable def affineSubdivMap (n : ℕ) (π : Equiv.Perm (Fin (n + 1))) :
    Delta n → Delta n :=
  fun x => ⟨affineSubdivMapFun n π x,
    ⟨affineSubdivMapFun_nonneg n π x, affineSubdivMapFun_sum_eq_one n π x⟩⟩
end AffineBarycentricSubdivision
end SphereOddDegree


