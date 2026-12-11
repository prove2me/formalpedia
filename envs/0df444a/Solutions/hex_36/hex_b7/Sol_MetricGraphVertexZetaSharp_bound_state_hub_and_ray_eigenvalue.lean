-- Prove2me | solution 1 for MetricGraphVertexZetaSharp.bound_state_hub_and_ray_eigenvalue
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:23:39.315603+00:00
-- url     : https://prove2.me/submissions/ca19abd9-382f-4f63-a320-80e11a1034d1

import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F

open MetricGraphVertexZetaSharp

theorem solution (d : Nat) (hd : d >= 3) :
    d * ((d - 1) + 1) = d * d ∧
    2 * (d - 1) + (d - 1) * (d - 1) + 1 = d * d := by
  have hsub : (d - 1) + 1 = d := by omega
  refine ⟨?_, ?_⟩
  · rw [hsub]
  · generalize d - 1 = u at hsub ⊢
    rw [← hsub]
    have hexp : (u + 1) * (u + 1) = u * u + 2 * u + 1 := by
      calc (u + 1) * (u + 1) = (u + 1) * u + (u + 1) * 1 := Nat.mul_add _ _ _
      _ = u * u + 1 * u + (u + 1) := by rw [Nat.add_mul, Nat.mul_one]
      _ = u * u + 2 * u + 1 := by omega
    omega
