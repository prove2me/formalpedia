-- Prove2me | solution 1 for PolyaBridge.mem_partialEigenspace_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:11:49.523135+00:00
-- url     : https://prove2.me/submissions/a40f535f-04b7-4152-9b7a-a00181f53ed7

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
set_option synthInstance.maxHeartbeats 200000
noncomputable section
noncomputable section
noncomputable section
open PolyaBridge
variable {𝕜 H : Type*} [Field 𝕜] [AddCommGroup H] [Module 𝕜 H]
namespace PolyaBridge
theorem _root_.solution (A : H →ₗ.[𝕜] H) (lam : 𝕜) (x : H) :
    x ∈ partialEigenspace A lam ↔
      ∃ hx : x ∈ A.domain, A ⟨x, hx⟩ = lam • x := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u.property, ?_⟩
    have h := LinearMap.mem_ker.mp hu
    change A u - lam • (u : H) = 0 at h
    exact sub_eq_zero.mp h
  · rintro ⟨hx, hAx⟩
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    apply LinearMap.mem_ker.mpr
    change A ⟨x, hx⟩ - lam • x = 0
    exact sub_eq_zero.mpr hAx
end PolyaBridge
