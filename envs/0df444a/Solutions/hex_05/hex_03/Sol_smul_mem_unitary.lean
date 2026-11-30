-- Prove2me | solution 1 for smul_mem_unitary
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:15:38.277342+00:00
-- url     : https://prove2.me/submissions/f2c96183-007b-4f7e-918b-e20348e17f5d

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set Complex
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
theorem _root_.solution {c : ℂ} (hc : star c * c = 1) {V : F →L[ℂ] F}
    (hV : V ∈ unitary (F →L[ℂ] F)) : c • V ∈ unitary (F →L[ℂ] F) := by
  have hc' : c * star c = 1 := by rw [mul_comm]; exact hc
  rw [Unitary.mem_iff] at hV ⊢
  refine ⟨?_, ?_⟩
  · rw [star_smul, smul_mul_smul_comm, hV.1, hc, one_smul]
  · rw [star_smul, smul_mul_smul_comm, hV.2, hc', one_smul]
