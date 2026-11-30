-- Prove2me | solution 1 for GlobalTheory.MinusculeCosetsProof.exists_range_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:53:06.694507+00:00
-- url     : https://prove2.me/submissions/c0ac1eb5-0b4a-4552-9d15-b30ff10ca3d5

import Mathlib
import Definitions.hex_a0.hex_7c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_LatticeCosetUniformizer
import Definitions.hex_65.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOfMemDoubleCosetK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MinusculeCosetsProof
open Matrix IsLocalRing GlobalTheory.IndefiniteRowSideFullHecke.LatticeCosetUniformizer
variable {O F : Type} [CommRing O] [Field F] [Algebra O F] {n : ℕ}
variable [IsLocalRing O]
namespace GlobalTheory.MinusculeCosetsProof
theorem _root_.solution {K : Type} [Field K] (D : Matrix (Fin n) (Fin n) K)
    (U : Submodule K (Fin n → K)) (hU : Module.finrank K U = D.rank) :
    ∃ M : Matrix (Fin n) (Fin n) K, IsUnit M.det ∧ LinearMap.range (M * D).mulVecLin = U := by
  have f : LinearMap.range D.mulVecLin ≃ₗ[K] U := LinearEquiv.ofFinrankEq _ _ hU.symm
  obtain ⟨e, he⟩ := Submodule.exists_linearEquiv_restrict_eq f
  refine ⟨LinearMap.toMatrix' (e : (Fin n → K) →ₗ[K] (Fin n → K)), ?_, ?_⟩
  · rw [LinearMap.det_toMatrix']
    exact e.isUnit_det'
  · rw [Matrix.mulVecLin_mul, ← Matrix.toLin'_apply' (LinearMap.toMatrix' _),
      Matrix.toLin'_toMatrix', LinearMap.range_comp]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have := he ⟨y, hy⟩
      simp only [LinearEquiv.coe_coe]
      rw [← this]
      exact (f ⟨y, hy⟩).2
    · intro hx
      refine ⟨(f.symm ⟨x, hx⟩ : _), (f.symm ⟨x, hx⟩).2, ?_⟩
      simp only [LinearEquiv.coe_coe]
      rw [← he]
      simp
end GlobalTheory.MinusculeCosetsProof
