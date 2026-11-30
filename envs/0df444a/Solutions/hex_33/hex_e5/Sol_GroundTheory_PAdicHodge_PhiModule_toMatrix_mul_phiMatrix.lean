-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.toMatrix_mul_phiMatrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:14:26.418662+00:00
-- url     : https://prove2.me/submissions/54c735fc-d640-4046-8783-f15f9113a2bd

import Mathlib
import Definitions.hex_d4.hex_80.Def_GroundTheory_PAdicHodge_SlopePhiModule
import Theorems.hex_3c.hex_46.Thm_GroundTheory_PAdicHodge_PhiModule_phiMatrix_apply
import Theorems.hex_ad.hex_04.Thm_GroundTheory_PAdicHodge_PhiModule_repr_phi
import Theorems.hex_f7.hex_20.Thm_GroundTheory_PAdicHodge_PhiModule_sum_repr_mul_repr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.PhiModule
open Matrix Module
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R] {φ : R →+* R}
variable {M : Type*} [AddCommGroup M] [Module R M]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace GroundTheory.PAdicHodge.PhiModule
theorem _root_.solution (b b' : Basis ι R M) (Φ : M →ₛₗ[φ] M) :
    b.toMatrix b' * phiMatrix b' Φ = phiMatrix b Φ * (b.toMatrix b').map φ := by
  ext i j
  have h1 : (b.toMatrix b' * phiMatrix b' Φ) i j = b.repr (Φ (b' j)) i := by
    rw [Matrix.mul_apply]
    simp only [Basis.toMatrix_apply, phiMatrix_apply]
    exact sum_repr_mul_repr b b' _ i
  have h2 : (phiMatrix b Φ * (b.toMatrix b').map φ) i j = b.repr (Φ (b' j)) i := by
    rw [repr_phi b Φ (b' j)]
    simp [Matrix.mul_apply, mulVec, dotProduct, Basis.toMatrix_apply]
  rw [h1, h2]
end GroundTheory.PAdicHodge.PhiModule
