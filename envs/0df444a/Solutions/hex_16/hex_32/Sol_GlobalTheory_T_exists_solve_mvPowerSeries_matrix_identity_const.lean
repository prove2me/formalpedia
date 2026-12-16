-- Prove2me | solution 1 for GlobalTheory.T.exists_solve_mvPowerSeries_matrix_identity_const
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T13:37:34.431624+00:00
-- url     : https://prove2.me/submissions/dd08a150-a313-4ef8-9d3a-51358029ffba

import Mathlib
import Definitions.hex_5a.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSolveMvPowerSeriesMatrixIdentityConst
import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
import Definitions.hex_e5.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfForallMemFilt
import Definitions.hex_cc.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSolveMvPowerSeriesMatrixIdentityConstStatement
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.FormalOrigin GlobalTheory.FormalOrigin.Extend
set_option maxHeartbeats 1000000
theorem _root_.solution : ∀ (n : ℕ) (R : Type) [CommRing R] (J : Fin n → Fin n → MvPowerSeries (Fin n) R), (∀ i j, MvPowerSeries.constantCoeff (J i j) = if i = j then 1 else 0) → ∀ b : Fin n → MvPowerSeries (Fin n) R, ∃ G : Fin n → MvPowerSeries (Fin n) R, ∀ i, ∑ j, G j * J i j = b i := by
  intro n R _ J hJ b
  let M : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) R) := Matrix.of J
  have hdet : IsUnit M.det := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, RingHom.map_det]
    have : (MvPowerSeries.constantCoeff).mapMatrix M = 1 := by
      ext i j; simp [M, hJ, Matrix.one_apply]
    rw [this, Matrix.det_one]; exact isUnit_one
  refine ⟨Matrix.mulVec M⁻¹ b, fun i => ?_⟩
  have h := congrFun (Matrix.mulVec_mulVec b M M⁻¹) i
  rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec] at h
  rw [← h]
  simp [Matrix.mulVec, dotProduct, M, mul_comm]
