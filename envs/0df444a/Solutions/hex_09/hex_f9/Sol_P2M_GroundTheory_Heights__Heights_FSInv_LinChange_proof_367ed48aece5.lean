-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FSInv_LinChange_proof_367ed48aece5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:42:46.035978+00:00
-- url     : https://prove2.me/submissions/84bf2a33-11da-4b54-adee-64b7e18a8021

import Mathlib
import Definitions.hex_f2.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_Statements
import Definitions.hex_a9.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_PLinChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open scoped LinearAlgebra.Projectivization ComplexConjugate Matrix ENNReal
open MeasureTheory Set MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.FSInv
open CP
namespace GroundTheory.Heights₂.Heights.FSInv
namespace LinChange
theorem _root_.solution : LinChange.Statement := by
  intro n f hf g hg
  set L := f.restrictScalars ℝ
  have hdet : LinearMap.det L = Complex.normSq (LinearMap.det f) := by
    rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
  have hpos : 0 < Complex.normSq (LinearMap.det f) := Complex.normSq_pos.mpr hf
  have hL : LinearMap.det L ≠ 0 := by rw [hdet]; exact hpos.ne'
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Fin n → ℂ)) hL
  have hLm : Measurable L := L.continuous_of_finiteDimensional.measurable
  have e : ∫⁻ z, g (f z) = ∫⁻ z, g (L z) := rfl
  rw [e, ← lintegral_map hg hLm, hmap, lintegral_smul_measure, hdet, abs_inv, abs_of_pos hpos,
    smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul hpos.le, mul_inv_cancel₀ hpos.ne',
    ENNReal.ofReal_one, one_mul]
end LinChange
end GroundTheory.Heights₂.Heights.FSInv
