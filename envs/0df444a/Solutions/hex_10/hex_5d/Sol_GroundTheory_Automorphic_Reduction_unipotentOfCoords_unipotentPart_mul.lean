-- Prove2me | solution 1 for GroundTheory.Automorphic.Reduction.unipotentOfCoords_unipotentPart_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:18:44.79018+00:00
-- url     : https://prove2.me/submissions/32c3db36-e195-4a2b-8cb6-45dea74e24a4

import Mathlib
import Definitions.hex_cf.hex_07.Def_GroundTheory_AutomorphicForms_ReductionLocalVolumeTorus
import Definitions.hex_31.hex_24.Def_GroundTheory_AutomorphicForms_RealIwasawaIntegration
import Definitions.hex_4e.hex_f2.Def_GroundTheory_AutomorphicForms_ReductionLocalVolumeGL
import Theorems.hex_58.hex_96.Thm_GroundTheory_Automorphic_Reduction_apply_self_ne_zero_of_isUpperTriangular
import Theorems.hex_3c.hex_59.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_castSucc
import Theorems.hex_04.hex_0b.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_last
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_castSucc
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_last
attribute [local simp] GroundTheory.Automorphic.coe_diagConj
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one



set_option autoImplicit false
open MeasureTheory Measure Set Matrix
open scoped NNReal ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
variable [MeasurableSpace (GL (Fin (m + 1)) 𝕜)] [BorelSpace (GL (Fin (m + 1)) 𝕜)]
variable {n : ℕ}
namespace GroundTheory.Automorphic.Reduction
theorem _root_.solution {b : GL (Fin n) 𝕜}
    (hb : (b : Matrix (Fin n) (Fin n) 𝕜).IsUpperTriangular) :
    ((unipotentOfCoords (unipotentPart (b : Matrix (Fin n) (Fin n) 𝕜)) : GL (Fin n) 𝕜) :
      Matrix (Fin n) (Fin n) 𝕜) * diagonal (fun i => (b : Matrix (Fin n) (Fin n) 𝕜) i i) =
      (b : Matrix (Fin n) (Fin n) 𝕜) := by
  ext i j
  rw [mul_diagonal, coe_unipotentOfCoords, Matrix.add_apply, one_apply, strictUpperMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · by_cases h : i < j
    · simp only [hij, h, if_false, dite_true, zero_add, unipotentPart]
      rw [div_mul_cancel₀ _ (apply_self_ne_zero_of_isUpperTriangular hb j)]
    · simp only [hij, h, if_false, dite_false, add_zero, zero_mul]
      exact (hb (lt_of_le_of_ne (not_lt.1 h) (Ne.symm hij))).symm
end GroundTheory.Automorphic.Reduction
