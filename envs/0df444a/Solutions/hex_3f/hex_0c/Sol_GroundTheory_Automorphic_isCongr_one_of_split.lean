-- Prove2me | solution 1 for GroundTheory.Automorphic.isCongr_one_of_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T13:16:46.422221+00:00
-- url     : https://prove2.me/submissions/298fb06c-fdc4-49a8-8268-79718e4590d6

import Mathlib
import Definitions.hex_01.hex_e8.Def_GroundTheory_AutomorphicForms_HermitianHasse
import Definitions.hex_49.hex_8c.Def_GroundTheory_AutomorphicForms_HermitianClassification
import Definitions.hex_a1.hex_a6.Def_GroundTheory_AutomorphicForms_HermitianExistenceLocal
import Theorems.hex_e0.hex_84.Thm_GroundTheory_Automorphic_IsHermitianFor_map
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map
import Theorems.hex_b2.hex_c1.Thm_GroundTheory_Automorphic_map_fst_map_conjHom_prod
import Theorems.hex_06.hex_b2.Thm_GroundTheory_Automorphic_map_snd_map_conjHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module Matrix
variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace GroundTheory.Automorphic
theorem _root_.solution (H : Matrix ι ι (F × F)) (hH : IsHermitianFor (conjHom F (F × F)) H)
    (hu : IsUnit H.det) : IsCongr (conjHom F (F × F)) H 1 := by
  set A := H.map (RingHom.fst F F) with hA_def
  have hA : IsUnit A.det := by
    rw [hA_def, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hu.map _
  have hHsnd : H.map (RingHom.snd F F) = Aᵀ := by
    conv_lhs => rw [← hH]
    rw [transpose_map, map_snd_map_conjHom_prod]
  set P : Matrix ι ι (F × F) := fun i j => (A⁻¹ i j, (1 : Matrix ι ι F) i j) with hP_def
  have hPfst : P.map (RingHom.fst F F) = A⁻¹ := by ext i j; rfl
  have hPsnd : P.map (RingHom.snd F F) = 1 := by ext i j; rfl
  have hP : IsUnit P.det := by
    rw [Prod.isUnit_iff]
    constructor
    · change IsUnit ((RingHom.fst F F) P.det)
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hPfst]
      exact (Matrix.isUnit_nonsing_inv_det_iff.2 hA)
    · change IsUnit ((RingHom.snd F F) P.det)
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hPsnd, det_one]
      exact isUnit_one
  refine ⟨P, hP, ?_⟩
  have h1 : ((P.map (conjHom F (F × F)))ᵀ * H * P).map (RingHom.fst F F) =
      (1 : Matrix ι ι (F × F)).map (RingHom.fst F F) := by
    rw [Matrix.map_mul, Matrix.map_mul, transpose_map, map_fst_map_conjHom_prod, hPsnd, hPfst,
      Matrix.map_one _ (map_zero _) (map_one _), transpose_one, Matrix.one_mul,
      Matrix.mul_nonsing_inv _ hA]
  have h2 : ((P.map (conjHom F (F × F)))ᵀ * H * P).map (RingHom.snd F F) =
      (1 : Matrix ι ι (F × F)).map (RingHom.snd F F) := by
    rw [Matrix.map_mul, Matrix.map_mul, transpose_map, map_snd_map_conjHom_prod, hPsnd, hPfst,
      hHsnd, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, ← transpose_mul,
      Matrix.mul_nonsing_inv _ hA, transpose_one]
  funext i j
  exact Prod.ext (congrFun (congrFun h1 i) j) (congrFun (congrFun h2 i) j)
end GroundTheory.Automorphic
