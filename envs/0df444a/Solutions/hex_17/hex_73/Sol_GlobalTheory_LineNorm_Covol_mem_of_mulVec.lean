-- Prove2me | solution 1 for GlobalTheory.LineNorm.Covol.mem_of_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:09:11.137806+00:00
-- url     : https://prove2.me/submissions/1d6200e1-569c-4f9a-b6b9-6f52ee1e4ff0

import Mathlib
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagFrame
import Definitions.hex_5c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SInfMulNormPlk
import Definitions.hex_df.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SuccessiveMinimaPositiveNorms
import Theorems.hex_b5.hex_61.Thm_GlobalTheory_FlagEmb_GradedNorm_mem_of_mulVec
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LineNorm
open GlobalTheory GlobalTheory.LineNorm GlobalTheory.LineNorm.Covol
open Matrix
namespace GlobalTheory.LineNorm.Covol
theorem _root_.solution {C : Type} [Field C] (W : ValuationSubring C) {J : Type} {n : ℕ} (ι : Fin n → J)
    (u : Matrix J (Fin n) C) (huW : ∀ i j, u i j ∈ W)
    (hu0 : ∀ i j : Fin n, i < j → u (ι i) j = 0) (hu1 : ∀ i, u (ι i) i = 1) (y : Fin n → C)
    (hy : ∀ s, (u *ᵥ y) s ∈ W) (i : Fin n) : y i ∈ W :=
  GlobalTheory.FlagEmb.GradedNorm.mem_of_mulVec W id (u.submatrix ι id) (fun _ _ => huW _ _) hu0 hu1 y
    (fun s => hy (ι s)) i
end GlobalTheory.LineNorm.Covol
