-- Prove2me | solution 1 for GlobalTheory.StabLineLevi.gram_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:02:35.017033+00:00
-- url     : https://prove2.me/submissions/03d6ede5-55a8-42b9-b84d-35a482f47ccc

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_c6.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviTorusElementCm
import Definitions.hex_a4.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameDualGram
import Definitions.hex_93.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLevi
import Definitions.hex_fc.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicLeviUnipotentSplit
import Theorems.hex_02.hex_eb.Thm_P2M_GlobalTheory_StabLineLevi_map_vecMulVec__85680397d623
import Theorems.hex_be.hex_2a.Thm_GlobalTheory_StabLineLevi_vmv_zero_left
import Theorems.hex_23.hex_52.Thm_GlobalTheory_StabLineLevi_iota_pi
import Theorems.hex_69.hex_67.Thm_GlobalTheory_FockCompare_Chart_iota_pi
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.StabLineLevi
open Matrix
variable {R : Type} [CommRing R] (c : R →+* R) {d k : ℕ}
variable {c}
variable {J : Matrix (Fin d) (Fin d) R} {ι : Matrix (Fin d) (Fin k) R} {π : Matrix (Fin k) (Fin d) R} {x y : Fin d → R}
variable (hD : vecMulVec x (J *ᵥ fun i => c (y i)) + ι * π - vecMulVec y (J *ᵥ fun i => c (x i)) = 1)
include hD
namespace GlobalTheory.StabLineLevi
theorem _root_.solution (hιx : ιᵀ *ᵥ (J *ᵥ fun i => c (x i)) = 0)
    (hιy : ιᵀ *ᵥ (J *ᵥ fun i => c (y i)) = 0) :
    ιᵀ * J = (ιᵀ * J * ι.map c) * π.map c := by
  have e : (ι * π).map c = ι.map c * π.map c := Matrix.map_mul
  rw [Matrix.mul_assoc, ← e, iota_pi hD, Matrix.map_add _ (map_add c), Matrix.map_sub _ (map_sub c),
    Matrix.map_one _ (map_zero c) (map_one c), map_vecMulVec', map_vecMulVec', Matrix.mul_add, Matrix.mul_sub,
    Matrix.mul_one, mul_vecMulVec, mul_vecMulVec, ← mulVec_mulVec, ← mulVec_mulVec, hιx, hιy, vmv_zero_left,
    vmv_zero_left, sub_zero, add_zero]
end GlobalTheory.StabLineLevi
