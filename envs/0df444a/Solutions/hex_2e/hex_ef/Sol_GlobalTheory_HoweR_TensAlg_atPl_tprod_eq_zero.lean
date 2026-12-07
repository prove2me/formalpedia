-- Prove2me | solution 1 for GlobalTheory.HoweR.TensAlg.atPl_tprod_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:56:06.728122+00:00
-- url     : https://prove2.me/submissions/6a1c73ec-55e0-4e44-9df1-356814217450

import Mathlib
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_62.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HoweFiniteLengthUniqueMaximalOfCyclicStatement
import Definitions.hex_88.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGoodGlRepPiTensorActionAtFactorAndCommuteStatement
import Definitions.hex_68.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlActionQuadraticRelationModuloPiTensorAtFactorStatement
import Definitions.hex_8a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemPiTensorSpanAllFactorsOfJointKernelStatement
import Definitions.hex_64.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiTensorSpanAllFactorsSupFiniteSingletonStatement
import Definitions.hex_86.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodCyclicModuloSpanSomeFactorStatement
import Definitions.hex_9e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HoweFiniteLengthTensorProductFactors
import Theorems.hex_1a.hex_46.Thm_GlobalTheory_HoweR_TensAlg_atPl_tprod
import Theorems.hex_d3.hex_bd.Thm_GlobalTheory_DegKeep_atPl_tprod
import Theorems.hex_8a.hex_e4.Thm_GlobalTheory_FockVac_atPl_tprod
import Theorems.hex_51.hex_7b.Thm_GlobalTheory_HoweR_JointKer_atPl_tprod
import Theorems.hex_b1.hex_b8.Thm_GlobalTheory_HoweR_TensQuad_atPl_tprod
import Theorems.hex_df.hex_7a.Thm_GlobalTheory_RealLift_DConst_atPl_tprod
import Theorems.hex_33.hex_4b.Thm_GlobalTheory_RealLift_PolRangePf_atPl_tprod
import Theorems.hex_de.hex_ba.Thm_GlobalTheory_RealLift_atPl_tprod
import Theorems.hex_4a.hex_22.Thm_GlobalTheory_TensIrr_atPl_tprod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
open GlobalTheory GlobalTheory.HoweR GlobalTheory.HoweR.TensAlg
variable {T : Type} [Fintype T] [DecidableEq T] {V : T → Type} [∀ w, AddCommGroup (V w)] [∀ w, Module ℂ (V w)]
namespace GlobalTheory.HoweR.TensAlg
theorem _root_.solution (w : T) (L : Module.End ℂ (V w)) (v : ∀ i, V i) (h : L (v w) = 0) :
    atPl w L (PiTensorProduct.tprod ℂ v) = 0 := by
  rw [atPl_tprod, h]
  exact MultilinearMap.map_update_zero _ _ _
end GlobalTheory.HoweR.TensAlg
