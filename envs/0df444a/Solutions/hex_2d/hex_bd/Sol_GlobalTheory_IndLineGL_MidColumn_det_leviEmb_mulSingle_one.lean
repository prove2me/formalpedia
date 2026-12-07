-- Prove2me | solution 1 for GlobalTheory.IndLineGL.MidColumn.det_leviEmb_mulSingle_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:11:13.785739+00:00
-- url     : https://prove2.me/submissions/d7c918b8-e1b2-46f1-9eff-7a0716af2a99

import Mathlib
import Definitions.hex_81.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlCastRfl
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Definitions.hex_10.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalisedParabolicInductionReindexEquiv
import Definitions.hex_57.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorTorusCharacter
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_e9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicInductionColumnEquiv
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_47.hex_d0.Thm_GlobalTheory_SmGL_det_leviEmb
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndLineGL GlobalTheory.IndLineGL.MidColumn
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL
open scoped TensorProduct
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.IndLineGL.MidColumn
theorem _root_.solution (d : Fin 3 → ℕ) {X : Type} [Fintype X] [DecidableEq X]
    (e : (Σ j, Fin (d j)) ≃ X) (h : GL (Fin (d 1)) k) :
    Matrix.GeneralLinearGroup.det (leviEmb k e (Pi.mulSingle (M := fun j : Fin 3 => GL (Fin (d j)) k) 1 h)) =
      Matrix.GeneralLinearGroup.det h := by
  rw [det_leviEmb, Fin.prod_univ_three, Pi.mulSingle_eq_same,
    Pi.mulSingle_eq_of_ne (by decide : (0 : Fin 3) ≠ 1), Pi.mulSingle_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
    map_one, map_one, one_mul, mul_one]
end GlobalTheory.IndLineGL.MidColumn
