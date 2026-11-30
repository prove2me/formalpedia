-- Prove2me | solution 1 for GlobalTheory.KZ.HeckeComm.comm_UD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:02:20.945157+00:00
-- url     : https://prove2.me/submissions/c5611f02-655e-4f6c-927b-6a28518c63a2

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_e8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeLetterPreservesBasisSet
import Definitions.hex_bb.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HermiteRightFactorOfPrimeDvdDetStatement
import Definitions.hex_d4.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Sl2CoprimeFactorizationUniqueStatement
import Definitions.hex_df.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeStableCongruenceConjDiamondMatrixStatement
import Definitions.hex_43.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondMatrixMulCommModGamma1CapGamma0Statement
import Definitions.hex_bd.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerBAdmissibleHeckeCommute
import Theorems.hex_52.hex_f5.Thm_GlobalTheory_KZ_HeckeComm_det_repU
import Theorems.hex_d2.hex_12.Thm_GlobalTheory_KZ_HeckeComm_classU
import Theorems.hex_71.hex_a4.Thm_GlobalTheory_KZ_HeckeComm_sum_diam
import Theorems.hex_43.hex_a7.Thm_GlobalTheory_KZ_HeckeComm_det1
import Theorems.hex_a3.hex_e3.Thm_GlobalTheory_KZ_HeckeComm_pos_repU
import Theorems.hex_22.hex_be.Thm_GlobalTheory_KZ_Betti_isDiam_sgD
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
import Theorems.hex_9c.hex_f6.Thm_GlobalTheory_KZ_StabHecke_PP_A
import Theorems.hex_59.hex_b3.Thm_GlobalTheory_KZ_StabHecke_act_act
import Theorems.hex_47.hex_41.Thm_GlobalTheory_KZ_StabHecke_dis_A
import Theorems.hex_f0.hex_61.Thm_GlobalTheory_KZ_StabHecke_heckeU_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.HeckeComm
open StabHecke
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℤ
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.KZ.HeckeComm
theorem _root_.solution (X : Tower Ω ε) (N l : ℕ) [Fact l.Prime] (hN : N ≠ 0) (d : ℕ)
    (hD : admitted N l (Letter.D d)) (b : X.Fn l) (hb : ∀ g ∈ Gam N l, X.act l (g : M₂) b = b) :
    X.op N l Letter.U (X.op N l (Letter.D d) b) = X.op N l (Letter.D d) (X.op N l Letter.U b) := by
  have hl : l.Prime := Fact.out
  have hσd : IsDiam N l d (sgD N l d) := Betti.isDiam_sgD hN hl.ne_zero hD
  show X.heckeU l (X.act l (sgD N l d : M₂) b) = X.act l (sgD N l d : M₂) (X.heckeU l b)
  simp only [heckeU_eq]
  rw [map_sum]
  have e1 : ∀ j, X.act l (repU l j) (X.act l (sgD N l d : M₂) b) =
      X.act l ((sgD N l d : M₂) * repU l j) b := fun j => act_act X l _ _ (pos_repU hl j) (det1 _) b
  have e2 : ∀ j, X.act l (sgD N l d : M₂) (X.act l (repU l j) b) =
      X.act l (repU l j * (sgD N l d : M₂)) b := fun j => act_act X l _ _ (det1 _) (pos_repU hl j) b
  simp only [e1, e2]
  exact sum_diam X N l l hl.pos _ (det_repU l) (fun j => PP_A N l l j)
    (fun j j' h H => Fin.ext (dis_A j j' j.2 j'.2 _ H)) (classU hl) d _ hσd b hb
end GlobalTheory.KZ.HeckeComm
