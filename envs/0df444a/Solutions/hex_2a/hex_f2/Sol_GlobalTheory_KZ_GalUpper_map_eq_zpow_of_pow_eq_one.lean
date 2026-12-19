-- Prove2me | solution 1 for GlobalTheory.KZ.GalUpper.map_eq_zpow_of_pow_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T14:06:05.026524+00:00
-- url     : https://prove2.me/submissions/241ce506-d323-4e4e-8dd0-43063d6138f0

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_68.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlMulToRingEquiv
import Definitions.hex_ec.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalBMemKummerInvariantSetStatement
import Definitions.hex_2e.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HahnSeriesCoeffRingHomMapCoeff
import Definitions.hex_e2.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEqExpOfRat
import Definitions.hex_98.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExpUpperInt
import Definitions.hex_25.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerPadicCompletionMapEvalDependsOnLevelStatement
import Definitions.hex_8d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BettiFunctionSubMemOfColumnsCongrStatement
import Definitions.hex_6f.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntExponentCongrCyclotomicCharacterStatement
import Definitions.hex_c7.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisActionUpperTriangularHeckeReindexOnB
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_0f.hex_f1.Thm_Formalism_MainNotions_flipOneThree_Pf_RS_charZero
import Theorems.hex_b7.hex_10.Thm_GlobalTheory_Ex_ArcF_charZero
import Theorems.hex_6e.hex_e3.Thm_GlobalTheory_Ex_Full_charZero
import Theorems.hex_3a.hex_5e.Thm_GlobalTheory_ZH_TestVal_charZero
import Theorems.hex_a8.hex_d2.Thm_GlobalTheory_ZH_WeightZeroUnit_charZero
import Theorems.hex_59.hex_4c.Thm_GlobalTheory_ZJ_Core_Test_charZero
import Theorems.hex_14.hex_02.Thm_ReciprocityTheory_PGsh_exists_primitiveRoot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.GalUpper
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]
namespace GlobalTheory.KZ.GalUpper
theorem _root_.solution (s : Ω ≃ₐ[ℚ] Ω) {L : ℕ} (hL : 0 < L) {e : ℤ}
    (he : ∀ ζ : Ω, IsPrimitiveRoot ζ L → s ζ = ζ ^ e) {ω : Ω} (hω : ω ^ L = 1) : s ω = ω ^ e := by
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  haveI : CharZero Ω := algebraRat.charZero Ω
  haveI : NeZero L := ⟨hL.ne'⟩
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω L
  obtain ⟨i, -, rfl⟩ := hξ.eq_pow_of_pow_eq_one hω
  rw [map_pow, he ξ hξ, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_comm]
end GlobalTheory.KZ.GalUpper
