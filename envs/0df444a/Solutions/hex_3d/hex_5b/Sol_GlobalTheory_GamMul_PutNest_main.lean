-- Prove2me | solution 1 for GlobalTheory.GamMul.PutNest.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:41:11.115198+00:00
-- url     : https://prove2.me/submissions/a9a7b7b0-1c85-4d31-a1a9-469090ce03c8

import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_7a.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StdSumSymmLt
import Theorems.hex_ea.hex_f1.Thm_GlobalTheory_GamMul_PutNest_part1
import Theorems.hex_df.hex_0b.Thm_GlobalTheory_GamMul_PutNest_part2
import Theorems.hex_07.hex_0e.Thm_GlobalTheory_GamMul_PutNest_part3
import Theorems.hex_31.hex_eb.Thm_Formalism_Q3_CMConjugation_part1
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_4e.hex_a4.Thm_PI_UnitaryGroupMassFormula_UnipVal_Main_part1
import Theorems.hex_6e.hex_fc.Thm_PI_UnitaryGroupMassFormula_UnipVal_Main_part2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix MeasureTheory
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.LocLanglands GlobalTheory.GamMul DiscreteGroups.sglob.LConv
open GlobalTheory GlobalTheory.GamMul GlobalTheory.GamMul.PutNest
namespace GlobalTheory.GamMul.PutNest
theorem _root_.solution : ∀ (R : Type) [CommRing R] (n m o o' o₁ o₂ p q p₁ p₂ : ℕ), (∀ X : Matrix (Fin p) (Fin q) R, o₁ + p ≤ m → o₂ + q ≤ m → put n o o' (put m o₁ o₂ X) = put n (o + o₁) (o' + o₂) X) ∧ (∀ (h : p₁ + p₂ = p) (X : Matrix (Fin p₁) (Fin q) R) (Y : Matrix (Fin p₂) (Fin q) R), put n o₁ o₂ ((fromRows X Y).submatrix (stdSum h).symm id) = put n o₁ o₂ X + put n (o₁ + p₁) o₂ Y) ∧ (∀ (h : p₁ + p₂ = p) (X : Matrix (Fin q) (Fin p₁) R) (Y : Matrix (Fin q) (Fin p₂) R), put n o₁ o₂ ((fromCols X Y).submatrix id (stdSum h).symm) = put n o₁ o₂ X + put n o₁ (o₂ + p₁) Y) :=
  fun R _ n m o o' o₁ o₂ p q p₁ p₂ =>
    ⟨fun X h1 h2 => part1 n m o o' o₁ o₂ p q X h1 h2, fun h X Y => part2 n o₁ o₂ p q p₁ p₂ h X Y,
      fun h X Y => part3 n o₁ o₂ p q p₁ p₂ h X Y⟩
end GlobalTheory.GamMul.PutNest
