-- Prove2me | solution 1 for GlobalTheory.GamMul.uni_dg_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:15:29.107424+00:00
-- url     : https://prove2.me/submissions/f04b0a60-9618-4b0a-9f64-2b54ec8ad340

import Mathlib
import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_a6.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PutLinPack
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PutMulPut
import Definitions.hex_11.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUnipotentDetOneAndTrivial
import Theorems.hex_e6.hex_db.Thm_GlobalTheory_GamMul_Hom_toGL_coe
import Theorems.hex_f1.hex_2c.Thm_GlobalTheory_GamMul_Hom_det_one_add_put
import Theorems.hex_ed.hex_30.Thm_GlobalTheory_GamMul_Hom_uni_coe
import Theorems.hex_39.hex_d9.Thm_P2M_GlobalTheory_GamMul_Hom_dg_one__076254377523
import Theorems.hex_4e.hex_9e.Thm_P2M_GlobalTheory_GamMul_Hom_dg_mul__531f04621465
import Theorems.hex_c5.hex_83.Thm_P2M_GlobalTheory_GamMul_Hom_det_dg__fef5dba9ddf3
import Theorems.hex_5d.hex_f5.Thm_P2M_GlobalTheory_GamMul_Hom_dg_mul_dg_eq_emb__12ff9276affe
import Theorems.hex_29.hex_14.Thm_P2M_GlobalTheory_GamMul_Hom_shuf_zero__176b87467e03
import Theorems.hex_5e.hex_ce.Thm_GlobalTheory_GamMul_Hom_dg_zero_self
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_0a.hex_83.Thm_GlobalTheory_GamMul_put_lin_pack
import Theorems.hex_82.hex_2e.Thm_GlobalTheory_GamMul_put_mul_put
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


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
open GlobalTheory GlobalTheory.GamMul
namespace GlobalTheory.GamMul
theorem _root_.solution : ∀ (R : Type) [CommRing R] (n o₁ o₂ p q : ℕ), ((o₁ + p ≤ o₂ ∨ o₂ + q ≤ o₁) → (∀ X Y : Matrix (Fin p) (Fin q) R, uni n o₁ o₂ (X + Y) = uni n o₁ o₂ X * uni n o₁ o₂ Y) ∧ (∀ X : Matrix (Fin p) (Fin q) R, GeneralLinearGroup.det (uni n o₁ o₂ X) = 1)) ∧ uni n o₁ o₂ (0 : Matrix (Fin p) (Fin q) R) = 1 ∧ (∀ X : Matrix (Fin p) (Fin q) R, (p = 0 ∨ q = 0) → uni n o₁ o₂ X = 1) ∧ dg n o₁ (1 : GL (Fin p) R) = 1 ∧ (o₁ + p ≤ n → (∀ g g' : GL (Fin p) R, dg n o₁ (g * g') = dg n o₁ g * dg n o₁ g') ∧ ∀ g : GL (Fin p) R, GeneralLinearGroup.det (dg n o₁ g) = GeneralLinearGroup.det g) ∧ (∀ (h : p + q = n) (a : GL (Fin p) R) (b : GL (Fin q) R), dg n 0 a * dg n p b = emb₂ R (stdSum h) (a, b)) ∧ shuf R n 0 = 1 ∧ (∀ g : GL (Fin n) R, dg n 0 g = g) := by
  intro R _ n o₁ o₂ p q
  have hone : ∀ M : Matrix (Fin n) (Fin n) R, M = 0 → toGL (1 + M) = 1 := by
    intro M hM
    rw [hM, add_zero]
    exact Units.ext (Hom.toGL_coe isUnit_one)
  refine ⟨fun hd => ⟨fun X Y => ?_, fun X => ?_⟩, ?_, fun X hX => ?_, Hom.dg_one' n o₁ p,
    fun hp => ⟨fun g g' => Hom.dg_mul' n o₁ hp g g', fun g => Hom.det_dg' n o₁ hp g⟩,
    fun h a b => Hom.dg_mul_dg_eq_emb₂ n p q h a b, Hom.shuf_zero' n, Hom.dg_zero_self n⟩
  · apply Units.ext
    rw [Units.val_mul, Hom.uni_coe n o₁ o₂ _ hd, Hom.uni_coe n o₁ o₂ _ hd, Hom.uni_coe n o₁ o₂ _ hd,
      (put_lin_pack R n o₁ o₂ p q).1, add_mul, mul_add, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      (put_mul_put R n o₁ o₂ o₁ o₂ p q q p X 0 Y).2 (hd.symm.imp id id)]
    abel
  · apply Units.ext
    rw [GeneralLinearGroup.val_det_apply, Hom.uni_coe n o₁ o₂ _ hd, Hom.det_one_add_put n o₁ o₂ X hd, Units.val_one]
  · exact hone _ (put_lin_pack R n o₁ o₂ p q).2.2.1
  · exact hone _ ((put_lin_pack R n o₁ o₂ p q).2.2.2.2.2.2.1 X hX)
end GlobalTheory.GamMul
