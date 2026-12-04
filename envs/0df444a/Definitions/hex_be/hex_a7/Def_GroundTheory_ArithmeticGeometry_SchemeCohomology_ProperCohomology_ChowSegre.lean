-- Prove2me | Definitions.hex_be.hex_a7.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ChowSegre
-- name    : GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ChowSegre
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T14:48:18.141878+00:00
-- url     : https://prove2.me/theorems/bea78525-60bd-572a-827f-711ca8b46977
-- title:
--   Chow Segre
-- statement:
--   Definitions and structural lemmas for Chow Segre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ChowSegre.lean

import Mathlib
import Definitions.hex_a2.hex_76.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ChowProduct
import Definitions.hex_43.hex_f4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_AppLEFromOfGlobalSectionsChartHom
import Theorems.hex_73.hex_bf.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_awayDegEquiv_apply
import Theorems.hex_d1.hex_db.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_add
import Theorems.hex_20.hex_73.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_ofL
import Theorems.hex_9a.hex_8c.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_sub
import Theorems.hex_a7.hex_26.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_zero
import Theorems.hex_dc.hex_7a.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_pr_succ_succ
import Theorems.hex_af.hex_34.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_pr_succ_zero
import Theorems.hex_e3.hex_67.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_pr_zero_zero
import Theorems.hex_ac.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_segre_toSpecBase
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.awayDegEquiv_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_ofL
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.pr_succ_succ
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.pr_succ_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.pr_zero_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Limits
universe u
noncomputable section
namespace ProjSpace
variable (A : Type u) [CommRing A]
def multiProjDim : (k : ℕ) → (Fin (k + 1) → ℕ) → ℕ
  | 0, n => n 0
  | k + 1, n => n 0 * multiProjDim k (Fin.tail n) + n 0 + multiProjDim k (Fin.tail n)
def multiProjEmbOverBase : (k : ℕ) → (n : Fin (k + 1) → ℕ) →
    {e : MP A k n ⟶ projectiveSpace A (multiProjDim k n) //
      e ≫ toSpecBase A (multiProjDim k n) = mpStr A k n}
  | 0, _ => ⟨𝟙 _, Category.id_comp _⟩
  | k + 1, n =>
    let e' := multiProjEmbOverBase k (Fin.tail n)
    ⟨pullback.map (toSpecBase A (n 0)) (mpStr A k (Fin.tail n)) (toSpecBase A (n 0))
        (toSpecBase A (multiProjDim k (Fin.tail n))) (𝟙 _) e'.1 (𝟙 _) (by simp) (by simp [e'.2]) ≫
      segre A (n 0) (multiProjDim k (Fin.tail n)), by
      change (_ ≫ segre A (n 0) (multiProjDim k (Fin.tail n))) ≫ toSpecBase A
          (n 0 * multiProjDim k (Fin.tail n) + n 0 + multiProjDim k (Fin.tail n)) =
        pullback.fst (toSpecBase A (n 0)) (mpStr A k (Fin.tail n)) ≫ toSpecBase A (n 0)
      rw [Category.assoc, segre_toSpecBase, pullback.lift_fst_assoc, Category.comp_id]⟩
def multiProjEmb (k : ℕ) (n : Fin (k + 1) → ℕ) :
    MP A k n ⟶ projectiveSpace A (multiProjDim k n) :=
  (multiProjEmbOverBase A k n).1
@[reassoc (attr := simp)]
lemma multiProjEmb_toSpecBase (k : ℕ) (n : Fin (k + 1) → ℕ) :
    multiProjEmb A k n ≫ toSpecBase A (multiProjDim k n) = mpStr A k n :=
  (multiProjEmbOverBase A k n).2
instance isClosedImmersion_multiProjEmb :
    (k : ℕ) → (n : Fin (k + 1) → ℕ) → IsClosedImmersion (multiProjEmb A k n)
  | 0, _ => by
    change IsClosedImmersion (𝟙 _)
    infer_instance
  | k + 1, n => by
    have ih := isClosedImmersion_multiProjEmb k (Fin.tail n)
    have hpb : IsPullback
        (pullback.map (toSpecBase A (n 0)) (mpStr A k (Fin.tail n)) (toSpecBase A (n 0))
          (toSpecBase A (multiProjDim k (Fin.tail n))) (𝟙 _) (multiProjEmb A k (Fin.tail n)) (𝟙 _)
          (by simp) (by rw [Category.comp_id, multiProjEmb_toSpecBase]))
        (pullback.snd _ _) (pullback.snd _ _) (multiProjEmb A k (Fin.tail n)) := by
      refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
      have h1 : pullback.map (toSpecBase A (n 0)) (mpStr A k (Fin.tail n)) (toSpecBase A (n 0))
          (toSpecBase A (multiProjDim k (Fin.tail n))) (𝟙 _) (multiProjEmb A k (Fin.tail n))
          (𝟙 _) (by simp) (by rw [Category.comp_id, multiProjEmb_toSpecBase]) ≫ pullback.fst _ _ =
          pullback.fst _ _ := (pullback.lift_fst _ _ _).trans (Category.comp_id _)
      rw [h1, multiProjEmb_toSpecBase]
      exact IsPullback.of_hasPullback _ _
    have : IsClosedImmersion (pullback.map (toSpecBase A (n 0)) (mpStr A k (Fin.tail n))
        (toSpecBase A (n 0)) (toSpecBase A (multiProjDim k (Fin.tail n))) (𝟙 _)
        (multiProjEmb A k (Fin.tail n)) (𝟙 _) (by simp)
        (by rw [Category.comp_id, multiProjEmb_toSpecBase])) :=
      MorphismProperty.of_isPullback hpb.flip ih
    exact @IsClosedImmersion.comp _ _ _ _ (segre A (n 0) (multiProjDim k (Fin.tail n))) this
      inferInstance
end ProjSpace
end
end GroundTheory.Arith.SchemeCoh


