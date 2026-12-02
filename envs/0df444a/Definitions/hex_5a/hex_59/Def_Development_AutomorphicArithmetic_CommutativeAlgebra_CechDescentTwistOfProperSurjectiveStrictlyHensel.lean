-- Prove2me | Definitions.hex_5a.hex_59.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_CechDescentTwistOfProperSurjectiveStrictlyHensel
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_CechDescentTwistOfProperSurjectiveStrictlyHensel
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T10:38:26.536212+00:00
-- url     : https://prove2.me/theorems/5a594b82-c448-5942-9c0b-f77c04ac6cd8
-- title:
--   Cech Descent Twist Of Proper Surjective Strictly Hensel
-- statement:
--   Definitions and structural lemmas for Cech Descent Twist Of Proper Surjective Strictly Hensel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/CechDescentTwistOfProperSurjectiveStrictlyHensel.lean

import Mathlib
import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_93.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainsCechNerveQuasiIsoOfSurjectiveStatement
import Definitions.hex_db.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyEquivalenceBasicPropertiesStatement
import Definitions.hex_e7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechLevelRepresentableStatement
import Definitions.hex_cb.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCechNerveBaseChangeIsPullbackStatement
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
noncomputable abbrev prj {Y X : Scheme.{0}} (f : Y ⟶ X) (k : SimplexCategoryᵒᵖ) (j : Fin (k.unop.len + 1)) :
    (cech f).obj k ⟶ yoneda.obj Y :=
  WidePullback.π (fun _ : Fin (k.unop.len + 1) => (Arrow.mk (yoneda.map f)).hom) j
noncomputable abbrev augk {Y X : Scheme.{0}} (f : Y ⟶ X) (k : SimplexCategoryᵒᵖ) : (cech f).obj k ⟶ yoneda.obj X :=
  WidePullback.base (fun _ : Fin (k.unop.len + 1) => (Arrow.mk (yoneda.map f)).hom)
noncomputable def dgk {Y X : Scheme.{0}} (f : Y ⟶ X) (k : SimplexCategoryᵒᵖ) : yoneda.obj Y ⟶ (cech f).obj k :=
  WidePullback.lift (yoneda.map f) (fun _ => 𝟙 (yoneda.obj Y)) (by simp)
theorem dgk_prj {Y X : Scheme.{0}} (f : Y ⟶ X) (k : SimplexCategoryᵒᵖ) (j : Fin (k.unop.len + 1)) :
    dgk f k ≫ prj f k j = 𝟙 (yoneda.obj Y) :=
  WidePullback.lift_π _ _ _ _ j
theorem dgk_aug {Y X : Scheme.{0}} (f : Y ⟶ X) (k : SimplexCategoryᵒᵖ) : dgk f k ≫ augk f k = yoneda.map f :=
  WidePullback.lift_base _ _ _ _
theorem map_prj {Y X : Scheme.{0}} (f : Y ⟶ X) {k l : SimplexCategoryᵒᵖ} (g : k ⟶ l) (j : Fin (l.unop.len + 1)) :
    (cech f).map g ≫ prj f l j = prj f k (g.unop.toOrderHom j) :=
  WidePullback.lift_π _ _ _ _ j
theorem map_aug {Y X : Scheme.{0}} (f : Y ⟶ X) {k l : SimplexCategoryᵒᵖ} (g : k ⟶ l) :
    (cech f).map g ≫ augk f l = augk f k :=
  WidePullback.lift_base _ _ _ _
noncomputable def dg {Y X : Scheme.{0}} (f : Y ⟶ X) : sch.obj Y ⟶ cech f where
  app k := dgk f k
  naturality k l g := by
    change 𝟙 _ ≫ dgk f l = dgk f k ≫ (cech f).map g
    rw [Category.id_comp]
    apply WidePullback.hom_ext
    · intro j
      change dgk f l ≫ prj f l j = (dgk f k ≫ (cech f).map g) ≫ prj f l j
      rw [Category.assoc, map_prj, dgk_prj, dgk_prj]
    · change dgk f l ≫ augk f l = (dgk f k ≫ (cech f).map g) ≫ augk f l
      rw [Category.assoc, map_aug, dgk_aug, dgk_aug]
noncomputable abbrev bpt (A : Type) [CommRing A] [IsLocalRing A] :
    Spec (CommRingCat.of (AlgebraicClosure (IsLocalRing.ResidueField A))) ⟶ Sp A :=
  Spec.map (CommRingCat.ofHom (algebraMap (IsLocalRing.ResidueField A) (AlgebraicClosure (IsLocalRing.ResidueField A)))) ≫
    Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))


