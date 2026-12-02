-- Prove2me | Definitions.hex_c6.hex_15.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LeafLocalizationOfInjectiveSliceOfRestrictionInj
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_LeafLocalizationOfInjectiveSliceOfRestrictionInj
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T10:40:48.393951+00:00
-- url     : https://prove2.me/theorems/c6152bb4-561d-53cc-b8ae-968858a126f9
-- title:
--   Leaf Localization Of Injective Slice Of Restriction Inj
-- statement:
--   Definitions and structural lemmas for Leaf Localization Of Injective Slice Of Restriction Inj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/LeafLocalizationOfInjectiveSliceOfRestrictionInj.lean

import Mathlib
import Definitions.hex_b2.hex_f8.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_CompLeft
import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_73.hex_7b.Def_Development_EtaleCohomology_WeilConjectures_AcycPf
import Definitions.hex_25.hex_f7.Def_Development_EtaleCohomology_EtaleSheaves_LeafConsPf
import Definitions.hex_7c.hex_6b.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_HomAcyclicFreePullbackYonedaOfInjectiveRestricti
import Definitions.hex_ac.hex_45.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_NonemptyIsoRelativeEtaleFamilyBaseChange
import Definitions.hex_6e.hex_94.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_HomAcyclicOfIsoOfIsZeroOfBiproduct
import Definitions.hex_3e.hex_f8.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_HomAcyclicMappingConeChainsOfHomAcyclicFree
import Definitions.hex_9e.hex_23.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_TotalHomPresheafIsSheafInjectiveOfHomAcyclic
import Definitions.hex_9b.hex_de.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_TotalHomComplexIsKInjectiveOfBoundedInjective
import Definitions.hex_e8.hex_95.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsCohomologyClassToDerivedHomBijectiveOfKInj
import Definitions.hex_66.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafPropertiesStatement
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafGhostCut UpperTheory.Et.Loc
noncomputable section
theorem rmap_comp' (R : Type) [CommRing R] {U E U' E' U'' E'' : Spc} (f : U ⟶ E) (f' : U' ⟶ E') (f'' : U'' ⟶ E'')
    (u : U' ⟶ U) (e : E' ⟶ E) (u' : U'' ⟶ U') (e' : E'' ⟶ E') (c : f' ≫ e = u ≫ f) (c' : f'' ≫ e' = u' ≫ f') :
    rmap R f' f'' u' e' c' ≫ rmap R f f' u e c =
      rmap R f f'' (u' ≫ u) (e' ≫ e) (by rw [← Category.assoc, c', Category.assoc, c, Category.assoc]) := by
  simp only [rmap, Functor.map_comp]
  exact (mappingCone.map_comp _ _ _ _ _ _ _ _ _).symm
theorem rmap_congr' (R : Type) [CommRing R] {U E U' E' : Spc} (f : U ⟶ E) (f' : U' ⟶ E')
    {u u₂ : U' ⟶ U} {e e₂ : E' ⟶ E} (c : f' ≫ e = u ≫ f) (c₂ : f' ≫ e₂ = u₂ ≫ f) (hu : u = u₂) (he : e = e₂) :
    rmap R f f' u e c = rmap R f f' u₂ e₂ c₂ := by
  subst hu he
  rfl
def coneM {B : Scheme.{0}} {G₁ G₂ G₁' G₂' : B.Etale ⥤ Scheme.{0}} {F : G₁ ⟶ G₂} {F' : G₁' ⟶ G₂'}
    (u : G₁' ⟶ G₁) (e : G₂' ⟶ G₂) (w : F' ≫ e = u ≫ F) (q : ℕ) : coneF F' q ⟶ coneF F q where
  app U := rmap (ZMod q) (sch.map (F.app U)) (sch.map (F'.app U)) (sch.map (u.app U)) (sch.map (e.app U))
    (by rw [← Functor.map_comp, ← Functor.map_comp]; exact congrArg sch.map (NatTrans.congr_app w U))
  naturality U V a := by
    have cc : ∀ U, sch.map (F'.app U) ≫ sch.map (e.app U) = sch.map (u.app U) ≫ sch.map (F.app U) := fun U => by
      rw [← Functor.map_comp, ← Functor.map_comp]; exact congrArg sch.map (NatTrans.congr_app w U)
    have c1 : sch.map (F'.app U) ≫ sch.map (G₂'.map a) = sch.map (G₁'.map a) ≫ sch.map (F'.app V) := by
      rw [← Functor.map_comp, ← Functor.map_comp, F'.naturality]
    have c2 : sch.map (F.app U) ≫ sch.map (G₂.map a) = sch.map (G₁.map a) ≫ sch.map (F.app V) := by
      rw [← Functor.map_comp, ← Functor.map_comp, F.naturality]
    exact (rmap_comp' _ _ _ _ _ _ _ _ (cc V) c1).trans ((rmap_congr' _ _ _ _ _
      (by rw [← Functor.map_comp, ← Functor.map_comp, u.naturality])
      (by rw [← Functor.map_comp, ← Functor.map_comp, e.naturality])).trans
      (rmap_comp' _ _ _ _ _ _ _ _ c2 (cc U)).symm)
theorem pm_y {B Y Y' U V : Scheme.{0}} (p : Y ⟶ B) (g : Y' ⟶ Y) (x : U ⟶ B) (y : V ⟶ B) (a : U ⟶ V)
    (h : x = a ≫ y) (c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈) :
    pullback.map (g ≫ p) x (g ≫ p) y (𝟙 Y') a (𝟙 B) c₁ c₂ ≫ pullback.map (g ≫ p) y p y g (𝟙 V) (𝟙 B) c₃ c₄ =
      pullback.map (g ≫ p) x p x g (𝟙 U) (𝟙 B) c₅ c₆ ≫ pullback.map p x p y (𝟙 Y) a (𝟙 B) c₇ c₈ := by
  apply pullback.hom_ext <;> simp [pullback.map, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc, h]
theorem pm_w {A₁ A₂ A₃ A₄ W B : Scheme.{0}} (s₁ : A₁ ⟶ B) (s₂ : A₂ ⟶ B) (s₃ : A₃ ⟶ B) (s₄ : A₄ ⟶ B) (ι : W ⟶ B)
    (r : A₁ ⟶ A₂) (m₂ : A₂ ⟶ A₄) (m₁ : A₁ ⟶ A₃) (r' : A₃ ⟶ A₄) (h : r ≫ m₂ = m₁ ≫ r') (c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈) :
    pullback.map s₁ ι s₂ ι r (𝟙 W) (𝟙 B) c₁ c₂ ≫ pullback.map s₂ ι s₄ ι m₂ (𝟙 W) (𝟙 B) c₃ c₄ =
      pullback.map s₁ ι s₃ ι m₁ (𝟙 W) (𝟙 B) c₅ c₆ ≫ pullback.map s₃ ι s₄ ι r' (𝟙 W) (𝟙 B) c₇ c₈ := by
  apply pullback.hom_ext
  · simp [pullback.map, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc, h]
  · simp [pullback.map, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
theorem mY_nat {B Y Y' : Scheme.{0}} (p : Y ⟶ B) (g : Y' ⟶ Y) {U V : B.Etale} (a : U ⟶ V) :
    resY (g ≫ p) a ≫ mY p g V = mY p g U ≫ resY p a :=
  pm_y p g U.hom V.hom a.left (by simpa using a.w.symm) _ _ _ _ _ _ _ _
theorem bY_nat {B Y : Scheme.{0}} (p : Y ⟶ B) {U V : B.Etale} (a : U ⟶ V) :
    resY p a ≫ toBY p V = toBY p U ≫ a.left :=
  pullback.lift_snd _ _ _
theorem mW_nat {B Y Y' W : Scheme.{0}} (p : Y ⟶ B) (g : Y' ⟶ Y) (ι : W ⟶ B) {U V : B.Etale} (a : U ⟶ V) :
    resYW (g ≫ p) ι a ≫ mW p g ι V = mW p g ι U ≫ resYW p ι a :=
  pm_w _ _ _ _ ι _ _ _ _ (mY_nat p g a) _ _ _ _ _ _ _ _
theorem bW_nat {B Y W : Scheme.{0}} (p : Y ⟶ B) (ι : W ⟶ B) {U V : B.Etale} (a : U ⟶ V) :
    resYW p ι a ≫ toBW p ι V = toBW p ι U ≫ resBW ι a :=
  pm_w _ _ _ _ ι _ _ _ _ (bY_nat p a) _ _ _ _ _ _ _ _
def mYn {B Y Y' : Scheme.{0}} (p : Y ⟶ B) (g : Y' ⟶ Y) : gY (g ≫ p) ⟶ gY p where
  app U := mY p g U
  naturality _ _ a := mY_nat p g a
def bY {B Y : Scheme.{0}} (p : Y ⟶ B) : gY p ⟶ gB B where
  app U := toBY p U
  naturality _ _ a := bY_nat p a
def mWn {B Y Y' W : Scheme.{0}} (p : Y ⟶ B) (g : Y' ⟶ Y) (ι : W ⟶ B) : gYW (g ≫ p) ι ⟶ gYW p ι where
  app U := mW p g ι U
  naturality _ _ a := mW_nat p g ι a
def bW {B Y W : Scheme.{0}} (p : Y ⟶ B) (ι : W ⟶ B) : gYW p ι ⟶ gBW ι where
  app U := toBW p ι U
  naturality _ _ a := bW_nat p ι a
end


