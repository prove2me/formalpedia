-- Prove2me | Definitions.hex_c0.hex_ec.Def_Development_EtaleCohomology_EtaleSheaves_UnitExistence_CocycleOfSec
-- name    : Development_EtaleCohomology_EtaleSheaves_UnitExistence_CocycleOfSec
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T20:46:48.643618+00:00
-- url     : https://prove2.me/theorems/c0ec632a-b218-59a1-9688-d0fb5b924cb3
-- title:
--   Cocycle Of Sec
-- statement:
--   Definitions and structural lemmas for Cocycle Of Sec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnitExistence/CocycleOfSec.lean

import Definitions.hex_6f.hex_fa.Def_Development_EtaleCohomology_EtaleSheaves_UnitExistence
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_e8.hex_a7.Thm_LateralTheory_E_LeafOneSpecPf_free_hom_ext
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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace LateralTheory.E.LeafOneExistsPf.CocycleOfSec
def eta (R : Type) [CommRing R] (F : Shv R) (E : Spc)
    (s : ∀ (U : Scheme.{0}), Nonempty (Sx E 0 U) → Sec F U)
    (hs : ∀ (V U : Scheme.{0}) (g : V ⟶ U) (hU : Nonempty (Sx E 0 U)) (hV : Nonempty (Sx E 0 V)), Sec.res g (s U hU) = s V hV) : (freeP R).obj (E.obj (op (SimplexCategory.mk 0))) ⟶ F.obj where
  app U := ModuleCat.freeDesc (TypeCat.ofHom (fun x => s U.unop ⟨ULift.down x⟩))
  naturality {U V} g := by
    apply ModuleCat.free_hom_ext
    intro x
    erw [ModuleCat.comp_apply, ModuleCat.comp_apply]
    erw [ModuleCat.free_map_apply, ModuleCat.freeDesc_apply, ModuleCat.freeDesc_apply]
    exact (hs V.unop U.unop g.unop _ _).symm
theorem eta_face (R : Type) [CommRing R] (F : Shv R) (E : Spc)
    (s : ∀ (U : Scheme.{0}), Nonempty (Sx E 0 U) → Sec F U)
    (hs : ∀ (V U : Scheme.{0}) (g : V ⟶ U) (hU : Nonempty (Sx E 0 U)) (hV : Nonempty (Sx E 0 V)), Sec.res g (s U hU) = s V hV) (i j : Fin 2) :
    (freeP R).map (E.δ i) ≫ eta R F E s hs = (freeP R).map (E.δ j) ≫ eta R F E s hs := by
  refine NatTrans.ext (funext fun U => ?_)
  apply ModuleCat.free_hom_ext
  intro x
  erw [ModuleCat.comp_apply, ModuleCat.comp_apply]
  erw [ModuleCat.free_map_apply, ModuleCat.free_map_apply, ModuleCat.freeDesc_apply, ModuleCat.freeDesc_apply]
  rfl
def phi (R : Type) [CommRing R] (F : Shv R) (E : Spc)
    (s : ∀ (U : Scheme.{0}), Nonempty (Sx E 0 U) → Sec F U)
    (hs : ∀ (V U : Scheme.{0}) (g : V ⟶ U) (hU : Nonempty (Sx E 0 U)) (hV : Nonempty (Sx E 0 V)), Sec.res g (s U hU) = s V hV) : (free R).obj (E.obj (op (SimplexCategory.mk 0))) ⟶ F :=
  ⟨sheafifyLift Scheme.etaleTopology (eta R F E s hs) F.property⟩
theorem phi_face (R : Type) [CommRing R] (F : Shv R) (E : Spc)
    (s : ∀ (U : Scheme.{0}), Nonempty (Sx E 0 U) → Sec F U)
    (hs : ∀ (V U : Scheme.{0}) (g : V ⟶ U) (hU : Nonempty (Sx E 0 U)) (hV : Nonempty (Sx E 0 V)), Sec.res g (s U hU) = s V hV) (i j : Fin 2) :
    (free R).map (E.δ i) ≫ phi R F E s hs = (free R).map (E.δ j) ≫ phi R F E s hs := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext _ _ _ F.property
  change toSheafify _ _ ≫ sheafifyMap _ ((freeP R).map (E.δ i)) ≫ sheafifyLift _ (eta R F E s hs) F.property =
    toSheafify _ _ ≫ sheafifyMap _ ((freeP R).map (E.δ j)) ≫ sheafifyLift _ (eta R F E s hs) F.property
  rw [← Category.assoc, ← toSheafify_naturality, Category.assoc, toSheafify_sheafifyLift,
    ← Category.assoc, ← toSheafify_naturality, Category.assoc, toSheafify_sheafifyLift, eta_face R F E s hs i j]
theorem resι_d (R : Type) [CommRing R] (F : Shv R) : resι R F ≫ (res R F).d 0 1 = 0 := by
  unfold resι
  erw [Category.assoc, HomologicalComplex.Hom.comm]
  erw [show ((singleFunctor (Shv R) 0).obj F).d 0 1 = 0 from
    (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 F 1 (by norm_num)).eq_of_tgt _ _, zero_comp]
  exact Limits.comp_zero
def gmap (R : Type) [CommRing R] (F : Shv R) (E : Spc)
    (s : ∀ (U : Scheme.{0}), Nonempty (Sx E 0 U) → Sec F U)
    (hs : ∀ (V U : Scheme.{0}) (g : V ⟶ U) (hU : Nonempty (Sx E 0 U)) (hV : Nonempty (Sx E 0 V)), Sec.res g (s U hU) = s V hV) : ((chains R).obj E).X 0 ⟶ (res R F).X 0 :=
  (chainsXIso R E 0).hom ≫ phi R F E s hs ≫ resι R F
theorem key (R : Type) [CommRing R] (F : Shv R) (E : Spc)
    (s : ∀ (U : Scheme.{0}), Nonempty (Sx E 0 U) → Sec F U)
    (hs : ∀ (V U : Scheme.{0}) (g : V ⟶ U) (hU : Nonempty (Sx E 0 U)) (hV : Nonempty (Sx E 0 V)), Sec.res g (s U hU) = s V hV) : ((chainsN R).obj E).d 1 0 ≫ phi R F E s hs = 0 := by
  erw [AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq]
  rw [Fin.sum_univ_two]
  erw [Preadditive.add_comp]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, Preadditive.neg_comp]
  erw [phi_face R F E s hs 0 1]
  erw [Preadditive.neg_comp]
  exact add_neg_cancel _
theorem chains_d (R : Type) [CommRing R] (F : Shv R) (E : Spc)
    (s : ∀ (U : Scheme.{0}), Nonempty (Sx E 0 U) → Sec F U)
    (hs : ∀ (V U : Scheme.{0}) (g : V ⟶ U) (hU : Nonempty (Sx E 0 U)) (hV : Nonempty (Sx E 0 V)), Sec.res g (s U hU) = s V hV) : ((chains R).obj E).d (-1) 0 ≫ gmap R F E s hs = 0 := by
  rw [show ((chains R).obj E).d (-1) 0 = (chainsXIso R E 1).hom ≫ ((chainsN R).obj E).d 1 0 ≫ (chainsXIso R E 0).inv from
    HomologicalComplex.extend_d_eq ((chainsN R).obj E) ComplexShape.embeddingDownNat (i := 1) (j := 0) rfl rfl]
  have k := key R F E s hs
  unfold gmap
  erw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
  have k2 : ((chainsN R).obj E).d 1 0 ≫ phi R F E s hs ≫ resι R F = 0 :=
    (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ resι R F) k).trans zero_comp)
  exact (congrArg (fun t => (chainsXIso R E 1).hom ≫ t) k2).trans Limits.comp_zero
def alpha (R : Type) [CommRing R] (F : Shv R) (E : Spc)
    (s : ∀ (U : Scheme.{0}), Nonempty (Sx E 0 U) → Sec F U)
    (hs : ∀ (V U : Scheme.{0}) (g : V ⟶ U) (hU : Nonempty (Sx E 0 U)) (hV : Nonempty (Sx E 0 V)), Sec.res g (s U hU) = s V hV) : Cocycle ((chains R).obj E) (res R F) 0 :=
  Cocycle.mk (Cochain.single (gmap R F E s hs) 0) 1 (by norm_num) (by
    rw [Cochain.δ_single (gmap R F E s hs) 0 1 (by norm_num) (-1) 1 (by norm_num) (by norm_num)]
    have h1 : gmap R F E s hs ≫ (res R F).d 0 1 = 0 := by simp only [gmap, Category.assoc, resι_d R F, comp_zero]
    rw [h1, chains_d R F E s hs, Cochain.single_zero, Cochain.single_zero, smul_zero, add_zero])
end LateralTheory.E.LeafOneExistsPf.CocycleOfSec


