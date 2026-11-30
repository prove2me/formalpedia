-- Prove2me | Definitions.hex_26.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_UnimodularBlockEqToHomValEqOne
-- name    : Development_EtaleCohomology_EtaleSheaves_UnimodularBlockEqToHomValEqOne
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:51:51.703546+00:00
-- url     : https://prove2.me/theorems/26540d72-30a4-5d77-b684-1ee0ce22d4b8
-- title:
--   Unimodular Block Eq To Hom Val Eq One
-- statement:
--   Definitions and structural lemmas for Unimodular Block Eq To Hom Val Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnimodularBlockEqToHomValEqOne.lean

import Definitions.hex_3c.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeomPfLoc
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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.D2 LateralTheory.E.LeafGeomPf
namespace LateralTheory.E.LeafHalf1Pf
def bl (a b : ℕ) (A : Type) [CommRing A] : GL (Fin a) A × GL (Fin b) A →* GL (Fin (a + b)) A :=
  (Units.map (blockMat a b A)).comp (MulEquiv.prodUnits.symm : GL (Fin a) A × GL (Fin b) A ≃* _).toMonoidHom
theorem blockDiagonal_apply₂ (a b : ℕ) (A : Type) [CommRing A] (p : GL (Fin a) A × GL (Fin b) A) : bl a b A p = blockGL a b A p.1 p.2 := rfl
theorem blockDiagonal_mulVec_castAdd {a b : ℕ} {A : Type} [CommRing A] (p : GL (Fin a) A × GL (Fin b) A) (v : Fin (a + b) → A) (i : Fin a) :
    ((bl a b A p : GL (Fin (a + b)) A) : Matrix _ _ A).mulVec v (Fin.castAdd b i) =
      ((p.1 : Matrix _ _ A).mulVec (fun j => v (Fin.castAdd b j))) i := by
  rw [blockDiagonal_apply₂, blockGL_val]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Matrix.reindex_apply]
def U1 (a b : ℕ) (A : Type) [CommRing A] : Type :=
  {v : Um (a + b) A // Ideal.span (Set.range fun i : Fin a => v.1 (Fin.castAdd b i)) = ⊤}
instance (a b : ℕ) (A : Type) [CommRing A] : SmallCategory (U1 a b A) where
  Hom v w := {p : (GL (Fin a) A × GL (Fin b) A) × Aˣ //
    ((bl a b A p.1 : GL (Fin (a + b)) A) : Matrix _ _ A).mulVec v.1.1 = (p.2 : A) • w.1.1}
  id v := ⟨1, by simp⟩
  comp f g := ⟨g.1 * f.1, by
    rw [Prod.fst_mul, Prod.snd_mul, map_mul, Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, f.2, Matrix.mulVec_smul, g.2,
      smul_smul, mul_comm]⟩
  id_comp f := Subtype.ext (mul_one _)
  comp_id f := Subtype.ext (one_mul _)
  assoc f g h := Subtype.ext (mul_assoc _ _ _).symm
def unimodularBlockCategoryMapRingHom (a b : ℕ) {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) : U1 a b A ⥤ U1 a b B where
  obj v := ⟨(Um.map (a + b) f).obj v.1, by
    show Ideal.span (Set.range (f ∘ fun i : Fin a => v.1.1 (Fin.castAdd b i))) = ⊤
    rw [Set.range_comp, ← Ideal.map_span, v.2, Ideal.map_top]⟩
  map {v w} p := ⟨((Matrix.GeneralLinearGroup.map f p.1.1.1, Matrix.GeneralLinearGroup.map f p.1.1.2), Units.map (f : A →* B) p.1.2), by
    have e : bl a b B (Matrix.GeneralLinearGroup.map f p.1.1.1, Matrix.GeneralLinearGroup.map f p.1.1.2) =
        Matrix.GeneralLinearGroup.map f (bl a b A p.1.1) := blockGL_map a b f _ _
    rw [e]
    funext i
    have h := congrArg f (congrFun p.2 i)
    rw [RingHom.map_mulVec] at h
    simpa [Um.map] using h⟩
  map_id v := Subtype.ext (Prod.ext (Prod.ext (map_one _) (map_one _)) (map_one _))
  map_comp p q := Subtype.ext (Prod.ext (Prod.ext (map_mul _ _ _) (map_mul _ _ _)) (map_mul _ _ _))
def cat1 (a b : ℕ) : CommRingCat.{0} ⥤ Cat.{0,0} where
  obj A := Cat.of (U1 a b A)
  map f := (unimodularBlockCategoryMapRingHom a b f.hom).toCatHom
  map_id A := rfl
  map_comp f g := rfl
def toProd (a b : ℕ) (A : Type) [CommRing A] : U1 a b A ⥤ SingleObj (GL (Fin a) A) × SingleObj (GL (Fin b) A) where
  obj _ := (SingleObj.star _, SingleObj.star _)
  map p := (p.1.1.1, p.1.1.2)
  map_id _ := rfl
  map_comp _ _ := rfl
def toUm (a b : ℕ) (A : Type) [CommRing A] : U1 a b A ⥤ Um (a + b) A where
  obj v := v.1
  map p := ⟨(bl a b A p.1.1, p.1.2), p.2⟩
  map_id _ := Subtype.ext (Prod.ext (map_one _) rfl)
  map_comp _ _ := Subtype.ext (Prod.ext (map_mul _ _ _) rfl)
def toFirst (a b : ℕ) (A : Type) [CommRing A] : U1 a b A ⥤ Um a A where
  obj v := ⟨fun i => v.1.1 (Fin.castAdd b i), v.2⟩
  map {v w} p := ⟨(p.1.1.1, p.1.2), by
    funext i
    have h := congrFun p.2 (Fin.castAdd b i)
    rw [blockDiagonal_mulVec_castAdd] at h
    simpa using h⟩
  map_id _ := rfl
  map_comp _ _ := rfl
def pr1 (a b : ℕ) : cat1 a b ⟶ prodCat (glCat a) (glCat b) where
  app A := (toProd a b A).toCatHom
  naturality A B f := by
    apply Cat.Hom.ext
    exact CategoryTheory.Functor.hext (fun _ => rfl) (fun v w p => HEq.rfl)
def sig (a b : ℕ) : cat1 a b ⟶ pglCat (a + b) where
  app A := (toUm a b A).toCatHom
  naturality A B f := by
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.hext (fun _ => rfl) (fun v w p => heq_of_eq ?_)
    first
    | exact Subtype.ext (Prod.ext (blockGL_map a b f.hom p.1.1.1 p.1.1.2).symm rfl)
    | exact Subtype.ext (Prod.ext (blockGL_map a b f.hom p.1.1.1 p.1.1.2) rfl)
    | exact Prod.ext (blockGL_map a b f.hom p.1.1.1 p.1.1.2).symm rfl
    | exact Prod.ext (blockGL_map a b f.hom p.1.1.1 p.1.1.2) rfl
def rho (a b : ℕ) : cat1 a b ⟶ pglCat a where
  app A := (toFirst a b A).toCatHom
  naturality A B f := by
    apply Cat.Hom.ext
    exact CategoryTheory.Functor.hext (fun _ => rfl) (fun v w p => HEq.rfl)
def fstNat (C D : CommRingCat.{0} ⥤ Cat.{0,0}) : prodCat C D ⟶ C where
  app A := (CategoryTheory.Prod.fst (C.obj A) (D.obj A)).toCatHom
  naturality A B f := rfl
def glNat (N : ℕ) : pglCat N ⟶ glCat N := { app := fun A => (Um.toGL N A).toCatHom, naturality := fun _ _ _ => rfl }
def lineNat (N : ℕ) : pglCat N ⟶ glCat 1 where
  app A := (Um.toLine N A).toCatHom
  naturality A B f := by
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.hext (fun _ => rfl) (fun v w p => heq_of_eq ?_)
    change Matrix.GeneralLinearGroup.scalar (Fin 1) (Units.map (f.hom : A →* B) p.1.2) =
      Matrix.GeneralLinearGroup.map f.hom (Matrix.GeneralLinearGroup.scalar (Fin 1) p.1.2)
    ext i j
    obtain rfl : i = j := Subsingleton.elim _ _
    simp
def sigP (a b : ℕ) : ofCat (cat1 a b) ⟶ PGL (a + b) := ofCatMap (sig a b)
def rhoP (a b : ℕ) : ofCat (cat1 a b) ⟶ PGL a := ofCatMap (rho a b)
end LateralTheory.E.LeafHalf1Pf


