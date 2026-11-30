-- Prove2me | Definitions.hex_5a.hex_ab.Def_Development_EtaleCohomology_EtaleSheaves_HalfDegreeVanishing_SecondBlockUnimodularLocusInclusionMono
-- name    : Development_EtaleCohomology_EtaleSheaves_HalfDegreeVanishing_SecondBlockUnimodularLocusInclusionMono
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:48:20.893632+00:00
-- url     : https://prove2.me/theorems/5aab2201-e823-58d7-b07c-6f8e5edb6d83
-- title:
--   Second Block Unimodular Locus Inclusion Mono
-- statement:
--   Definitions and structural lemmas for Second Block Unimodular Locus Inclusion Mono, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/HalfDegreeVanishing/SecondBlockUnimodularLocusInclusionMono.lean

import Definitions.hex_10.hex_14.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeomPf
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
namespace LateralTheory.E.HalfDegreeVanishing
variable {E : Spc} {a b : ℕ} (V : E ⟶ ofCat (glCat a)) (W : E ⟶ ofCat (glCat b))
def pv {n : ℕ} {X : Scheme.{0}} (x : Sx (PB (bsumOf V W)) n X) : Fin (n + 1) ⥤ Um (a + b) (Scheme.Γ.obj (op X)) :=
  ((pullback.snd (bsumOf V W) (PGL.pr (a + b))).app (op (SimplexCategory.mk n))).app (op X) x
def pe {n : ℕ} {X : Scheme.{0}} (x : Sx (PB (bsumOf V W)) n X) : Sx E n X :=
  ((pullback.fst (bsumOf V W) (PGL.pr (a + b))).app (op (SimplexCategory.mk n))).app (op X) x
def pw {n : ℕ} {X : Scheme.{0}} (e : Sx E n X) : Fin (n + 1) ⥤ SingleObj (GL (Fin b) (Scheme.Γ.obj (op X))) :=
  (W.app (op (SimplexCategory.mk n))).app (op X) e
def pV {n : ℕ} {X : Scheme.{0}} (e : Sx E n X) : Fin (n + 1) ⥤ SingleObj (GL (Fin a) (Scheme.Γ.obj (op X))) :=
  (V.app (op (SimplexCategory.mk n))).app (op X) e
def wb {A : Type} (v : Fin (a + b) → A) : Fin b → A := fun i => v (Fin.natAdd a i)
def AllSec {n : ℕ} {X : Scheme.{0}} (x : Sx (PB (bsumOf V W)) n X) : Prop :=
  ∀ i, Ideal.span (Set.range (wb (a := a) ((pv V W x).obj i).1)) = ⊤
theorem pv_res {n : ℕ} {X Y : Scheme.{0}} (k : Y ⟶ X) (x : Sx (PB (bsumOf V W)) n X) (i : Fin (n + 1)) :
    ((pv V W (((PB (bsumOf V W)).obj (op (SimplexCategory.mk n))).map k.op x)).obj i).1 =
      Scheme.Γ.map k.op ∘ ((pv V W x).obj i).1 := by
  have h := ConcreteCategory.congr_hom (((pullback.snd (bsumOf V W) (PGL.pr (a + b))).app (op (SimplexCategory.mk n))).naturality k.op) x
  unfold pv
  erw [h]
  rfl
theorem pv_simp {n m : ℕ} {X : Scheme.{0}} (θ : SimplexCategory.mk m ⟶ SimplexCategory.mk n) (x : Sx (PB (bsumOf V W)) n X)
    (i : Fin (m + 1)) :
    (pv V W ((((PB (bsumOf V W)).map θ.op).app (op X)) x)).obj i = (pv V W x).obj (θ.toOrderHom i) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app ((pullback.snd (bsumOf V W) (PGL.pr (a + b))).naturality θ.op) (op X)) x
  unfold pv
  erw [h]
  rfl
theorem allSec_res {n : ℕ} {X Y : Scheme.{0}} (k : Y ⟶ X) (x : Sx (PB (bsumOf V W)) n X) (hx : AllSec V W x) :
    AllSec V W (((PB (bsumOf V W)).obj (op (SimplexCategory.mk n))).map k.op x) := by
  intro i
  have e : wb (a := a) ((pv V W (((PB (bsumOf V W)).obj (op (SimplexCategory.mk n))).map k.op x)).obj i).1 =
      (Scheme.Γ.map k.op).hom ∘ wb (a := a) ((pv V W x).obj i).1 := by
    rw [pv_res]; rfl
  rw [e, Set.range_comp, ← Ideal.map_span, hx i, Ideal.map_top]
theorem allSec_simp {n m : ℕ} {X : Scheme.{0}} (θ : SimplexCategory.mk m ⟶ SimplexCategory.mk n) (x : Sx (PB (bsumOf V W)) n X)
    (hx : AllSec V W x) : AllSec V W ((((PB (bsumOf V W)).map θ.op).app (op X)) x) := by
  intro i
  rw [pv_simp]
  exact hx _
def U2obj (n : SimplexCategoryᵒᵖ) : PSh where
  obj X := {x : ((PB (bsumOf V W)).obj n).obj X // AllSec V W (n := n.unop.len) (X := X.unop) x}
  map k := TypeCat.ofHom fun x => ⟨((PB (bsumOf V W)).obj n).map k x.1, allSec_res V W k.unop x.1 x.2⟩
  map_id X := by ext x; exact FunctorToTypes.map_id_apply _ _
  map_comp f g := by ext x; exact FunctorToTypes.map_comp_apply _ _ _ _
def U2 : Spc where
  obj := U2obj V W
  map θ :=
    { app := fun X => TypeCat.ofHom fun x => ⟨(((PB (bsumOf V W)).map θ).app X) x.1, allSec_simp V W θ.unop x.1 x.2⟩
      naturality := fun X Y k => by
        ext x
        apply Subtype.ext
        dsimp [U2obj]
        exact FunctorToTypes.naturality ((PB (bsumOf V W)).map θ) k x.1 }
  map_id n := by
    ext X x
    apply Subtype.ext
    dsimp [U2obj]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app ((PB (bsumOf V W)).map_id n) X) x.1
  map_comp f g := by
    ext X x
    apply Subtype.ext
    dsimp [U2obj]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app ((PB (bsumOf V W)).map_comp f g) X) x.1
def f2 : U2 V W ⟶ PB (bsumOf V W) where
  app n := { app := fun X => TypeCat.ofHom Subtype.val, naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl
end LateralTheory.E.HalfDegreeVanishing
namespace LateralTheory.E.HalfDegreeVanishing
def LeafMapW : Prop := ∀ {E : Spc} {a b : ℕ} (V : E ⟶ ofCat (glCat a)) (W : E ⟶ ofCat (glCat b)),
  ∃ g : U2 V W ⟶ PGL b, g ≫ PGL.pr b = f2 V W ≫ PB.pr _ ≫ W ∧
    g ≫ PGL.line b = f2 V W ≫ pullback.snd (bsumOf V W) (PGL.pr (a + b)) ≫ PGL.line (a + b)
end LateralTheory.E.HalfDegreeVanishing


