-- Prove2me | Definitions.hex_0c.hex_49.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwTensExistsPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafTwTensExistsPf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T21:07:43.892139+00:00
-- url     : https://prove2.me/theorems/0c4976fb-6d5a-59e8-a2df-fdc2a476d823
-- title:
--   Leaf Tw Tens Exists Pf
-- statement:
--   Definitions and structural lemmas for Leaf Tw Tens Exists Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwTensExistsPf.lean

import Definitions.hex_61.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPairHtpyPf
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
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC MonoidalCategory
open scoped TensorProduct DirectSum
namespace LateralTheory.E.LeafTwTensExistsPf
variable {R : Type} [CommRing R]
abbrev PSh1 (R : Type) [CommRing R] := Scheme.{0}ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} R)
def tF (R : Type) [CommRing R] : Shv R ⥤ Shv R ⥤ PSh1 R :=
  sheafToPresheaf _ _ ⋙ curriedTensor (PSh1 R) ⋙ (Functor.whiskeringLeft _ _ _).obj (sheafToPresheaf _ _)
instance : MonoidalPreadditive (PSh1 R) where
  whiskerLeft_zero := by intros; exact NatTrans.ext (funext fun U => by simp; rfl)
  zero_whiskerRight := by intros; exact NatTrans.ext (funext fun U => by simp; rfl)
  whiskerLeft_add := by intros; exact NatTrans.ext (funext fun U => by simp; rfl)
  add_whiskerRight := by intros; exact NatTrans.ext (funext fun U => by simp; rfl)
instance : (tF R).PreservesZeroMorphisms where
  map_zero A B := by
    apply NatTrans.ext; funext C
    change (sheafToPresheaf _ _).map (0 : A ⟶ B) ▷ C.obj = 0
    rw [Functor.map_zero]; exact MonoidalPreadditive.zero_whiskerRight
instance (A : Shv R) : ((tF R).obj A).PreservesZeroMorphisms where
  map_zero B C := by
    change A.obj ◁ (sheafToPresheaf _ _).map (0 : B ⟶ C) = 0
    rw [Functor.map_zero]; exact MonoidalPreadditive.whiskerLeft_zero
example (I J : Cx R) : HomologicalComplex.HasMapBifunctor I J (tF R) (ComplexShape.up ℤ) := inferInstance
example (P : PSh1 R) : Presheaf.IsLocallySurjective Scheme.etaleTopology (toSheafify Scheme.etaleTopology P) := inferInstance
example (P : PSh1 R) : Presheaf.IsLocallyInjective Scheme.etaleTopology (toSheafify Scheme.etaleTopology P) := inferInstance
abbrev P (I J : Cx R) : CochainComplex (PSh1 R) ℤ := HomologicalComplex.mapBifunctor I J (tF R) (ComplexShape.up ℤ)
abbrev T (I J : Cx R) : Cx R := ((presheafToSheaf Scheme.etaleTopology _).mapHomologicalComplex _).obj (P I J)
abbrev jm (I J : Cx R) (s t w : ℤ) (h : s + t = w) : ((tF R).obj (I.X s)).obj (J.X t) ⟶ sheafify Scheme.etaleTopology ((P I J).X w) :=
  HomologicalComplex.ιMapBifunctor I J (tF R) (ComplexShape.up ℤ) s t w h ≫ toSheafify Scheme.etaleTopology _
theorem jm_d (I J : Cx R) (s t w : ℤ) (h : s + t = w) :
    jm I J s t w h ≫ sheafifyMap Scheme.etaleTopology ((P I J).d w (w + 1)) =
      ((tF R).map (I.d s (s + 1))).app (J.X t) ≫ jm I J (s + 1) t (w + 1) (by omega) +
      s.negOnePow • (((tF R).obj (I.X s)).map (J.d t (t + 1)) ≫ jm I J s (t + 1) (w + 1) (by omega)) := by
  rw [jm, Category.assoc, ← toSheafify_naturality, ← Category.assoc, HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add,
    HomologicalComplex.mapBifunctor.ι_D₁, HomologicalComplex.mapBifunctor.ι_D₂,
    HomologicalComplex.mapBifunctor.d₁_eq _ _ _ _ (show (ComplexShape.up ℤ).Rel s (s + 1) by simp) _ _ (by simp; omega),
    HomologicalComplex.mapBifunctor.d₂_eq _ _ _ _ _ (show (ComplexShape.up ℤ).Rel t (t + 1) by simp) _ (by simp; omega)]
  simp [Preadditive.add_comp, Category.assoc]
def tau (I J : Cx R) : Pair I J (T I J) where
  mul U s t w h := (TensorProduct.mk _ _ _).compr₂ ((jm I J s t w h).app (op U)).hom
  nat := by
    intro V U g s t w h a b
    have := congrArg (fun f => f.hom (a ⊗ₜ b)) ((jm I J s t w h).naturality g.op)
    exact this.symm
  leibniz := by
    intro U s t w h a b
    change ((jm I J s t w h ≫ sheafifyMap Scheme.etaleTopology ((P I J).d w (w + 1))).app (op U)).hom (a ⊗ₜ b) = _
    rw [jm_d]
    simp only [NatTrans.app_add, NatTrans.app_zsmul, NatTrans.comp_app, ModuleCat.hom_add, ModuleCat.hom_comp,
      LinearMap.add_apply, LinearMap.comp_apply, Units.smul_def]
    simp only [ModuleCat.hom_zsmul, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply]
    rfl
def Phi (I J : Cx R) (U : Scheme.{0}) (w : ℤ) : Tens I J U w →ₗ[ULift.{1} R] ToType ((P I J).X w |>.obj (op U)) := by
  classical
  exact DirectSum.toModule _ _ _ fun p =>
    ((HomologicalComplex.ιMapBifunctor I J (tF R) (ComplexShape.up ℤ) p.1.1 p.1.2 w p.2).app (op U)).hom
abbrev GX (I J : Cx R) : GradedObject (ℤ × ℤ) (PSh1 R) :=
  ((((tF R).mapBifunctorHomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj I).obj J).toGradedObject
def hcol (I J : Cx R) (U : Scheme.{0}) (w : ℤ) :
    IsColimit (((evaluation Scheme.{0}ᵒᵖ (ModuleCat.{1} (ULift.{1} R))).obj (op U)).mapCocone
      ((GX I J).cofanMapObj (ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)) w)) :=
  isColimitOfPreserves _ ((GX I J).isColimitCofanMapObj _ w)
def dsCocone (I J : Cx R) (U : Scheme.{0}) (w : ℤ) :
    Cocone (Discrete.functor ((GX I J).mapObjFun (ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)) w) ⋙
      (evaluation Scheme.{0}ᵒᵖ (ModuleCat.{1} (ULift.{1} R))).obj (op U)) where
  pt := ModuleCat.of (ULift.{1} R) (Tens I J U w)
  ι := Discrete.natTrans fun k => ModuleCat.ofHom (DirectSum.lof (ULift.{1} R) _
    (fun p : {p : ℤ × ℤ // p.1 + p.2 = w} => Sec (I.X p.1.1) U ⊗[ULift.{1} R] Sec (J.X p.1.2) U) ⟨k.as.1, k.as.2⟩)
end LateralTheory.E.LeafTwTensExistsPf


