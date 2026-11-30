-- Prove2me | Definitions.hex_90.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendScalarsUliftHomAdditive
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendScalarsUliftHomAdditive
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T19:11:46.432971+00:00
-- url     : https://prove2.me/theorems/90d5981e-a3a2-5077-91d3-2dd81e69e250
-- title:
--   Extend Scalars Ulift Hom Additive
-- statement:
--   Definitions and structural lemmas for Extend Scalars Ulift Hom Additive, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtendScalarsUliftHomAdditive.lean

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
namespace GlobalTheory.EtC
section ExtScalars
variable {R S : Type} [CommRing R] [CommRing S]
def uliftHom (φ : R →+* S) : ULift.{1} R →+* ULift.{1} S :=
  (ULift.ringEquiv.symm : S ≃+* ULift.{1} S).toRingHom.comp (φ.comp (ULift.ringEquiv : ULift.{1} R ≃+* R).toRingHom)
instance extendScalars_uliftHom_additive (φ : R →+* S) :
    (ModuleCat.extendScalars.{1, 1, 1} (uliftHom φ)).Additive where
  map_add {M N} g h := by
    letI := (uliftHom φ).toAlgebra
    ext m
    exact TensorProduct.tmul_add (R := ULift.{1} R) (1 : ULift.{1} S) (g.hom m) (h.hom m)
def extSh (φ : R →+* S) : Shv R ⥤ Shv S :=
  sheafToPresheaf _ _ ⋙ (Functor.whiskeringRight _ _ _).obj (ModuleCat.extendScalars.{1, 1, 1} (uliftHom φ)) ⋙
    presheafToSheaf _ _
instance (φ : R →+* S) : (extSh φ).Additive := by
  unfold extSh; infer_instance
def extSh.sec (φ : R →+* S) (F : Shv R) (U : Scheme.{0}) : Sec F U →+ Sec ((extSh φ).obj F) U :=
  ((toSheafify Scheme.etaleTopology (F.obj ⋙ ModuleCat.extendScalars.{1, 1, 1} (uliftHom φ))).app (op U)).hom.toAddMonoidHom.comp
    ((ModuleCat.extendRestrictScalarsAdj.{1, 1, 1} (uliftHom φ)).unit.app (F.obj.obj (op U))).hom.toAddMonoidHom
theorem extSh.sec_res (φ : R →+* S) (F : Shv R) {V U : Scheme.{0}} (g : V ⟶ U) (a : Sec F U) :
    Sec.res g (extSh.sec φ F U a) = extSh.sec φ F V (Sec.res g a) := by
  have e1 := (toSheafify Scheme.etaleTopology (F.obj ⋙ ModuleCat.extendScalars.{1, 1, 1} (uliftHom φ))).naturality g.op
  have e2 := (ModuleCat.extendRestrictScalarsAdj.{1, 1, 1} (uliftHom φ)).unit.naturality (F.obj.map g.op)
  have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e1)
    (((ModuleCat.extendRestrictScalarsAdj.{1, 1, 1} (uliftHom φ)).unit.app (F.obj.obj (op U))).hom a)
  have h2 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e2) a
  exact h1.symm.trans (congrArg _ h2.symm)
theorem extSh.sec_map (φ : R →+* S) {F G : Shv R} (f : F ⟶ G) (U : Scheme.{0}) (a : Sec F U) :
    Sec.map ((extSh φ).map f) (extSh.sec φ F U a) = extSh.sec φ G U (Sec.map f a) := by
  have e1 := NatTrans.congr_app (toSheafify_naturality Scheme.etaleTopology
      (Functor.whiskerRight f.hom (ModuleCat.extendScalars.{1, 1, 1} (uliftHom φ)))) (op U)
  have e2 := (ModuleCat.extendRestrictScalarsAdj.{1, 1, 1} (uliftHom φ)).unit.naturality (f.hom.app (op U))
  have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e1)
    (((ModuleCat.extendRestrictScalarsAdj.{1, 1, 1} (uliftHom φ)).unit.app (F.obj.obj (op U))).hom a)
  have h2 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e2) a
  exact h1.symm.trans (congrArg _ h2.symm)
abbrev extCx (φ : R →+* S) (I : Cx R) : Cx S := ((extSh φ).mapHomologicalComplex _).obj I
def extπ (φ : R →+* S) (I : Cx R) : SemiMap I (extCx φ I) where
  app U s := extSh.sec φ (I.X s) U
  nat g s a := extSh.sec_res φ (I.X s) g a
  comm U s t a := extSh.sec_map φ (I.d s t) U a
def extAug (φ : R →+* S) (F : Shv R) : sgl ((extSh φ).obj F) ⟶ extCx φ (res R F) :=
  (HomologicalComplex.singleMapHomologicalComplex (extSh φ) (ComplexShape.up ℤ) 0).inv.app F ≫
    ((extSh φ).mapHomologicalComplex _).map (resAug F)
end ExtScalars
end GlobalTheory.EtC
end


