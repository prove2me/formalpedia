-- Prove2me | Definitions.hex_06.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZmodSemilinear
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZmodSemilinear
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T19:12:10.472132+00:00
-- url     : https://prove2.me/theorems/06d559d7-bbfb-5e64-8485-90ef78ab211e
-- title:
--   Zmod Semilinear
-- statement:
--   Definitions and structural lemmas for Zmod Semilinear, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZmodSemilinear.lean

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
namespace GlobalTheory.EtC.ScalarExt
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
abbrev liftHom : ULift.{1} R →+* ULift.{1} S :=
  (ULift.ringEquiv.symm : S ≃+* ULift.{1} S).toRingHom.comp (φ.comp (ULift.ringEquiv : ULift.{1} R ≃+* R).toRingHom)
def ext : Shv R ⥤ Shv S :=
  Sheaf.composeAndSheafify Scheme.etaleTopology.{0}
    (ModuleCat.extendScalars (liftHom φ) : ModuleCat.{1} (ULift.{1} R) ⥤ ModuleCat.{1} (ULift.{1} S))
def adj : ext φ ⊣ restr φ :=
  Sheaf.adjunction Scheme.etaleTopology.{0} (ModuleCat.extendRestrictScalarsAdj.{1, 1, 1} (liftHom φ))
instance : (ext φ).IsLeftAdjoint := (adj φ).isLeftAdjoint
instance : (ext φ).PreservesZeroMorphisms := inferInstance
def extCx : Cx R ⥤ Cx S := (ext φ).mapHomologicalComplex _
variable {φ}
def semiHom {I : Cx R} {J : Cx S} (σ : SemiMap I J)
    (hl : ∀ (U : Scheme.{0}) (s : ℤ) (r : ULift.{1} R) (a : Sec (I.X s) U), σ.app U s (r • a) = liftHom φ r • σ.app U s a)
    (s : ℤ) : I.X s ⟶ (restr φ).obj (J.X s) where
  hom :=
    { app := fun U => ModuleCat.ofHom (X := (I.X s).obj.obj U) (Y := ((restr φ).obj (J.X s)).obj.obj U)
        { toFun := fun a => σ.app U.unop s a
          map_add' := map_add _
          map_smul' := fun r a => hl U.unop s r a }
      naturality := fun U V g => by
        ext a
        exact (σ.nat g.unop s a).symm }
def semiBar {I : Cx R} {J : Cx S} (σ : SemiMap I J)
    (hl : ∀ (U : Scheme.{0}) (s : ℤ) (r : ULift.{1} R) (a : Sec (I.X s) U), σ.app U s (r • a) = liftHom φ r • σ.app U s a) :
    (extCx φ).obj I ⟶ J where
  f s := ((adj φ).homEquiv _ _).symm (semiHom σ hl s)
  comm' s t _ := by
    change _ ≫ J.d s t = (ext φ).map (I.d s t) ≫ _
    rw [← Adjunction.homEquiv_naturality_left_symm, ← Adjunction.homEquiv_naturality_right_symm]
    congr 1
    ext U a
    change Sec.map (J.d s t) (σ.app U.unop s a) = σ.app U.unop t (Sec.map (I.d s t) a)
    exact σ.comm U.unop s t a
def unitSemi (I : Cx R) : SemiMap I ((extCx φ).obj I) where
  app U s := (((adj φ).unit.app (I.X s)).hom.app (op U)).hom.toAddMonoidHom
  nat g s a := by
    have h := ((adj φ).unit.app (I.X s)).hom.naturality g.op
    exact (congrArg (fun f => ModuleCat.Hom.hom f a) h).symm
  comm U s t a := by
    have h := (adj φ).unit.naturality (I.d s t)
    exact (congrArg (fun f : I.X s ⟶ (ext φ ⋙ restr φ).obj (I.X t) => ModuleCat.Hom.hom (f.hom.app (op U)) a) h).symm
end GlobalTheory.EtC.ScalarExt
end


