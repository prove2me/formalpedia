-- Prove2me | Definitions.hex_a0.hex_e4.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficients
-- name    : WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficients
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:01:08.60484+00:00
-- url     : https://prove2.me/theorems/a0e4ad9a-dd00-5e7e-b9d9-82171b144b4e
-- title:
--   Sheaves of $\mathbb Z/n$-modules are abelian sheaves killed by $n$
-- statement:
--   `Sheaves X n`: sheaves of $\mathbb Z/n$-modules on $X_{ét}$; `killedSheafProperty`, `StrictSheaves`: abelian sheaves killed by $n$; `forgetFunctor`; `toStrict`: full and faithful; `liftPresheaf`, `liftSheaf`: the inverse construction; `equivalence`: the two categories are equivalent.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_96.hex_33.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexTotal

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Sheaves of $\mathbb Z/n$-modules are abelian sheaves killed by $n$ -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry FiniteFields.Etale
namespace WeilConjectures.CurveTrace.CoefficientComplex
namespace Coefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (X : Scheme.{0}) (n : ℕ)

/-- Sheaves of `ZMod n`-modules on the small étale site. -/
abbrev Sheaves := Sheaf (smallEtaleSiteTopology X) (ModuleCat.{1} (ZMod n))
/-- The property of an abelian sheaf of being killed by `n`. -/
def killedSheafProperty : ObjectProperty (SmallEtaleAbelianSheaf X) := fun F => n • 𝟙 F = 0
/-- Abelian sheaves killed by `n`. -/
abbrev StrictSheaves := (killedSheafProperty X n).FullSubcategory

/-- Forgetting `ZMod n`-modules to abelian groups is full. Registered as an instance. -/
instance moduleForget_full : (forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).Full where
  map_surjective {M N} f := by
    let a : M →+ N := f.hom
    exact ⟨ModuleCat.ofHom (a.toZModLinearMap n), rfl⟩

/-- Forgetting a sheaf of `ZMod n`-modules to an abelian sheaf. -/
abbrev forgetFunctor : Sheaves X n ⥤ SmallEtaleAbelianSheaf X :=
  sheafCompose (smallEtaleSiteTopology X) (forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1})

theorem forget_killed (F : Sheaves X n) : n • 𝟙 ((forgetFunctor X n).obj F) = 0 := by
  ext V x
  change F.obj.obj V at x
  change n • x = 0
  rw [← Nat.cast_smul_eq_nsmul (ZMod n), ZMod.natCast_self, zero_smul]

/-- A sheaf of `ZMod n`-modules as an abelian sheaf killed by `n`. -/
def toStrict : Sheaves X n ⥤ StrictSheaves X n where
  obj F := ⟨(forgetFunctor X n).obj F, forget_killed X n F⟩
  map f := ObjectProperty.homMk ((forgetFunctor X n).map f)
  map_id F := by apply ObjectProperty.hom_ext; exact (forgetFunctor X n).map_id F
  map_comp f g := by apply ObjectProperty.hom_ext; exact (forgetFunctor X n).map_comp f g

/-- The comparison is faithful. Registered as an instance. -/
instance toStrict_faithful : (toStrict X n).Faithful where
  map_injective h := (forgetFunctor X n).map_injective (congrArg (fun a => a.hom) h)

/-- The comparison is full. Registered as an instance. -/
instance toStrict_full : (toStrict X n).Full where
  map_surjective f := by
    obtain ⟨a, ha⟩ := (forgetFunctor X n).map_surjective f.hom
    refine ⟨a, ?_⟩
    apply ObjectProperty.hom_ext
    exact ha

theorem sectionKilled (F : StrictSheaves X n) (V : X.Etaleᵒᵖ) :
    n • 𝟙 (F.obj.obj.obj V) = 0 := by
  have h := congrArg (fun a : F.obj ⟶ F.obj => a.hom.app V) F.property
  exact h

/-- An `n`-torsion sheaf as a presheaf of `ZMod n`-modules. -/
def liftPresheaf (F : StrictSheaves X n) : X.Etaleᵒᵖ ⥤ ModuleCat.{1} (ZMod n) where
  obj V := letI := TorsionActions.coefficientModule n (F.obj.obj.obj V) (sectionKilled X n F V)
           ModuleCat.of (ZMod n) (F.obj.obj.obj V)
  map {V W} f := by
    letI := TorsionActions.coefficientModule n (F.obj.obj.obj V) (sectionKilled X n F V)
    letI := TorsionActions.coefficientModule n (F.obj.obj.obj W) (sectionKilled X n F W)
    exact ModuleCat.ofHom ((F.obj.obj.map f).hom.toZModLinearMap n)
  map_id V := by
    apply (forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).map_injective
    exact F.obj.obj.map_id V
  map_comp f g := by
    apply (forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).map_injective
    exact F.obj.obj.map_comp f g

/-- An `n`-torsion sheaf as a sheaf of `ZMod n`-modules. -/
def liftSheaf (F : StrictSheaves X n) : Sheaves X n :=
  ⟨liftPresheaf X n F,
    Presheaf.isSheaf_of_isSheaf_comp (smallEtaleSiteTopology X) (liftPresheaf X n F)
      (forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}) F.obj.property⟩

/-- The comparison is essentially surjective. Registered as an instance. -/
instance toStrict_essSurj : (toStrict X n).EssSurj where
  mem_essImage F := ⟨liftSheaf X n F, ⟨ObjectProperty.isoMk _ (Iso.refl F.obj)⟩⟩

/-- The comparison is an equivalence. Registered as an instance. -/
instance toStrict_isEquivalence : (toStrict X n).IsEquivalence where

/-- Sheaves of `ZMod n`-modules are equivalent to abelian sheaves killed by `n`. -/
def equivalence : Sheaves X n ≌ StrictSheaves X n := (toStrict X n).asEquivalence

end Coefficients
end WeilConjectures.CurveTrace.CoefficientComplex


