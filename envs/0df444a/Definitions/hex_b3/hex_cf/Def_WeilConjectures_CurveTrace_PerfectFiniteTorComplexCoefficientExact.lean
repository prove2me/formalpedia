-- Prove2me | Definitions.hex_b3.hex_cf.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficientExact
-- name    : WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficientExact
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:09:41.223319+00:00
-- url     : https://prove2.me/theorems/b3cf9de9-1818-56be-9e87-bca87047268d
-- title:
--   Sheaves killed by $n$ form an exact subcategory
-- statement:
--   Abelian sheaves killed by $n$ contain $0$ and are closed under subobjects, quotients, limits and colimits; the inclusion preserves finite limits and colimits (instances). Sheaves of $\mathbb Z/n$-modules form an abelian category with a derived category; forgetting to abelian sheaves is additive, exact (instances) and reflects quasi-isomorphisms.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a0.hex_e4.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficients

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Sheaves killed by $n$ form an exact subcategory -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry FiniteFields.Etale
open scoped ZeroObject
namespace WeilConjectures.CurveTrace.CoefficientComplex.Coefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (X : Scheme.{0}) (n : ℕ)

/-- Sheaves killed by `n` contain zero. Registered as an instance. -/
instance strict_containsZero : (killedSheafProperty X n).ContainsZero :=
  ⟨⟨0, isZero_zero _, by simp [killedSheafProperty]⟩⟩

/-- Sheaves killed by `n` are closed under subobjects. Registered as an instance. -/
instance strict_subobjects : (killedSheafProperty X n).IsClosedUnderSubobjects where
  prop_of_mono {A B} f _ hB := by
    change n • 𝟙 A = 0
    change n • 𝟙 B = 0 at hB
    apply (cancel_mono f).1
    calc
      (n • 𝟙 A) ≫ f = f ≫ (n • 𝟙 B) := by simp
      _ = 0 ≫ f := by rw [hB]; simp

/-- Sheaves killed by `n` are closed under quotients. Registered as an instance. -/
instance strict_quotients : (killedSheafProperty X n).IsClosedUnderQuotients where
  prop_of_epi {A B} f _ hA := by
    change n • 𝟙 B = 0
    change n • 𝟙 A = 0 at hA
    apply (cancel_epi f).1
    calc
      f ≫ (n • 𝟙 B) = (n • 𝟙 A) ≫ f := by simp
      _ = f ≫ 0 := by rw [hA]; simp

/-- Sheaves killed by `n` are closed under limits. Registered as an instance. -/
instance strict_limits (J : Type*) [Category* J] :
    (killedSheafProperty X n).IsClosedUnderLimitsOfShape J where
  limitsOfShape_le := by
    rintro A ⟨p⟩
    change n • 𝟙 A = 0
    apply p.isLimit.hom_ext
    intro j
    change (n • 𝟙 A) ≫ p.π.app j = 0 ≫ p.π.app j
    have hj : n • 𝟙 (p.diag.obj j) = 0 := p.prop_diag_obj j
    calc
      (n • 𝟙 A) ≫ p.π.app j = p.π.app j ≫ (n • 𝟙 _) := by simp
      _ = 0 ≫ p.π.app j := by rw [hj]; simp

/-- Sheaves killed by `n` are closed under colimits. Registered as an instance. -/
instance strict_colimits (J : Type*) [Category* J] :
    (killedSheafProperty X n).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro A ⟨p⟩
    change n • 𝟙 A = 0
    apply p.isColimit.hom_ext
    intro j
    change p.ι.app j ≫ (n • 𝟙 A) = p.ι.app j ≫ 0
    have hj : n • 𝟙 (p.diag.obj j) = 0 := p.prop_diag_obj j
    calc
      p.ι.app j ≫ (n • 𝟙 A) = (n • 𝟙 _) ≫ p.ι.app j := by simp
      _ = p.ι.app j ≫ 0 := by rw [hj]; simp

/-- Sheaves killed by `n` are closed under finite products. Registered as an instance. -/
instance strict_finiteProducts : (killedSheafProperty X n).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ := inferInstance

/-- The inclusion of `n`-torsion sheaves preserves finite limits. Registered as an instance. -/
instance strict_inclusion_finiteLimits : PreservesFiniteLimits (killedSheafProperty X n).ι where
  preservesFiniteLimits J _ _ := by infer_instance

/-- The inclusion of `n`-torsion sheaves preserves finite colimits. Registered as an instance. -/
instance strict_inclusion_finiteColimits : PreservesFiniteColimits (killedSheafProperty X n).ι where
  preservesFiniteColimits J _ _ := by infer_instance

/-- Sheaves of `ZMod n`-modules form an abelian category. Registered as an instance. -/
instance native_abelian : Abelian (Sheaves X n) := by
  letI : HasLimitsOfSize.{1, 1} (ModuleCat.{1} (ZMod n)) :=
    ModuleCat.hasLimitsOfSize.{1, 1, 1, 0}
  letI : HasFiniteProducts (Sheaves X n) := inferInstance
  exact abelianOfEquivalence (C := Sheaves X n) (D := StrictSheaves X n) (toStrict X n)

/-- The derived category of sheaves of `ZMod n`-modules. -/
@[instance_reducible] def hasDerivedCategorySheaves : HasDerivedCategory (Sheaves X n) :=
  HasDerivedCategory.standard _

/-- Forgetting to abelian sheaves is additive. Registered as an instance. -/
instance forget_additive : (forgetFunctor X n).Additive where
  map_add := rfl

/-- The comparison with `n`-torsion sheaves is additive. Registered as an instance. -/
instance toStrict_additive : (toStrict X n).Additive where
  map_add := rfl

/-- Forgetting to abelian sheaves preserves finite limits. Registered as an instance. -/
instance forget_finiteLimits : PreservesFiniteLimits (forgetFunctor X n) := by
  change PreservesFiniteLimits (toStrict X n ⋙ (killedSheafProperty X n).ι)
  infer_instance

/-- Forgetting to abelian sheaves preserves finite colimits. Registered as an instance. -/
instance forget_finiteColimits : PreservesFiniteColimits (forgetFunctor X n) := by
  change PreservesFiniteColimits (toStrict X n ⋙ (killedSheafProperty X n).ι)
  infer_instance

theorem forget_quasiIso_iff {K L : CochainComplex (Sheaves X n) ℤ} (f : K ⟶ L) :
    QuasiIso (((forgetFunctor X n).mapHomologicalComplex (ComplexShape.up ℤ)).map f) ↔ QuasiIso f :=
  HomologicalComplex.quasiIso_map_iff_of_preservesHomology f (forgetFunctor X n)

end WeilConjectures.CurveTrace.CoefficientComplex.Coefficients


