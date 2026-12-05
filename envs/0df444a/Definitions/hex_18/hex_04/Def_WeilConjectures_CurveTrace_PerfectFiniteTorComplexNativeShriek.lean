-- Prove2me | Definitions.hex_18.hex_04.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeShriek
-- name    : WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeShriek
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:45:19.038473+00:00
-- url     : https://prove2.me/theorems/18041de1-a9a6-523a-b1a4-ccebb87cbcef
-- title:
--   Extension by zero for sheaves of $\mathbb Z/n$-modules
-- statement:
--   For an open immersion $j$: `nativeShriek j n`: $j_!$ on sheaves of $\mathbb Z/n$-modules, compatible with forgetting (`nativeShriekForgetIso`), additive and exact (instances).
--
--   **Formalization Note.** This bundle carries a local limit `set_option maxHeartbeats 500000`.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 70.3 (tag 03S5): for $j:U\to X$ étale, $(j_!F)_{\bar x}=\bigoplus_{j(\bar u)=\bar x}F_{\bar u}$, p. 114. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_85.hex_1d.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeSections

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extension by zero for sheaves of $\mathbb Z/n$-modules -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.CoefficientComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
variable {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] (n : ℕ)

/-- Extension by zero for sheaves of `ZMod n`-modules. -/
def nativeShriek : Coefficients.Sheaves U n ⥤ Coefficients.Sheaves X n where
  obj F := Coefficients.liftSheaf X n
    ⟨(shriek j).obj ((Coefficients.forgetFunctor U n).obj F),
      TorsionActions.mapKilled (shriek j) n _ (Coefficients.forget_killed U n F)⟩
  map f := (Coefficients.forgetFunctor X n).preimage
    ((shriek j).map ((Coefficients.forgetFunctor U n).map f))
  map_id F := by
    apply (Coefficients.forgetFunctor X n).map_injective
    simp only [CategoryTheory.Functor.map_preimage, CategoryTheory.Functor.map_id]
    rfl
  map_comp f g := by
    apply (Coefficients.forgetFunctor X n).map_injective
    simp only [CategoryTheory.Functor.map_preimage, CategoryTheory.Functor.map_comp]

theorem nativeShriek_forget_map {F H : Coefficients.Sheaves U n} (f : F ⟶ H) :
    (Coefficients.forgetFunctor X n).map ((nativeShriek j n).map f) =
      (shriek j).map ((Coefficients.forgetFunctor U n).map f) :=
  (Coefficients.forgetFunctor X n).map_preimage _

/-- Extension by zero commutes with forgetting the module structure. -/
def nativeShriekForgetIso : nativeShriek j n ⋙ Coefficients.forgetFunctor X n ≅
    Coefficients.forgetFunctor U n ⋙ shriek j :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro F H f
    simpa only [Functor.comp_map, Iso.refl_hom, Category.comp_id, Category.id_comp] using nativeShriek_forget_map j n f)

/-- Extension by zero of `ZMod n`-module sheaves is additive. Registered as an instance. -/
instance nativeShriek_additive : (nativeShriek j n).Additive where
  map_add {F H} f g := by
    apply (Coefficients.forgetFunctor X n).map_injective
    simp only [CategoryTheory.Functor.map_add, nativeShriek_forget_map]

local instance nativeShriekUnderlying_finiteLimits : PreservesFiniteLimits (shriek j) :=
  preservesFiniteLimits_of_natIso
    ((shriekAdj j).leftAdjointUniq (shriekShAdj j)).symm

/-- Extension by zero preserves finite limits. Registered as an instance. -/
instance nativeShriek_finiteLimits : PreservesFiniteLimits (nativeShriek j n) := by
  letI : ReflectsLimitsOfSize.{0,0} (Coefficients.forgetFunctor X n) :=
    fullyFaithful_reflectsLimits _
  letI : ReflectsFiniteLimits (Coefficients.forgetFunctor X n) :=
    { reflects J _ _ :=
        reflectsLimitsOfShape_of_reflectsLimits J (Coefficients.forgetFunctor X n) }
  letI : PreservesFiniteLimits (nativeShriek j n ⋙ Coefficients.forgetFunctor X n) :=
    preservesFiniteLimits_of_natIso (nativeShriekForgetIso j n).symm
  exact preservesFiniteLimits_of_reflects_of_preserves (nativeShriek j n) (Coefficients.forgetFunctor X n)

/-- Extension by zero preserves finite colimits. Registered as an instance. -/
instance nativeShriek_finiteColimits : PreservesFiniteColimits (nativeShriek j n) := by
  letI : PreservesFiniteColimits (nativeShriek j n ⋙ Coefficients.forgetFunctor X n) :=
    preservesFiniteColimits_of_natIso (nativeShriekForgetIso j n).symm
  exact preservesFiniteColimits_of_reflects_of_preserves (nativeShriek j n) (Coefficients.forgetFunctor X n)

end WeilConjectures.CurveTrace.CoefficientComplex


