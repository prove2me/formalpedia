-- Prove2me | Definitions.hex_11.hex_8b.Def_WeilConjectures_TraceFormula_ProjResGlueHeavy
-- name    : WeilConjectures_TraceFormula_ProjResGlueHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:10:12.3517+00:00
-- url     : https://prove2.me/theorems/118b9ed8-9882-5769-9279-9e64b300026d
-- title:
--   The comparison of resolutions is a quasi-isomorphism
-- statement:
--   The map $\psi_Z$ from the pullback of an injective resolution to a resolution of the pullback is a quasi-isomorphism (`quasiIso_ψZ`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_be.hex_2e.Thm_WeilConjectures_TraceFormula_Proj_psiZ_comm
import Definitions.hex_5a.hex_ac.Def_WeilConjectures_TraceFormula_ProjResGlue

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The comparison of resolutions is a quasi-isomorphism -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Shift

variable {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] [HasZeroObject 𝒞] [HasZeroObject 𝒟]
  [HasShift 𝒞 ℤ] [HasShift 𝒟 ℤ] [Preadditive 𝒞] [Preadditive 𝒟]
  [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] [∀ n : ℤ, (shiftFunctor 𝒟 n).Additive]
  [Pretriangulated 𝒞] [Pretriangulated 𝒟]
  (Φ : 𝒞 ⥤ 𝒟) [Φ.CommShift ℤ] [Φ.IsTriangulated]

variable {Φ} {V : 𝒞}

end Shift

section Gabber

open Abelian DerivedCategory

universe w w' t t' u u' v v'

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [HasExt.{w} 𝒜] [HasDerivedCategory.{t} 𝒜]
  {ℬ : Type u'} [Category.{v'} ℬ] [Abelian ℬ] [HasExt.{w'} ℬ] [HasDerivedCategory.{t'} ℬ]
  (R : 𝒜 ⥤ ℬ) [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
  {O : 𝒜} {O' : ℬ} (τ : O' ⟶ R.obj O)

end Gabber

section TExact

open DerivedCategory

variable {𝒜 ℬ : Type*} [Category* 𝒜] [Abelian 𝒜] [HasDerivedCategory 𝒜] [Category* ℬ] [Abelian ℬ]
  [HasDerivedCategory ℬ] (G : 𝒜 ⥤ ℬ) [G.Additive] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G]

end TExact

section Etale

open AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale DerivedCategory

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

variable {Z Z' : Scheme.{0}} (i : Z' ⟶ Z)

section BC

variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) {F : SmallEtaleAbelianSheaf Y} (R : InjectiveResolution F)
  (R' : InjectiveResolution ((smallEtalePullback g').obj F))
  (ψ : ((smallEtalePullback g').mapHomologicalComplex _).obj R.cocomplex ⟶ R'.cocomplex)
  (hψ : (smallEtalePullback g').map (R.ι.f 0) ≫ ψ.f 0 = R'.ι.f 0)

include hψ in

lemma quasiIso_ψZ : QuasiIso (ψZ (smallEtalePullback g') R R' ψ) := by
  have hc := WeilConjectures.TraceFormula.Proj.psiZ_comm (smallEtalePullback g') R R' ψ hψ
  rw [← Category.assoc] at hc
  have : QuasiIso ((((smallEtalePullback g').mapCochainComplexSingleFunctor 0).inv.app F ≫
      (cxPull g').map R.ι') ≫ ψZ (smallEtalePullback g') R R' ψ) := by
    rw [hc]
    infer_instance
  exact quasiIso_of_comp_left (((smallEtalePullback g').mapCochainComplexSingleFunctor 0).inv.app F ≫
    (cxPull g').map R.ι') _

end BC

end Etale

end WeilConjectures.TraceFormula.Proj


