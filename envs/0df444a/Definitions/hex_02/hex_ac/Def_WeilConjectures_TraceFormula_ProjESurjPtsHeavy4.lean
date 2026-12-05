-- Prove2me | Definitions.hex_02.hex_ac.Def_WeilConjectures_TraceFormula_ProjESurjPtsHeavy4
-- name    : WeilConjectures_TraceFormula_ProjESurjPtsHeavy4
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:20:15.998409+00:00
-- url     : https://prove2.me/theorems/02acd22c-137b-58da-a57f-d2fbed59fe90
-- title:
--   Surjectivity on strict henselizations: limits and base change
-- statement:
--   `HasESurj` passes to cofiltered limits of affine schemes étale over $Y$ and to base change of affine schemes to a strict henselization (`HasESurj.of_isLimit`, `hasESurj_bc`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c6.hex_d1.Def_WeilConjectures_P1Proper_OShLocalHeavy2
import Definitions.hex_15.hex_2f.Def_WeilConjectures_TraceFormula_ProjOShLimitHeavy2
import Definitions.hex_09.hex_ca.Def_WeilConjectures_TraceFormula_ProjESurjPts

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Surjectivity on strict henselizations: limits and base change -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Proj

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.Etale.ProLim WeilConjectures.P1Proper WeilConjectures.P1Proper.OShLocal WeilConjectures.P1Proper.FFaith

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

namespace HasESurj

theorem of_isLimit {Y : Scheme.{0}} {I : Type} [SmallCategory I] [IsCofiltered I]
    {E : I ⥤ Y.Etale} [∀ i, IsAffine (E.obj i).left] {c : Cone (Ed E)} (hc : IsLimit c)
    (p : c.pt ⟶ Y) (hp : ∀ i, c.π.app i ≫ (E.obj i).hom = p) (h : HasESurj Y) :
    HasESurj c.pt := fun Ω _ _ s' ↦
  have := isIso_rho_of_isLimit hc p hp s'
  esurj0A48_of_iso (asIso (rho p s')) (h Ω (s' ≫ p))

end HasESurj

theorem hasESurj_bc {S Y : Scheme.{0}} [IsAffine S] [IsAffine Y] (f : Y ⟶ S)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S) (hY : HasESurj Y) :
    HasESurj (pullback f (tc s)) := by
  have hE : ∀ i, IsAffine ((bcSys f (D₀ s)).obj i).left := fun i ↦ by
    change IsAffine (pullback ((D₀ s).obj i).hom f)
    have h1 : IsAffine ((D₀ s).obj i).left := isAffine_D₀ s i
    have h2 : IsAffineHom ((D₀ s).obj i).hom :=
      @isAffineHom_of_isAffine _ _ _ h1 (inferInstanceAs (IsAffine S))
    have : IsAffineHom (pullback.snd ((D₀ s).obj i).hom f) :=
      MorphismProperty.pullback_snd (P := @IsAffineHom) _ _ h2
    exact isAffine_of_isAffineHom (pullback.snd _ f)
  exact HasESurj.of_isLimit (isLimitBcCone (cD := cD s) f (D₀ s) (tc s) (htc s) (isLimitCD s)) _
    (bcCone_hp (cD := cD s) f (D₀ s) (tc s) (htc s)) hY

variable (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {U : Scheme.{0}} (g : U ⟶ Spec (.of A)) [LocallyOfFiniteType g]
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ Spec (.of A))

end WeilConjectures.TraceFormula.Proj


