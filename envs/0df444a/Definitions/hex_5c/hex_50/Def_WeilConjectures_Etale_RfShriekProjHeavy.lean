-- Prove2me | Definitions.hex_5c.hex_50.Def_WeilConjectures_Etale_RfShriekProjHeavy
-- name    : WeilConjectures_Etale_RfShriekProjHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T00:06:06.730313+00:00
-- url     : https://prove2.me/theorems/5c504de7-8eaa-5d18-bd4a-16821690b367
-- title:
--   Dimension of the base change of a fibre to an algebraic extension
-- statement:
--   For $f:X\to S$ and $s:\operatorname{Spec}\Omega\to S$ whose residue field extension is integral, if the fibre of $f$ over the image point has dimension $\le d$, then so does $X\times_S\operatorname{Spec}\Omega$ (`topologicalKrullDim_pullback_field_le`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_76.hex_06.Thm_WeilConjectures_Etale_RfShriek_topologicalKrullDim_le_of_isIntegralHom
import Definitions.hex_6e.hex_3a.Def_WeilConjectures_Etale_RfShriekProj

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Dimension of the base change of a fibre to an algebraic extension -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.RfShriek

open WeilConjectures.Etale WeilConjectures.Etale.HenselPair
open WeilConjectures.Etale.ProperBaseChangeP1 WeilConjectures.Etale.LambdaInj
open WeilConjectures.Etale.P1BaseChange
open WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Additivity

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

theorem topologicalKrullDim_pullback_field_le {X S : Scheme.{0}} (f : X ⟶ S)
    {Ω : Type} [Field Ω] (s : Spec (.of Ω) ⟶ S)
    (hint : (S.descResidueField (Scheme.stalkClosedPointTo s)).hom.IsIntegral) (d : ℕ)
    (hd : topologicalKrullDim ↥(f.base ⁻¹' {s (IsLocalRing.closedPoint Ω)}) ≤ d) :
    topologicalKrullDim ↥(pullback f s) ≤ d := by
  let x := s (IsLocalRing.closedPoint Ω)
  let φ := S.descResidueField (Scheme.stalkClosedPointTo s)
  have hφ : Spec.map φ ≫ S.fromSpecResidueField x = s :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField Ω S s
  let m : pullback f s ⟶ pullback f (S.fromSpecResidueField x) :=
    pullback.lift (pullback.fst f s) (pullback.snd f s ≫ Spec.map φ)
      (by rw [Category.assoc, hφ, pullback.condition])
  have hsq : IsPullback m (pullback.snd f s) (pullback.snd f (S.fromSpecResidueField x))
      (Spec.map φ) := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback f (S.fromSpecResidueField x))
    rw [pullback.lift_fst, hφ]
    exact IsPullback.of_hasPullback f s
  have : IsIntegralHom (Spec.map φ) := IsIntegralHom.SpecMap_iff.2 hint
  have : IsIntegralHom m := MorphismProperty.of_isPullback (P := @IsIntegralHom) hsq.flip this
  calc topologicalKrullDim ↥(pullback f s)
      ≤ topologicalKrullDim ↥(f.fiber x) := WeilConjectures.Etale.RfShriek.topologicalKrullDim_le_of_isIntegralHom m
    _ = topologicalKrullDim ↥(f.base ⁻¹' {x}) :=
      IsHomeomorph.topologicalKrullDim_eq _ (f.fiberHomeo x).isHomeomorph
    _ ≤ d := hd

end WeilConjectures.Etale.RfShriek


