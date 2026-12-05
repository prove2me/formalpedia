-- Prove2me | Definitions.hex_d4.hex_91.Def_AlgebraicGeometry_Etale_FullyFaithfulPullbackThickeningHeavy
-- name    : AlgebraicGeometry_Etale_FullyFaithfulPullbackThickeningHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T22:56:53.837917+00:00
-- url     : https://prove2.me/theorems/d491d5eb-aad8-5994-afd9-d5416ec67a16
-- title:
--   Base change along a thickening is fully faithful on étale schemes
-- statement:
--   Let $i:S_0\to S$ be a surjective closed immersion. `AlgebraicGeometry.Etale.fullyFaithful_pullback_thickening i`: the base change functor $X\mapsto X\times_SS_0$ from étale $S$-schemes to étale $S_0$-schemes is fully faithful.
--
--   **Formalization Note.** Companion file: the bijectivity of morphisms over $S$ is a separately published result imported as a statement.
-- source:
--   Stacks Project, chapter Étale Morphisms of Schemes (chapter PDF compiled 2026-07-14), Theorem 15.2 (tag 039R), proof, first step, p. 17. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Theorems.hex_50.hex_2b.Thm_AlgebraicGeometry_Etale_bijective_pullback_map_thickening

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Base change along a thickening is fully faithful on étale schemes -/

set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open FiniteFields.Etale

/-- Base change along a surjective closed immersion is fully faithful on étale schemes. -/
def AlgebraicGeometry.Etale.fullyFaithful_pullback_thickening
    {S0 S : Scheme.{u}} (i : S0 ⟶ S) [IsClosedImmersion i] [Surjective i] :
    (smallEtaleBaseChange i).FullyFaithful := by
  let F := smallEtaleBaseChange i
  let E := Scheme.Etale.forget S
  let E0 := Scheme.Etale.forget S0
  have hBijective (Y X : S.Etale) :
      Function.Bijective (F.map : (Y ⟶ X) → (F.obj Y ⟶ F.obj X)) := by
    letI targetEtale : Etale (E.obj X).hom := X.prop
    have hOver := AlgebraicGeometry.Etale.bijective_pullback_map_thickening i
      (E.obj Y) (E.obj X)
    constructor
    · intro a b hMap
      apply E.map_injective
      apply hOver.injective
      change E0.map (F.map a) = E0.map (F.map b)
      exact congrArg (fun k => E0.map k) hMap
    · intro phi
      obtain ⟨psi, hPsi⟩ := hOver.surjective (E0.map phi)
      refine ⟨E.preimage psi, ?_⟩
      apply E0.map_injective
      change (Over.pullback i).map (E.map (E.preimage psi)) = E0.map phi
      rw [E.map_preimage psi]
      exact hPsi
  letI faithfulBaseChange : F.Faithful := {
    map_injective := fun {Y X} a b h => (hBijective Y X).injective h }
  letI fullBaseChange : F.Full := {
    map_surjective := fun {Y X} phi => (hBijective Y X).surjective phi }
  exact CategoryTheory.Functor.FullyFaithful.ofFullyFaithful F


