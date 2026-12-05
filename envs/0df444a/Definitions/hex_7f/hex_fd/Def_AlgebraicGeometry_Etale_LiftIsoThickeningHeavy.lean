-- Prove2me | Definitions.hex_7f.hex_fd.Def_AlgebraicGeometry_Etale_LiftIsoThickeningHeavy
-- name    : AlgebraicGeometry_Etale_LiftIsoThickeningHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T22:58:10.058014+00:00
-- url     : https://prove2.me/theorems/7ffdcdbc-21f2-5320-8380-0e0bd94ee57d
-- title:
--   Isomorphisms of étale schemes lift uniquely along a thickening
-- statement:
--   Let $i:S_0\to S$ be a surjective closed immersion and $X,Y$ étale $S$-schemes. `AlgebraicGeometry.Etale.liftIso_thickening i e₀` lifts an isomorphism $e_0:X\times_SS_0\cong Y\times_SS_0$ to an isomorphism $e:X\cong Y$ whose base change is $e_0$ (by full faithfulness of base change).
--
--   **Formalization Note.** Companion file: full faithfulness is a separately published result imported as a statement.
-- source:
--   Stacks Project, chapter Étale Morphisms of Schemes (chapter PDF compiled 2026-07-14), Theorem 15.2 (tag 039R), proof, p. 17. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d4.hex_91.Def_AlgebraicGeometry_Etale_FullyFaithfulPullbackThickeningHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Isomorphisms of étale schemes lift uniquely along a thickening -/

set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open FiniteFields.Etale

/-- The lift of an isomorphism between base changes along a surjective closed immersion to an isomorphism of étale schemes over `S`. -/
def AlgebraicGeometry.Etale.liftIso_thickening
    {S0 S : Scheme.{u}} (i : S0 ⟶ S) [IsClosedImmersion i] [Surjective i]
    {X Y : S.Etale}
    (e0 : (smallEtaleBaseChange i).obj X ≅ (smallEtaleBaseChange i).obj Y) :
    {e : X ≅ Y // (smallEtaleBaseChange i).mapIso e = e0} := by
  let E := (AlgebraicGeometry.Etale.fullyFaithful_pullback_thickening i).isoEquiv (X := X) (Y := Y)
  exact ⟨E.symm e0, E.apply_symm_apply e0⟩


