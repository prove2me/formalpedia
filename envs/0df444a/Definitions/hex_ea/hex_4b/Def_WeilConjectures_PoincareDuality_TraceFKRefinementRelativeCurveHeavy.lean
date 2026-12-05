-- Prove2me | Definitions.hex_ea.hex_4b.Def_WeilConjectures_PoincareDuality_TraceFKRefinementRelativeCurveHeavy
-- name    : WeilConjectures_PoincareDuality_TraceFKRefinementRelativeCurveHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T07:23:35.531281+00:00
-- url     : https://prove2.me/theorems/ea4bf911-84af-5e2d-934c-1041de996060
-- title:
--   Cohomology with supports along a refinement, constants
-- statement:
--   `refinementRelativeLerayConst`: $H^m(Q,j'_!A)\cong H^m(P,j_!A)$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d1.hex_40.Def_WeilConjectures_Etale_TraceFlatDegreeZero
import Definitions.hex_ba.hex_fa.Def_WeilConjectures_PoincareDuality_TraceFKRefinementRelativeLerayHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Cohomology with supports along a refinement, constants -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.PoincareDuality.TraceFK


variable {U P Q Y : Scheme.{0}} (j : U ⟶ P) (j' : U ⟶ Q)
    [IsOpenImmersion j] [IsOpenImmersion j'] {r : P ⟶ Q}
    (h : IsPullback (𝟙 U) j j' r) (p : Q ⟶ Y) [IsFinite r] [IsFinite p]

/-- `H^m(Q, j'_! A) ≅ H^m(P, j_! A)` along the refinement. -/
def refinementRelativeLerayConst (A : Ab.{1}) (m : ℕ) :
    ((shriek j').obj (const U A)).H m ≃+ ((shriek j).obj (const U A)).H m :=
  let a := (hIso ((shriek j').mapIso (constIso (j' ≫ p) A).symm) m)
  let b := refinementRelativeLeray j j' h p (const Y A) m
  let c := (hIso ((shriek j).mapIso (constIso (j ≫ (r ≫ p)) A).symm) m)
  a.trans (b.trans c.symm)

end WeilConjectures.PoincareDuality.TraceFK


