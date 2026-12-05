-- Prove2me | Definitions.hex_cb.hex_77.Def_WeilConjectures_TraceFormula_FinitenessNoethClosedResHeavy
-- name    : WeilConjectures_TraceFormula_FinitenessNoethClosedResHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:45:24.91961+00:00
-- url     : https://prove2.me/theorems/cb77432e-5b1a-5821-95c1-904e64520c4b
-- title:
--   The residue field extension is algebraic
-- statement:
--   For $A\to A'$ surjective, the residue field of the strict henselization at $s'$ is algebraic over the one at its image (`kap_isAlgebraic`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_4b.hex_63.Thm_WeilConjectures_HigherDirectImage_Curve_kap_algebraic
import Definitions.hex_44.hex_01.Def_WeilConjectures_TraceFormula_FinitenessNoethClosedRes

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The residue field extension is algebraic -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Polynomial

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.ProjLine

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Local

variable {X X' : Scheme.{0}} (g : X' ⟶ X) {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (s' : Spec (.of Ω) ⟶ X')

end Local

section Ring

variable {A A' : Type} [CommRing A] [CommRing A'] [Algebra A A']
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ Spec (.of A'))

theorem kap_isAlgebraic (hA : Function.Surjective (algebraMap A A')) :
    letI := (kmap A s').toAlgebra
    Algebra.IsAlgebraic (HigherDirectImage.Curve.kap (s' ≫ gA A A')) (HigherDirectImage.Curve.kap s') := by
  letI := (kmap A s').toAlgebra
  refine ⟨fun y ↦ ?_⟩
  obtain ⟨q, hq0, hqy⟩ := WeilConjectures.HigherDirectImage.Curve.kap_algebraic s' y
  obtain ⟨q0, rfl⟩ := Polynomial.map_surjective (algebraMap A A') hA q
  have key : (q0.map (HigherDirectImage.Curve.phiKap (s' ≫ gA A A'))).map (kmap A s') =
      (q0.map (algebraMap A A')).map (HigherDirectImage.Curve.phiKap s') := by
    rw [Polynomial.map_map, Polynomial.map_map, kmap_comp_phiKap]
  refine ⟨q0.map (HigherDirectImage.Curve.phiKap (s' ≫ gA A A')), fun h ↦ hq0 ?_, ?_⟩
  · rw [← key, h, Polynomial.map_zero]
  · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact (congrArg (Polynomial.eval y) key).trans hqy

end Ring

section Res

variable {A A' : Type} [CommRing A] [CommRing A'] [Algebra A A']
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ Spec (.of A'))

end Res

end WeilConjectures.TraceFormula.Finiteness


