-- Prove2me | Definitions.hex_c9.hex_81.Def_WeilConjectures_TraceFormula_ProjESurjPtsHeavy5
-- name    : WeilConjectures_TraceFormula_ProjESurjPtsHeavy5
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:35:19.198169+00:00
-- url     : https://prove2.me/theorems/c981568a-b719-5ac1-a03a-41bcb4035050
-- title:
--   Surjectivity on strict henselizations of algebras of finite type
-- statement:
--   For a perfect field $K$ and a $K$-algebra $R$ of finite type, `HasESurj` holds for $\operatorname{Spec}R$ (`hasESurj_spec`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_52.hex_88.Def_WeilConjectures_P1Proper_StrictDescentAllHeavy3
import Definitions.hex_09.hex_ca.Def_WeilConjectures_TraceFormula_ProjESurjPts

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Surjectivity on strict henselizations of algebras of finite type -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Proj

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.Etale.ProLim WeilConjectures.P1Proper WeilConjectures.P1Proper.OShLocal WeilConjectures.P1Proper.FFaith

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

theorem hasESurj_spec (K : Type) [Field K] [PerfectField K] (R : CommRingCat.{0}) [Algebra K R]
    [Algebra.FiniteType K R] : HasESurj (Spec R) := fun _ _ _ s ↦
  WeilConjectures.P1Proper.StrictDescent.esurj0A48_OSh_all (A := R) (s := s) K

variable (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {U : Scheme.{0}} (g : U ⟶ Spec (.of A)) [LocallyOfFiniteType g]
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ Spec (.of A))

end WeilConjectures.TraceFormula.Proj


