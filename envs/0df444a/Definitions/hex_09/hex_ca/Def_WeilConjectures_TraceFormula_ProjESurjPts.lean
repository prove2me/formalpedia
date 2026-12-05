-- Prove2me | Definitions.hex_09.hex_ca.Def_WeilConjectures_TraceFormula_ProjESurjPts
-- name    : WeilConjectures_TraceFormula_ProjESurjPts
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T10:04:37.257137+00:00
-- url     : https://prove2.me/theorems/09cab2de-79cf-5d4f-af42-f9ad14a23c88
-- title:
--   Surjectivity on strictly henselian local rings at all points
-- statement:
--   `HasESurj X`: for every separably closed geometric point $x$ of $X$, the strict henselization at $x$ satisfies the surjectivity property `ESurj0A48`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_10.hex_a0.Def_WeilConjectures_ArtinApprox_SepReduction
import Definitions.hex_46.hex_f6.Def_WeilConjectures_TraceFormula_ProjESurjQuot
import Definitions.hex_8c.hex_d5.Def_WeilConjectures_TraceFormula_ProjOShLimit

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Surjectivity on strictly henselian local rings at all points -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Proj

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.Etale.ProLim WeilConjectures.P1Proper WeilConjectures.P1Proper.OShLocal WeilConjectures.P1Proper.FFaith

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

/-- The strict henselizations of `X` at all geometric points satisfy `ESurj0A48`. -/
def HasESurj (X : Scheme.{0}) : Prop :=
  ∀ (Ω : Type) [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X), ESurj0A48 (OSh x)

variable (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {U : Scheme.{0}} (g : U ⟶ Spec (.of A)) [LocallyOfFiniteType g]
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ Spec (.of A))

omit [PerfectField K] in

lemma lft_toK : LocallyOfFiniteType (g ≫ Spec.map (CommRingCat.ofHom (algebraMap K A))) := by
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A))) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  infer_instance

end WeilConjectures.TraceFormula.Proj


