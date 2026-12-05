-- Prove2me | Definitions.hex_15.hex_28.Def_WeilConjectures_TraceFormula_ProjESurjPtsHeavy1
-- name    : WeilConjectures_TraceFormula_ProjESurjPtsHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:20:04.963293+00:00
-- url     : https://prove2.me/theorems/1528fa0f-5c54-510f-a8dd-2bdbb007a4a5
-- title:
--   Surjectivity on strict henselizations: étale local
-- statement:
--   `HasESurj` passes to schemes étale over $X$, and holds on $X$ if it holds on an étale cover (`HasESurj.of_etale`, `HasESurj.of_cover`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c6.hex_d1.Def_WeilConjectures_P1Proper_OShLocalHeavy2
import Definitions.hex_09.hex_ca.Def_WeilConjectures_TraceFormula_ProjESurjPts

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Surjectivity on strict henselizations: étale local -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Proj

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.Etale.ProLim WeilConjectures.P1Proper WeilConjectures.P1Proper.OShLocal WeilConjectures.P1Proper.FFaith

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

namespace HasESurj

theorem of_etale {V X : Scheme.{0}} (e : V ⟶ X) [Etale e] (h : HasESurj X) : HasESurj V :=
  fun Ω _ _ v ↦ esurj0A48_of_iso (oshIsoOfEtale e v) (h Ω (v ≫ e))

theorem of_cover {X : Scheme.{0}}
    (h : ∀ x : X, ∃ (V : Scheme.{0}) (e : V ⟶ X) (_ : Etale e), x ∈ Set.range e ∧ HasESurj V) :
    HasESurj X := by
  intro Ω _ _ x
  obtain ⟨V, e, he, ⟨v, hv⟩, hV⟩ := h (x default)
  obtain ⟨l, hl, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed e x v hv
  subst hl
  exact esurj0A48_of_iso (oshIsoOfEtale e l).symm (hV Ω l)

end HasESurj

variable (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {U : Scheme.{0}} (g : U ⟶ Spec (.of A)) [LocallyOfFiniteType g]
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ Spec (.of A))

end WeilConjectures.TraceFormula.Proj


