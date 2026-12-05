-- Prove2me | Definitions.hex_34.hex_cd.Def_WeilConjectures_TraceFormula_ProjESurjPtsHeavy2
-- name    : WeilConjectures_TraceFormula_ProjESurjPtsHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:20:14.991168+00:00
-- url     : https://prove2.me/theorems/34cda921-49ae-5873-a2a0-3b0a1d4e7b71
-- title:
--   Surjectivity on strict henselizations: quotients
-- statement:
--   If $R\to R_0$ is surjective and `HasESurj` holds for $\operatorname{Spec}R$, it holds for $\operatorname{Spec}R_0$ (`HasESurj.of_surjective`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_6d.hex_f9.Thm_WeilConjectures_TraceFormula_Proj_esurj0A48_of_surjective
import Theorems.hex_bc.hex_05.Thm_WeilConjectures_TraceFormula_Proj_rho_surjective_of_surjective
import Definitions.hex_09.hex_ca.Def_WeilConjectures_TraceFormula_ProjESurjPts

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Surjectivity on strict henselizations: quotients -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Proj

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.Etale.ProLim WeilConjectures.P1Proper WeilConjectures.P1Proper.OShLocal WeilConjectures.P1Proper.FFaith

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

namespace HasESurj

theorem of_surjective {R R₀ : CommRingCat.{0}} (φ : R ⟶ R₀) (hφ : Function.Surjective φ.hom)
    (h : HasESurj (Spec R)) : HasESurj (Spec R₀) := fun Ω _ _ z ↦
  WeilConjectures.TraceFormula.Proj.esurj0A48_of_surjective (rho (Spec.map φ) z).hom (WeilConjectures.TraceFormula.Proj.rho_surjective_of_surjective φ hφ z)
    (h Ω (z ≫ Spec.map φ))

end HasESurj

variable (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {U : Scheme.{0}} (g : U ⟶ Spec (.of A)) [LocallyOfFiniteType g]
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ Spec (.of A))

end WeilConjectures.TraceFormula.Proj


