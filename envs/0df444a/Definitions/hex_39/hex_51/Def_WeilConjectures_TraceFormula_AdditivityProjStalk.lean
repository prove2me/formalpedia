-- Prove2me | Definitions.hex_39.hex_51.Def_WeilConjectures_TraceFormula_AdditivityProjStalk
-- name    : WeilConjectures_TraceFormula_AdditivityProjStalk
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:42:45.838072+00:00
-- url     : https://prove2.me/theorems/3951c9f8-0c29-5ae2-aed7-3456e3d0e3a4
-- title:
--   The two structure maps of projective space agree
-- statement:
--   For a commutative ring $A$ and $N\in\mathbb N$, the structure morphism `PN.toSpec A N` of $\mathbb P^N_A=\operatorname{Proj}A[x_0,\dots,x_N]$ (through the degree-zero part) equals Mathlib's projection `ProjSpace.π A N` (`PN.toSpec_eq_π`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e4.hex_00.Def_WeilConjectures_TraceFormula_AdditivityStalk
import Definitions.hex_50.hex_54.Def_WeilConjectures_TraceFormula_ProjStalk

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The two structure maps of projective space agree -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Additivity

open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] MvPolynomial.gradedAlgebra

theorem PN.toSpec_eq_π (A : Type) [CommRing A] (N : ℕ) :
    PN.toSpec A N = ProjSpace.π A N := by
  unfold PN.toSpec ProjSpace.π
  congr 3

end WeilConjectures.TraceFormula.Additivity


