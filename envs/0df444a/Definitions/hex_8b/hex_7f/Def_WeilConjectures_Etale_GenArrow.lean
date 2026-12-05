-- Prove2me | Definitions.hex_8b.hex_7f.Def_WeilConjectures_Etale_GenArrow
-- name    : WeilConjectures_Etale_GenArrow
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:42:12.637011+00:00
-- url     : https://prove2.me/theorems/8b7f04db-cc1a-5f7d-91df-d9faea5472ba
-- title:
--   The map between generator sheaves induced by a map of étale schemes
-- statement:
--   For étale $Q$, $R$ over $X$ and $f:Q\to R$ over $X$, `genArrow f N` is the map $Q_!(\mathbb Z/N)\to R_!(\mathbb Z/N)$ (`genSheaf`) sending the canonical section of $Q$ to the restriction along $f$ of the canonical section of $R$.
-- source:
--   Freitag–Kiehl, Étale Cohomology and the Weil Conjecture (Springer 1988), II 1.11, p. 143; Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Definition 59.70.1 (tag 03S3), p. 113. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ae.hex_34.Def_WeilConjectures_Etale_GeneratorSheaves

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The map between generator sheaves induced by a map of étale schemes -/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale.TorsionColim

namespace WeilConjectures.Etale

universe u

/-- The map `genSheaf Q N ⟶ genSheaf R N` sending the canonical section of `Q` to the restriction along `f` of the canonical section of `R`. -/
def genArrow {X : Scheme.{u}} {Q R : X.Etale} (f : Q ⟶ R) (N : ℕ) : genSheaf Q N ⟶ genSheaf R N :=
  gen ((genSheaf R N).obj.map f.op (eSec R N)) (by rw [← map_nsmul, nsmul_eSec, map_zero])

end WeilConjectures.Etale


