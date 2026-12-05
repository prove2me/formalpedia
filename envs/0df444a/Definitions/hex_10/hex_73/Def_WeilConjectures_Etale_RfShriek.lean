-- Prove2me | Definitions.hex_10.hex_73.Def_WeilConjectures_Etale_RfShriek
-- name    : WeilConjectures_Etale_RfShriek
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T00:17:05.307553+00:00
-- url     : https://prove2.me/theorems/107367df-ce3f-519e-997b-84fd31654500
-- title:
--   Higher direct images with compact support for a compactification
-- statement:
--   For an open immersion $j:U\to P$ and $\bar f:P\to S$, `higher j fbar q` is the functor $F\mapsto R^q\bar f_*(j_!F)$ from abelian sheaves on $U_{ét}$ to abelian sheaves on $S_{ét}$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 92.2 (tag 095U): $R^qf_*F=0$ for $q>2n$ when $f$ is proper with fibres of dimension $\le n$ and $F$ torsion, p. 187. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ca.hex_8f.Def_WeilConjectures_Etale_CurveCdReduced

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Higher direct images with compact support for a compactification -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

universe u

namespace WeilConjectures.Etale.RfShriek

open WeilConjectures.Etale

variable {U P S : Scheme.{u}} (j : U ⟶ P) [IsOpenImmersion j] (fbar : P ⟶ S)

/-- The functor `F ↦ R^q f̄_* (j_! F)` for a compactification `(j, f̄)`. -/
abbrev higher (q : ℕ) : SmallEtaleAbelianSheaf U ⥤ SmallEtaleAbelianSheaf S :=
  shriek j ⋙ higherDirectImage fbar q

end WeilConjectures.Etale.RfShriek


