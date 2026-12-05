-- Prove2me | Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
-- name    : FiniteFields_Etale_SitesComplement
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:38:29.504154+00:00
-- url     : https://prove2.me/theorems/286e6448-2af2-5a7e-bfd5-414da36de014
-- title:
--   Objects of the small étale site of a scheme are étale over it
-- statement:
--   For a scheme $X$, every object $U\to X$ of the small étale site of $X$ (Mathlib's `X.Etale`) has an étale structure morphism (`smallEtaleObject_isEtale`).
--
--   **Formalization Note.** A complement to the published file `FiniteFields_Etale_Sites`, holding a single lemma.
-- source:
--   Auxiliary material of this formalization (étale sites), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Mathlib.AlgebraicGeometry.Sites.Proetale

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Objects of the small étale site of a scheme are étale over it -/

open CategoryTheory

namespace FiniteFields.Etale

open AlgebraicGeometry

universe u

theorem smallEtaleObject_isEtale (X : Scheme.{u}) (U : SmallEtaleSite X) :
    AlgebraicGeometry.Etale U.hom :=
  inferInstance

end FiniteFields.Etale


