-- Prove2me | Definitions.hex_45.hex_c0.Def_WeilConjectures_PoincareDuality_TraceFKAffineLineHigher
-- name    : WeilConjectures_PoincareDuality_TraceFKAffineLineHigher
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T00:37:32.785647+00:00
-- url     : https://prove2.me/theorems/45c057d2-3c95-5d7e-a60f-9108c05054d2
-- title:
--   The section at infinity of $\mathbb P^1_A$ is a closed immersion (local instance)
-- statement:
--   For a commutative ring $A$, the section at infinity $\operatorname{Spec}A\to\mathbb P^1_A$ (`infι A`) is a closed immersion (`affineLineHigherInfinityClosed`).
--
--   **Formalization Note.** A `local instance` is active only in its own file: files that need it reactivate it with `attribute [local instance]`. It is kept in a file of its own so that these files can import it.
-- source:
--   Auxiliary instance of this formalization (the section at infinity is a section of the separated morphism $\mathbb P^1_A\to\operatorname{Spec}A$); no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_68.hex_30.Def_WeilConjectures_PoincareDuality_TraceFKAffineLineCoefficients

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The section at infinity of $\mathbb P^1_A$ is a closed immersion (local instance) -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Finiteness (infι isClosedImmersion_infι)

namespace WeilConjectures.PoincareDuality.TraceFK

variable (A : Type) [CommRing A]

local instance affineLineHigherInfinityClosed : IsClosedImmersion (infι A) := isClosedImmersion_infι A

end WeilConjectures.PoincareDuality.TraceFK


