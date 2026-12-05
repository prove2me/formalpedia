-- Prove2me | Definitions.hex_02.hex_d0.Def_WeilConjectures_PoincareDuality_AcycLocalNormalCaseHeavy
-- name    : WeilConjectures_PoincareDuality_AcycLocalNormalCaseHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:26:49.115693+00:00
-- url     : https://prove2.me/theorems/02d09e31-be88-5c70-9bab-341b0bfb6043
-- title:
--   Evaluation at zero on the henselization along (I, X)
-- statement:
--   For $(A,I)$ henselian, `tEval`: the map from the henselization of $A[X]$ along $(I,X)$ to $A$ extending $X\mapsto0$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_71.hex_0c.Def_WeilConjectures_Etale_PairHenselizationLiftOutHeavy
import Definitions.hex_ac.hex_04.Def_WeilConjectures_PoincareDuality_AcycLocalNormalCase

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Evaluation at zero on the henselization along (I, X) -/

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false

open Polynomial IsLocalRing
open scoped TensorProduct

namespace WeilConjectures.PoincareDuality.AcycLocal

open WeilConjectures.Etale.Henselization WeilConjectures.Etale WeilConjectures.PoincareDuality.Normalization

section THensTools

variable (A : Type) [CommRing A] (I : Ideal A)

/-- Evaluation at `X = 0` on the henselization of `A[X]` along `(I, X)`. -/
def tEval [HenselianRing A I] : THens A I →+* A :=
  letI : Algebra A[X] A := (Polynomial.evalRingHom 0).toAlgebra
  liftOut (tIdeal A I) I (tIdeal_map_le A I)

end THensTools

end WeilConjectures.PoincareDuality.AcycLocal


