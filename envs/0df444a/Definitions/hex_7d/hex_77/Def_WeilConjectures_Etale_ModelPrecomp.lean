-- Prove2me | Definitions.hex_7d.hex_77.Def_WeilConjectures_Etale_ModelPrecomp
-- name    : WeilConjectures_Etale_ModelPrecomp
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T11:30:37.456861+00:00
-- url     : https://prove2.me/theorems/7d7784d5-ca3c-50ef-9b46-d5908d35831e
-- title:
--   Twisting a model by an automorphism of the source
-- statement:
--   For a model $C=(P,j,p)$ of $f:X\to S$ and an automorphism $e$ of $X$ over $S$, `modelPrecomp C e he` is the model $(P,j\circ e,p)$ of $f$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.8, p. 357. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ec.hex_8f.Def_WeilConjectures_PoincareDuality_TraceFKAffineTopTransport
import Definitions.hex_26.hex_71.Def_WeilConjectures_PoincareDuality_TraceFKRelativeAffineStep
import Definitions.hex_c4.hex_dc.Def_WeilConjectures_PoincareDuality_TraceFKRelativePolynomialGeometry

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Twisting a model by an automorphism of the source -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

open WeilConjectures.PoincareDuality.TraceFK (Model)


namespace WeilConjectures.Etale

/-- The model `(P, e ≫ j, p)` of `f` obtained by precomposing the open immersion with an automorphism `e` of `X` over `S`. -/
def modelPrecomp {X S : Scheme.{0}} {f : X ⟶ S} (C : Model f) (e : X ≅ X) (he : e.hom ≫ f = f) : Model f where
  P := C.P
  j := e.hom ≫ C.j
  p := C.p
  fac := by rw [Category.assoc, C.fac, he]

end WeilConjectures.Etale


