-- Prove2me | Definitions.hex_96.hex_77.Def_WeilConjectures_Etale_PlaceCompare
-- name    : WeilConjectures_Etale_PlaceCompare
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:06:15.903003+00:00
-- url     : https://prove2.me/theorems/96775eaf-d272-5b7d-8dd6-28ba242c14bf
-- title:
--   Local rings of a curve as valuation rings of places
-- statement:
--   For an integral scheme $X$ over $k$ and $x\in X$, if the image of $\mathcal O_{X,x}$ in $K(X)$ is a subring $S$, `stalkEquivPlace x hv` is the ring isomorphism $\mathcal O_{X,x}\cong S$.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_3a.hex_b1.Def_WeilConjectures_Curve_Valuations
import Definitions.hex_00.hex_45.Def_WeilConjectures_Etale_CurveCharts

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Local rings of a curve as valuation rings of places -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsDedekindDomain

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] {X : Scheme.{0}} (c : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X]

/-- The local ring at a point identified with its image in the function field. -/
def stalkEquivPlace (x : X) {S : Subring X.functionField}
    (hv : (algebraMap (X.presheaf.stalk x) X.functionField).range = S) :
    X.presheaf.stalk x ≃+* S :=
  (RingEquiv.ofLeftInverse (f := algebraMap (X.presheaf.stalk x) X.functionField)
    (Function.leftInverse_invFun (IsFractionRing.injective _ _))).trans (RingEquiv.subringCongr hv)

variable [SmoothOfRelativeDimension 1 c]

end WeilConjectures.Etale


