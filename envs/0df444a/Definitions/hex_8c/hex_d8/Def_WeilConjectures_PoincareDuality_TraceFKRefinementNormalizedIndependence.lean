-- Prove2me | Definitions.hex_8c.hex_d8.Def_WeilConjectures_PoincareDuality_TraceFKRefinementNormalizedIndependence
-- name    : WeilConjectures_PoincareDuality_TraceFKRefinementNormalizedIndependence
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T06:40:12.424914+00:00
-- url     : https://prove2.me/theorems/8cd88f0a-4389-5518-96b9-9027d185ed72
-- title:
--   Pulling back along a refinement
-- statement:
--   Here $j:U\to P$, $j':U\to Q$ are open immersions and $r:P\to Q$ a refinement with $j'=j\circ r$ (pullback square), over $p:Q\to Y$. `normalizedRefinementPull`, `normalizedRefinementSupportMap`: the comparison maps along $r$ of sheaves with supports.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_32.hex_11.Def_WeilConjectures_PoincareDuality_TraceFKRefinementRelativeAugmentation

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pulling back along a refinement -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

/-- The pullback along the refinement of a sheaf with supports. -/
def normalizedRefinementPull {U P Q : Scheme.{0}} (j : U ⟶ P) (j' : U ⟶ Q)
    [IsOpenImmersion j] [IsOpenImmersion j'] {r : P ⟶ Q}
    (h : IsPullback (𝟙 U) j j' r) (A : Ab.{1}) :
    (smallEtalePullback r).obj ((shriek j').obj (const U A)) ⟶ (shriek j).obj (const U A) :=
  normalizedRelativePull j j' h (𝟙 Q) A

/-- The comparison of supports along the refinement. -/
def normalizedRefinementSupportMap {U P Q : Scheme.{0}} (j : U ⟶ P) (j' : U ⟶ Q)
    [IsOpenImmersion j] [IsOpenImmersion j'] {r : P ⟶ Q}
    (h : IsPullback (𝟙 U) j j' r) (A : Ab.{1}) :
    (shriek j').obj (const U A) ⟶ (smallEtalePushforward r).obj ((shriek j).obj (const U A)) :=
  (smallEtalePullbackPushforwardAdjunction r).unit.app _ ≫
    (smallEtalePushforward r).map (normalizedRefinementPull j j' h A)

end WeilConjectures.PoincareDuality.TraceFK


