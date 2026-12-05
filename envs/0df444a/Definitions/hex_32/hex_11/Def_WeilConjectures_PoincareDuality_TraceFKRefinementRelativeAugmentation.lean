-- Prove2me | Definitions.hex_32.hex_11.Def_WeilConjectures_PoincareDuality_TraceFKRefinementRelativeAugmentation
-- name    : WeilConjectures_PoincareDuality_TraceFKRefinementRelativeAugmentation
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T05:50:40.893537+00:00
-- url     : https://prove2.me/theorems/3211d83b-76cf-5988-986c-90f225b8642a
-- title:
--   The relative pullback along a refinement
-- statement:
--   Here $j:U\to P$, $j':U\to Q$ are open immersions and $r:P\to Q$ a refinement with $j'=j\circ r$ (pullback square), over $p:Q\to Y$. `normalizedRelativePull`: the pullback along $r$ of $j'_!$ of a pulled-back sheaf.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_08.hex_ca.Def_WeilConjectures_PoincareDuality_TraceFKRefinementRelativeCoefficient
import Definitions.hex_da.hex_ab.Def_WeilConjectures_PoincareDuality_TraceFKRefinementSupportMono

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The relative pullback along a refinement -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.PoincareDuality.TraceFK

local notation "PB" => smallEtalePullback

/-- The pullback along the refinement of `j'_!` of a pulled-back sheaf. -/
def normalizedRelativePull {U P Q Y : Scheme.{0}} (j : U ⟶ P) (j' : U ⟶ Q)
    [IsOpenImmersion j] [IsOpenImmersion j'] {r : P ⟶ Q}
    (h : IsPullback (𝟙 U) j j' r) (p : Q ⟶ Y) (A : Ab.{1}) :
    (PB r).obj ((shriek j').obj (const U A)) ⟶ (shriek j).obj (const U A) :=
  (PB r).map ((shriek j').map (constIso (j' ≫ p) A).inv) ≫
    refinementRelativePullMap j j' h p (const Y A) ≫
    (shriek j).map (constIso (j ≫ (r ≫ p)) A).hom

end WeilConjectures.PoincareDuality.TraceFK


