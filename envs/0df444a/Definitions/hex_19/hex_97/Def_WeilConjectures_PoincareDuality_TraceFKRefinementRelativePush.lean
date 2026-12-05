-- Prove2me | Definitions.hex_19.hex_97.Def_WeilConjectures_PoincareDuality_TraceFKRefinementRelativePush
-- name    : WeilConjectures_PoincareDuality_TraceFKRefinementRelativePush
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T05:18:47.699195+00:00
-- url     : https://prove2.me/theorems/1997222a-8c51-5756-a972-c11f5c8ae76c
-- title:
--   The refinement comparison of pushforwards
-- statement:
--   Here $j:U\to P$, $j':U\to Q$ are open immersions and $r:P\to Q$ a refinement with $j'=j\circ r$ (pullback square), over $p:Q\to Y$. `refinementRelativePushMap`: $p_*j'_!(\ldots)\to(r\circ p)_*j_!(\ldots)$ through the unit of $r^*\dashv r_*$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d3.hex_78.Def_WeilConjectures_Etale_TraceFlatStalkComp
import Definitions.hex_08.hex_ca.Def_WeilConjectures_PoincareDuality_TraceFKRefinementRelativeCoefficient
import Definitions.hex_b4.hex_bc.Def_WeilConjectures_PoincareDuality_TraceFKRefinementSupportMap

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The refinement comparison of pushforwards -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.PoincareDuality.TraceFK

local notation "PB" => smallEtalePullback
local notation "PF" => smallEtalePushforward

variable {U P Q Y : Scheme.{0}} (j : U ⟶ P) (j' : U ⟶ Q)
    [IsOpenImmersion j] [IsOpenImmersion j'] {r : P ⟶ Q}
    (h : IsPullback (𝟙 U) j j' r) (p : Q ⟶ Y) (F : SmallEtaleAbelianSheaf Y)

local notation "G" => (Functor.obj (PB (j ≫ (r ≫ p)) ⋙ shriek j) F)
local notation "G₀" => (Functor.obj (PB (j' ≫ p) ⋙ shriek j') F)

/-- The comparison `p_* j'_! ⟶ (r ≫ p)_* j_!` along the refinement. -/
def refinementRelativePushMap : (PF p).obj G₀ ⟶ (PF (r ≫ p)).obj G :=
  (PF p).map ((smallEtalePullbackPushforwardAdjunction r).unit.app G₀ ≫
    (PF r).map (refinementRelativePullMap j j' h p F)) ≫
    (smallEtalePushforwardComp r p).hom.app G

end WeilConjectures.PoincareDuality.TraceFK


