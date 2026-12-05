-- Prove2me | Definitions.hex_ba.hex_fa.Def_WeilConjectures_PoincareDuality_TraceFKRefinementRelativeLerayHeavy
-- name    : WeilConjectures_PoincareDuality_TraceFKRefinementRelativeLerayHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T06:40:21.932441+00:00
-- url     : https://prove2.me/theorems/bafaf14a-5ace-5200-8960-077a69a612ae
-- title:
--   Cohomology with supports along a refinement
-- statement:
--   `refinementRelativeLeray n`: the induced isomorphism on $H^n$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8e.hex_ff.Def_WeilConjectures_PoincareDuality_TraceFKRefinementWeight
import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy
import Definitions.hex_16.hex_fd.Def_WeilConjectures_PoincareDuality_TraceFKRefinementRelativeIsoHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Cohomology with supports along a refinement -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.PoincareDuality.TraceFK

local notation "PB" => smallEtalePullback

variable {U P Q Y : Scheme.{0}} (j : U ⟶ P) (j' : U ⟶ Q)
    [IsOpenImmersion j] [IsOpenImmersion j'] {r : P ⟶ Q}
    (h : IsPullback (𝟙 U) j j' r) (p : Q ⟶ Y) (F : SmallEtaleAbelianSheaf Y)
    [IsFinite r] [IsFinite p]

local notation "G" => (Functor.obj (PB (j ≫ (r ≫ p)) ⋙ shriek j) F)
local notation "G₀" => (Functor.obj (PB (j' ≫ p) ⋙ shriek j') F)

/-- The isomorphism on `Hⁿ` induced by the refinement comparison. -/
def refinementRelativeLeray (n : ℕ) : Sheaf.H G₀ n ≃+ Sheaf.H G n :=
  let e := @asIso _ _ _ _ (refinementRelativePushMap j j' h p F)
    (refinementRelativePushMap_isIso j j' h p F)
  (HFiniteEquiv p G₀ n).symm.trans ((hIso e n).trans (HFiniteEquiv (r ≫ p) G n))

end WeilConjectures.PoincareDuality.TraceFK


