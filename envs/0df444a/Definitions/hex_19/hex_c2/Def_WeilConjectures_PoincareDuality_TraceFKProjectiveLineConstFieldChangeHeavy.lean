-- Prove2me | Definitions.hex_19.hex_c2.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineConstFieldChangeHeavy
-- name    : WeilConjectures_PoincareDuality_TraceFKProjectiveLineConstFieldChangeHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:17:55.905995+00:00
-- url     : https://prove2.me/theorems/19c2639b-68ff-58be-a563-663770722eb6
-- title:
--   Ext into μ_m on the projective line
-- statement:
--   `lineExtEquiv`: for $F\cong\mu_m$ on $\mathbb P^1_K$, the induced identification of Ext groups.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1e.hex_60.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineKummerFibre
import Definitions.hex_d7.hex_5a.Def_WeilConjectures_HigherDirectImage_CurveFibrePicHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Ext into μ_m on the projective line -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.GabberAffine
open WeilConjectures.ProjLine
open WeilConjectures.HigherDirectImage.Curve

namespace WeilConjectures.PoincareDuality.TraceFK

/-- The identification of Ext groups induced by `F ≅ μ_m` on `ℙ¹_K`. -/
private def lineExtEquiv {K : Type} [Field K] [IsAlgClosed K]
    (m : ℕ) [NeZero m] (hm : (m : K) ≠ 0)
    {F : SmallEtaleAbelianSheaf (P1 K)} (i : F ≅ mu (P1 K) m) :
    Ext (freeSheaf (smallEtaleSiteTopology (P1 K)) (topEtale (P1 K))) F 2 ≃+ ZMod m :=
  (extPrecompIso (freeSheafTerminalIso _ (termIsTerminal (P1 K))).symm F 2).trans
    ((hIso i 2).trans (H2muEquivZMod (P1.π K) m hm))

end WeilConjectures.PoincareDuality.TraceFK


