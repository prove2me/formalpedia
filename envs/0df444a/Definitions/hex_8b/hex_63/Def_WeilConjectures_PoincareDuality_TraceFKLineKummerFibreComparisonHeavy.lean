-- Prove2me | Definitions.hex_8b.hex_63.Def_WeilConjectures_PoincareDuality_TraceFKLineKummerFibreComparisonHeavy
-- name    : WeilConjectures_PoincareDuality_TraceFKLineKummerFibreComparisonHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T22:54:01.745944+00:00
-- url     : https://prove2.me/theorems/8b63080f-74ce-55bd-83be-2ac2627c8908
-- title:
--   The degree on the projective line over an algebraically closed field
-- statement:
--   `lineKummer_constDegree`: $H^2(\mathbb P^1_\Omega,\mathbb Z/m)\cong\mathbb Z/m$, through $\mathbb Z/m\cong\mu_m$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8a.hex_83.Def_WeilConjectures_PoincareDuality_TraceFKHigherGlobalSectionCoefficient
import Definitions.hex_d5.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineKummerIso
import Definitions.hex_d7.hex_5a.Def_WeilConjectures_HigherDirectImage_CurveFibrePicHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The degree on the projective line over an algebraically closed field -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.GabberAffine
open WeilConjectures.ProjLine WeilConjectures.HigherDirectImage.Curve

namespace WeilConjectures.PoincareDuality.TraceFK

/-- `H²(ℙ¹_Ω, ℤ/m) ≅ ℤ/m` for an algebraically closed field `Ω`. -/
def lineKummer_constDegree {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (m : ℕ) [NeZero m] (hm : (m : Ω) ≠ 0) {ζ : Ω} (hζ : IsPrimitiveRoot ζ m) :
    Ext (freeSheaf (smallEtaleSiteTopology (P1 Ω)) (topEtale (P1 Ω)))
      (constZN (P1 Ω) m) 2 ≃+ ZMod m :=
  (extPrecompIso (freeSheafTerminalIso _ (termIsTerminal (P1 Ω))).symm
    (constZN (P1 Ω) m) 2).trans
      ((hIso (constIsoMu (P1.π Ω) m hζ) 2).trans (H2muEquivZMod (P1.π Ω) m hm))

end WeilConjectures.PoincareDuality.TraceFK


