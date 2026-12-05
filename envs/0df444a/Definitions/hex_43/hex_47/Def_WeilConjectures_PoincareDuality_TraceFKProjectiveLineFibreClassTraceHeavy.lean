-- Prove2me | Definitions.hex_43.hex_47.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineFibreClassTraceHeavy
-- name    : WeilConjectures_PoincareDuality_TraceFKProjectiveLineFibreClassTraceHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T22:54:16.347961+00:00
-- url     : https://prove2.me/theorems/4347596f-a8b6-5c66-bf17-b0cbdc7cec0f
-- title:
--   The degree of the Kummer class on a geometric fibre
-- statement:
--   `projectiveLineFibreDegree`: the degree of the restriction of the Kummer class to $\mathbb P^1_\Omega$.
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

/-! # The degree of the Kummer class on a geometric fibre -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.GabberAffine
open WeilConjectures.ProjLine WeilConjectures.HigherDirectImage.Curve


namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in

/-- The degree of the Kummer class on a geometric fibre `ℙ¹_Ω`. -/
def projectiveLineFibreDegree {A Ω : Type} [CommRing A] [Field Ω] [IsAlgClosed Ω]
    (ρ : A →+* Ω) (v : P1 Ω ⟶ P1 A)
    (m : ℕ) [NeZero m] {ζ : A} (hζ : ζ ^ m = 1)
    (hu : ∀ k : ℕ, 0 < k → k < m → IsUnit (ζ ^ k - 1)) (hmΩ : (m : Ω) ≠ 0) :
    Ext (freeSheaf (smallEtaleSiteTopology (P1 Ω)) (topEtale (P1 Ω)))
      ((smallEtalePullback v).obj (constZN (P1 A) m)) 2 ≃+ ZMod m :=
  let G := (smallEtalePullback v).obj (constZN (P1 A) m)
  let ζ' := isPrimitiveRoot_map m hζ hu ρ
  let c := constIso v (ZN.{0} m) ≪≫ constIsoMu (P1.π Ω) m ζ'
  (extPrecompIso (freeSheafTerminalIso _ (termIsTerminal (P1 Ω))).symm G 2).trans
    ((hIso c 2).trans (H2muEquivZMod (P1.π Ω) m hmΩ))

end WeilConjectures.PoincareDuality.TraceFK


