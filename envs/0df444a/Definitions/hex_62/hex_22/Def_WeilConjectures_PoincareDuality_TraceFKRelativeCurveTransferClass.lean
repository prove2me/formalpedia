-- Prove2me | Definitions.hex_62.hex_22.Def_WeilConjectures_PoincareDuality_TraceFKRelativeCurveTransferClass
-- name    : WeilConjectures_PoincareDuality_TraceFKRelativeCurveTransferClass
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T07:23:05.08589+00:00
-- url     : https://prove2.me/theorems/6222a961-88eb-59ee-b839-eb2ca80afb5c
-- title:
--   Fibre classes of the projective line
-- statement:
--   `projectiveFibreClass t`: a class of $H^2(\mathbb P^1_\Omega,\mathbb Z/m)$ as an Ext class.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d1.hex_40.Def_WeilConjectures_Etale_TraceFlatDegreeZero
import Definitions.hex_8a.hex_83.Def_WeilConjectures_PoincareDuality_TraceFKHigherGlobalSectionCoefficient
import Definitions.hex_d5.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineKummerIso
import Definitions.hex_8c.hex_d8.Def_WeilConjectures_PoincareDuality_TraceFKRefinementNormalizedIndependence
import Definitions.hex_f3.hex_7f.Def_WeilConjectures_PoincareDuality_TraceFKRefinementRelativeIso
import Definitions.hex_8e.hex_ff.Def_WeilConjectures_PoincareDuality_TraceFKRefinementWeight

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Fibre classes of the projective line -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.ProjLine WeilConjectures.HigherDirectImage.Curve

namespace WeilConjectures.PoincareDuality.TraceFK

section

variable {A Ω : Type} [CommRing A] [Field Ω] [IsAlgClosed Ω]
  (ρ : A →+* Ω) (v : P1 Ω ⟶ P1 A) (m : ℕ) [NeZero m]
  {ζ : A} (hζ : ζ ^ m = 1)
  (hu : ∀ k : ℕ, 0 < k → k < m → IsUnit (ζ ^ k - 1))
  (hmΩ : (m : Ω) ≠ 0)

/-- A class of `H²(ℙ¹_Ω, ℤ/m)` as an Ext class. -/
def projectiveFibreClass (t : (constZN (P1 Ω) m).H 2) :
    Ext (freeSheaf (smallEtaleSiteTopology (P1 Ω)) (topEtale (P1 Ω))) (Functor.obj (smallEtalePullback v) (constZN (P1 A) m)) 2 :=
  (extPrecompIso (freeSheafTerminalIso _ (termIsTerminal (P1 Ω))).symm (Functor.obj (smallEtalePullback v) (constZN (P1 A) m)) 2).symm
    (Sheaf.H.map (constIso v (ZN.{0} m)).inv 2 t)

variable {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
  (p : P ⟶ (P1 Ω)) [IsFinite p] [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]

end

end WeilConjectures.PoincareDuality.TraceFK


