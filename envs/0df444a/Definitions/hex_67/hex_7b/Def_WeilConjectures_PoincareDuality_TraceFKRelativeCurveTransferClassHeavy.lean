-- Prove2me | Definitions.hex_67.hex_7b.Def_WeilConjectures_PoincareDuality_TraceFKRelativeCurveTransferClassHeavy
-- name    : WeilConjectures_PoincareDuality_TraceFKRelativeCurveTransferClassHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T07:24:52.752642+00:00
-- url     : https://prove2.me/theorems/677b9c34-b7a8-5c79-bf49-7f7486beeb93
-- title:
--   Transfer classes of a relative curve
-- statement:
--   `relativeCurveTransferClass z`: the transfer to $\mathbb P^1_\Omega$ of a class $z\in H^2(j_!\mathbb Z/m)$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy
import Definitions.hex_c2.hex_41.Def_WeilConjectures_Etale_TraceFlatSupportTraceHeavy
import Definitions.hex_62.hex_22.Def_WeilConjectures_PoincareDuality_TraceFKRelativeCurveTransferClass

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Transfer classes of a relative curve -/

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

variable {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
  (p : P ⟶ (P1 Ω)) [IsFinite p] [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]

/-- The transfer to `ℙ¹_Ω` of a compactly supported class. -/
def relativeCurveTransferClass (z : ((shriek j).obj (constZN U m)).H 2) :
    Ext (freeSheaf (smallEtaleSiteTopology (P1 Ω)) (topEtale (P1 Ω))) (Functor.obj (smallEtalePullback v) (constZN (P1 A) m)) 2 := by
  let B := ZN.{0} m
  let F := (shriek j).obj ((smallEtalePullback (j ≫ p)).obj (const (P1 Ω) B))
  let a := (shriek j).map (constIso (j ≫ p) B).inv
  let t := Sheaf.H.map ((supportedTrace j p).app (const (P1 Ω) B)) 2
    ((HFiniteEquiv p F 2).symm (Sheaf.H.map a 2 z))
  exact projectiveFibreClass v m t

end

end WeilConjectures.PoincareDuality.TraceFK


