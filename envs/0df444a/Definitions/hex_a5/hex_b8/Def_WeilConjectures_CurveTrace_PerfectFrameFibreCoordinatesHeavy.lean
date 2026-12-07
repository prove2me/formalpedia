-- Prove2me | Definitions.hex_a5.hex_b8.Def_WeilConjectures_CurveTrace_PerfectFrameFibreCoordinatesHeavy
-- name    : WeilConjectures_CurveTrace_PerfectFrameFibreCoordinatesHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:09:19.219438+00:00
-- url     : https://prove2.me/theorems/a5b80f10-389e-58ae-9380-e54ae0dedfe6
-- title:
--   Coordinates on stalks of the regular sheaf
-- statement:
--   `coordinates R s t A`: the stalk at $s$ of $\pi_*\underline A$ is the group of functions $\operatorname{Aut}M\to A$, with the deck action becoming right translation. This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter The Trace Formula (chapter PDF compiled 2026-07-14), Theorem 16.1 (tag 03UG), proof, Steps 3 to 7: Galois covering trivializing a finite locally constant sheaf, modules over $\Lambda[G]$ and perfect complexes, p. 20. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_9e.hex_ee.Def_WeilConjectures_CurveTrace_PerfectRegularFibresHeavy
import Definitions.hex_54.hex_9a.Def_WeilConjectures_CurveTrace_PerfectFrameFibreCoordinates

attribute [local instance] WeilConjectures.CurveTrace.FrameFibre.perfectFrameFibreCoordinatesIsFinite

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Coordinates on stalks of the regular sheaf -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.TraceFormula.Finiteness
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.FrameFibre

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} {L : SmallEtaleAbelianSheaf X}
  {M : Type} [AddCommGroup M] [Finite M] (R : FiniteFrameCover L M)

variable {Ω : Type} [Field Ω] (s : Spec (.of Ω) ⟶ X) (t : FibPt R.P.hom s)

variable [IsAlgClosed Ω] (A : Ab.{1})

/-- The stalk of the regular sheaf as functions on the automorphism group. -/
def coordinates : ((Scheme.pointSmallEtale s).sheafFiber (A := Ab.{1})).obj
    (GaloisPush.regularSheaf R.P A) ≃+ (FrameCover.Group M → A) :=
  (GaloisPush.regularFibreEquiv R.P s A).trans (reindex R s t A)

theorem coordinates_action (g h : FrameCover.Group M)
    (a : ((Scheme.pointSmallEtale s).sheafFiber (A := Ab.{1})).obj
      (GaloisPush.regularSheaf R.P A)) :
    coordinates R s t A
      ((Scheme.pointSmallEtale s).sheafFiber.map
        (GaloisPush.action R.P A ((FrameCover.deckGroupHom R.toRelRepr) g)) a) h =
      coordinates R s t A a (h * g) := by
  change GaloisPush.regularFibreEquiv R.P s A
      ((Scheme.pointSmallEtale s).sheafFiber.map
        (GaloisPush.action R.P A (MulOpposite.op (FrameCover.deckIso R.toRelRepr g.toAdd))) a)
      (pointEquiv R s t h) = _
  rw [GaloisPush.regularFibreEquiv_action, pointEquiv_post]
  rfl

end WeilConjectures.CurveTrace.FrameFibre


