-- Prove2me | Definitions.hex_ee.hex_33.Def_WeilConjectures_Etale_TraceFlatPieceHeavy1
-- name    : WeilConjectures_Etale_TraceFlatPieceHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:21:08.968102+00:00
-- url     : https://prove2.me/theorems/ee330a63-32c1-504a-8716-473a21c9e679
-- title:
--   Fibre weights are local on the source
-- statement:
--   For an open immersion $i:P\to X$ with $f$ and $f\circ i$ finite, the weight of a fibre point of $f\circ i$ equals the weight of the corresponding fibre point of $f$ (`fibreWeight_piece`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 6.2.4 and Proposition 6.2.5: trace for a weighted quasi-finite separated morphism; for $f$ finite with weights summing to $n$ over every geometric point, $F\to f_*f^*F\to F$ is multiplication by $n$, p. 272 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_73.hex_62.Def_WeilConjectures_Etale_TraceFlatChangeHeavy
import Definitions.hex_97.hex_2c.Def_WeilConjectures_Etale_TraceFlatPiece

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Fibre weights are local on the source -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale.TraceFlat

variable {P X Y : Scheme.{0}} (f : X ⟶ Y)
  {K : Type} [Field K] (s : Spec (.of K) ⟶ Y) (i : P ⟶ X)

variable [IsFinite f] [IsFinite (i ≫ f)] [IsAlgClosed K] [IsOpenImmersion i]

theorem fibreWeight_piece (t : FibPt (i ≫ f) s) :
    fibreWeight (i ≫ f) s t = fibreWeight f s (piecePoint f s i t) := by
  let j : pullback s (i ≫ f) ⟶ pullback s f :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ i)
      (pullback.condition.trans (Category.assoc _ _ _).symm)
  have hj₁ : j ≫ pullback.fst s f = pullback.fst s (i ≫ f) :=
    pullback.lift_fst _ _ _
  have hj₂ : j ≫ pullback.snd s f = pullback.snd s (i ≫ f) ≫ i :=
    pullback.lift_snd _ _ _
  have outer : IsPullback (j ≫ pullback.fst s f) (pullback.snd s (i ≫ f)) s (i ≫ f) :=
    hj₁.symm ▸ IsPullback.of_hasPullback s (i ≫ f)
  have inner : IsPullback j (pullback.snd s (i ≫ f)) (pullback.snd s f) i :=
    outer.of_right hj₂ (IsPullback.of_hasPullback s f)
  let : IsOpenImmersion j := MorphismProperty.of_isPullback inner.flip inferInstance
  apply fibreWeight_eq_of_open_fibreMap f (i ≫ f) s s j hj₁ _ t
  apply pullback.hom_ext
  · simp only [Category.assoc, hj₁, geometricLift, pullback.lift_fst]
  · rw [Category.assoc, hj₂, ← Category.assoc, geometricLift_snd, geometricLift_snd]
    rfl

end WeilConjectures.Etale.TraceFlat


