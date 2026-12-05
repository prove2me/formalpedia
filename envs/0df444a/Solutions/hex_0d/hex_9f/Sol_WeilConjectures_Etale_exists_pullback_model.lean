-- Prove2me | solution 1 for WeilConjectures.Etale.exists_pullback_model
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T07:56:55.544336+00:00
-- url     : https://prove2.me/submissions/f47b8330-628d-436c-adf1-e40c933c81b1

import Mathlib
import Definitions.hex_4b.hex_d8.Def_WeilConjectures_PoincareDuality_TraceFKQfTrace
import Definitions.hex_d2.hex_93.Def_WeilConjectures_TraceFormula_GlueFibrationRf

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_pullback_model`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

/-- Models pull back along cartesian squares -/
theorem _root_.solution (k : Type) [Field k] {X Y X' Y' : Scheme.{0}} {u : X ⟶ Y} {u' : X' ⟶ Y'}
    {vX : X' ⟶ X} {vY : Y' ⟶ Y} (hX : IsPullback vX u' u vY) (a : Model u) (w : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType (vY ≫ w)] (ha : LocallyProjective k a.p) :
    ∃ (a' : Model u') (vPa : a'.P ⟶ a.P), IsPullback vX a'.j a.j vPa ∧ IsPullback vPa a'.p a.p vY ∧
      LocallyProjective k a'.p ∧ (IsFinite a.p → IsFinite a'.p) := by
  have hP : IsPullback (pullback.snd vY a.p) (pullback.fst vY a.p) a.p vY := (IsPullback.of_hasPullback vY a.p).flip
  let j' : X' ⟶ pullback vY a.p := pullback.lift u' (vX ≫ a.j)
    (by rw [Category.assoc, a.fac, hX.w])
  have hj₁ : j' ≫ pullback.fst vY a.p = u' := pullback.lift_fst _ _ _
  have hj₂ : j' ≫ pullback.snd vY a.p = vX ≫ a.j := pullback.lift_snd _ _ _
  have hbig : IsPullback vX (j' ≫ pullback.fst vY a.p) (a.j ≫ a.p) vY := by rw [hj₁, a.fac]; exact hX
  have hJ : IsPullback vX j' a.j (pullback.snd vY a.p) := IsPullback.of_bot hbig hj₂.symm hP
  haveI : IsOpenImmersion j' := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hJ inferInstance
  have : IsProper (pullback.fst vY a.p) := MorphismProperty.of_isPullback (P := @IsProper) hP inferInstance
  refine ⟨⟨pullback vY a.p, j', pullback.fst vY a.p, hj₁⟩, pullback.snd vY a.p, hJ, hP,
    WeilConjectures.TraceFormula.Glue.locallyProjective_pullback_fst vY a.p w ha, fun hf => ?_⟩
  exact MorphismProperty.of_isPullback (P := @IsFinite) hP hf

end WeilConjectures.Etale
end

end
