-- Prove2me | Definitions.hex_72.hex_09.Def_WeilConjectures_PoincareDuality_TraceFKRefinementTraceCoordinates
-- name    : WeilConjectures_PoincareDuality_TraceFKRefinementTraceCoordinates
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T02:11:43.396901+00:00
-- url     : https://prove2.me/theorems/7209043a-e364-5c4c-a02e-5d4779f04391
-- title:
--   Fibre points in the open part
-- statement:
--   Points of the fibre of $a=j\circ p$ correspond to points of the fibre of $p$ lying in the image of $j$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8e.hex_ff.Def_WeilConjectures_PoincareDuality_TraceFKRefinementWeight

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Fibre points in the open part -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.PoincareDuality.TraceFK

variable {U P Y : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y)
  {a : U ⟶ Y} (ha : a = j ≫ p) [IsOpenImmersion j]
  {K : Type} [Field K] (s : Spec (.of K) ⟶ Y)

/-- A point of the fibre of `a`, as a point of the fibre of `p` in the image of `j`. -/
private def activeFibrePoint (t : FibPt a s) :
    {w : FibPt p s // w.val default ∈ Set.range j} :=
  ⟨refinementModelPoint j p ha s t, ⟨t.val default, rfl⟩⟩

set_option backward.isDefEq.respectTransparency.types false in
private theorem activeFibrePoint_bijective : Function.Bijective (activeFibrePoint j p ha s) := by
  constructor
  · intro t w h
    apply Subtype.ext
    exact (cancel_mono j).mp (congrArg (fun z ↦ z.val.val) h)
  · intro w
    have hsub : Set.range w.val.val ⊆ Set.range j := by
      rintro _ ⟨x, rfl⟩
      rw [Subsingleton.elim x default]
      exact w.property
    let t := IsOpenImmersion.lift j w.val.val hsub
    have ht : t ≫ j = w.val.val := IsOpenImmersion.lift_fac _ _ _
    have hs : t ≫ a = s := by
      rw [ha, ← Category.assoc, ht]
      exact w.val.property
    exact ⟨⟨t, hs⟩, Subtype.ext (Subtype.ext ht)⟩

/-- Points of the fibre of `a` are the points of the fibre of `p` in the image of `j`. -/
private def activeFibreEquiv : FibPt a s ≃ {w : FibPt p s // w.val default ∈ Set.range j} :=
  Equiv.ofBijective (activeFibrePoint j p ha s) (activeFibrePoint_bijective j p ha s)

variable [IsAlgClosed K] [IsFinite p] (F : SmallEtaleAbelianSheaf Y)

end WeilConjectures.PoincareDuality.TraceFK


