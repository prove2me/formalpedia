-- Prove2me | Definitions.hex_73.hex_62.Def_WeilConjectures_Etale_TraceFlatChangeHeavy
-- name    : WeilConjectures_Etale_TraceFlatChangeHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:11:51.277221+00:00
-- url     : https://prove2.me/theorems/73629c57-7806-5038-852e-654f2a160cdc
-- title:
--   Fibre weights are invariant under open fibre maps and base change
-- statement:
--   For finite $f:X\to Y$, $g:X'\to Y'$ and geometric points $s$, $r$ with the same algebraically closed field: an open immersion of geometric fibres over $\operatorname{Spec}K$ matching two fibre points preserves their weights (`fibreWeight_eq_of_open_fibreMap`), and weights are invariant under base change along a cartesian square (`fibreWeight_baseChange`).
--
--   This is a heavy companion: it holds these statements, which the module's light part leaves aside.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 6.2.4 and Proposition 6.2.5: trace for a weighted quasi-finite separated morphism; for $f$ finite with weights summing to $n$ over every geometric point, $F\to f_*f^*F\to F$ is multiplication by $n$, p. 272 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_4a.hex_db.Thm_WeilConjectures_Etale_TraceFlat_exists_singleton_fibre_open
import Definitions.hex_71.hex_04.Def_WeilConjectures_Etale_TraceFlatIntrinsicHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Fibre weights are invariant under open fibre maps and base change -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale.TraceFlat

variable {X Y X' Y' : Scheme.{0}} (f : X ⟶ Y) (g : X' ⟶ Y')
  [IsFinite f] [IsFinite g] {K : Type} [Field K] [IsAlgClosed K]
  (s : Spec (.of K) ⟶ Y) (r : Spec (.of K) ⟶ Y')

theorem fibreWeight_eq_of_open_fibreMap (j : pullback r g ⟶ pullback s f)
    [IsOpenImmersion j] (hj : j ≫ pullback.fst s f = pullback.fst r g)
    (t : FibPt f s) (u : FibPt g r)
    (h : geometricLift g r u ≫ j = geometricLift f s t) :
    fibreWeight g r u = fibreWeight f s t := by
  obtain ⟨P, i, hi, hrange⟩ := WeilConjectures.Etale.TraceFlat.exists_singleton_fibre_open g r u
  let : IsOpenImmersion i := hi
  have hrange' : Set.range (i ≫ j) = {geometricLift f s t default} := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, hrange, Set.image_singleton]
    exact congrArg (fun k : Spec (.of K) ⟶ pullback s f ↦
      ({k default} : Set ↥(pullback s f))) h
  rw [fibreWeight_eq_singleton_rank g r i u hrange,
    fibreWeight_eq_singleton_rank f s (i ≫ j) t hrange', Category.assoc, hj]

theorem fibreWeight_baseChange {i : X' ⟶ X} {v : Y' ⟶ Y}
    (h : IsPullback i g f v) (t : FibPt g r) :
    fibreWeight g r t = fibreWeight f (r ≫ v) (fibPtEquiv h r t) := by
  let e := (((IsPullback.of_hasPullback r g).flip.paste_horiz h).flip).isoPullback
  have hfst : e.hom ≫ pullback.fst (r ≫ v) f = pullback.fst r g :=
    IsPullback.isoPullback_hom_fst _
  have hsnd : e.hom ≫ pullback.snd (r ≫ v) f = pullback.snd r g ≫ i :=
    IsPullback.isoPullback_hom_snd _
  apply fibreWeight_eq_of_open_fibreMap f g (r ≫ v) r e.hom hfst _ t
  apply pullback.hom_ext
  · simp only [Category.assoc, hfst, geometricLift, pullback.lift_fst]
  · rw [Category.assoc, hsnd, ← Category.assoc, geometricLift_snd, geometricLift_snd]
    rfl

end WeilConjectures.Etale.TraceFlat


