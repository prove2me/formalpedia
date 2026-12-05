-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.refinementRelativeTrace_eq
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T11:02:09.046837+00:00
-- url     : https://prove2.me/submissions/9ed4d7f4-c526-4b01-91ec-7aa3af8e3b90

import Mathlib
import Theorems.hex_2b.hex_18.Thm_WeilConjectures_PoincareDuality_TraceFK_refinementRelativeAmbientCoordinate
import Theorems.hex_9a.hex_6f.Thm_WeilConjectures_PoincareDuality_TraceFK_refinementRelativePushMap_coordinate
import Theorems.hex_ae.hex_48.Thm_WeilConjectures_PoincareDuality_TraceFK_supportedTrace_eq_of_refinement_coordinates

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.refinementRelativeTrace_eq`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.PoincareDuality.TraceFK

variable {U P Q Y : Scheme.{0}} (j : U ⟶ P) (j' : U ⟶ Q)
    [IsOpenImmersion j] [IsOpenImmersion j'] {r : P ⟶ Q}
    (h : IsPullback (𝟙 U) j j' r) (p : Q ⟶ Y) (F : SmallEtaleAbelianSheaf Y)

set_option backward.isDefEq.respectTransparency.types false in

theorem refinementRelativeTrace_coordinate {K : Type} [Field K] [IsAlgClosed K]
    (s : Spec (.of K) ⟶ Y) (t : FibPt (r ≫ p) s) :
    let u : FibPt p s := ⟨t.val ≫ r, (Category.assoc _ _ _).trans t.property⟩
    (Scheme.pointSmallEtale s).sheafFiber.map (refinementRelativePushMap j j' h p F) ≫
      supportedStalkComponent j (r ≫ p) s F t = supportedStalkComponent j' p s F u := by
  intro u
  let G := (shriek j).obj ((smallEtalePullback (j ≫ (r ≫ p))).obj F)
  let G₀ := (shriek j').obj ((smallEtalePullback (j' ≫ p)).obj F)
  let S := (Scheme.pointSmallEtale s).sheafFiber (A := Ab.{1})
  let T := (Scheme.pointSmallEtale t.val).sheafFiber (A := Ab.{1})
  let V := (Scheme.pointSmallEtale u.val).sheafFiber (A := Ab.{1})
  let m := S.map (refinementRelativePushMap j j' h p F)
  let z := stalkMap (r ≫ p) s G t
  let z₀ := stalkMap p s G₀ u
  let a := (sheafFiberPullbackIso r t.val).hom.app G₀
  let e := T.map (refinementRelativePullMap j j' h p F)
  let q := T.map ((forgetSupport j (r ≫ p)).app F)
  let q₀ := V.map ((forgetSupport j' p).app F)
  let c := (componentIso (r ≫ p) s F t).hom
  let c₀ := (componentIso p s F u).hom
  have h₁ : m ≫ z = z₀ ≫ a ≫ e := refinementRelativePushMap_coordinate j j' h p F s t
  have h₂ : a ≫ e ≫ q ≫ c = q₀ ≫ c₀ := refinementRelativeAmbientCoordinate j j' h p s t F
  change m ≫ z ≫ q ≫ c = z₀ ≫ q₀ ≫ c₀
  rw [reassoc_of% h₁]
  exact congrArg (z₀ ≫ ·) h₂

set_option backward.isDefEq.respectTransparency.types false in

/-- The supported trace is invariant under refinement -/
theorem _root_.solution [IsFinite p] [IsFinite r]
    [Flat (j ≫ (r ≫ p))] [LocallyOfFinitePresentation (j ≫ (r ≫ p))]
    [Flat (j' ≫ p)] [LocallyOfFinitePresentation (j' ≫ p)] :
    refinementRelativePushMap j j' h p F ≫ (supportedTrace j (r ≫ p)).app F =
      (supportedTrace j' p).app F := by
  have hj : j ≫ r = j' := h.w.symm.trans (Category.id_comp j')
  have ha : j ≫ (r ≫ p) = j' ≫ p :=
    (Category.assoc j r p).symm.trans (congrArg (· ≫ p) hj)
  apply supportedTrace_eq_of_refinement_coordinates j (r ≫ p) j' p rfl ha F
  intro x t
  let s := algPt Y x
  let w := refinementModelPoint j (r ≫ p) rfl s t
  let v : FibPt p s := ⟨w.val ≫ r, (Category.assoc _ _ _).trans w.property⟩
  let v' := refinementModelPoint j' p ha s t
  have hv : v = v' :=
    Subtype.ext ((Category.assoc t.val j r).trans (congrArg (t.val ≫ ·) hj))
  have hc := refinementRelativeTrace_coordinate j j' h p F s w
  change (Scheme.pointSmallEtale s).sheafFiber.map (refinementRelativePushMap j j' h p F) ≫
    supportedStalkComponent j (r ≫ p) s F w = supportedStalkComponent j' p s F v at hc
  exact hc.trans (congrArg (supportedStalkComponent j' p s F) hv)

end WeilConjectures.PoincareDuality.TraceFK
end

end
