-- Prove2me | Definitions.hex_f2.hex_d6.Def_WeilConjectures_Etale_TraceFlatWeightedStalk
-- name    : WeilConjectures_Etale_TraceFlatWeightedStalk
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T06:57:11.678883+00:00
-- url     : https://prove2.me/theorems/f2d6158c-32df-55ec-8a36-4a4051926da3
-- title:
--   Stalk components and the weighted stalk trace of $f_*f^{*}F$
-- statement:
--   For $f:X\to Y$ and a geometric point $s$ of $Y$ with algebraically closed field:
--   - `componentIso f s F t`: the stalk of $f^{*}F$ at a fibre point $t$ is $F_s$.
--   - `traceComponent f s F t`: the component at $t$ of the stalk of $f_*f^{*}F$, with values in $F_s$; the stalk of the unit followed by a component is the identity.
--   - `weightedStalkTrace f s F w`: $\sum_tw(t)\,$`traceComponent`, for $f$ finite.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 6.2.4 and Proposition 6.2.5: trace for a weighted quasi-finite separated morphism; for $f$ finite with weights summing to $n$ over every geometric point, $F\to f_*f^*F\to F$ is multiplication by $n$, p. 272 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_97.hex_8b.Def_WeilConjectures_Etale_StalkPullbackUnit
import Definitions.hex_39.hex_63.Def_WeilConjectures_Etale_FinitePushforwardStalkHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stalk components and the weighted stalk trace of $f_*f^{*}F$ -/

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
  {K : Type u} [Field K] [IsAlgClosed K]

set_option backward.isDefEq.respectTransparency.types false in
theorem unit_stalkMap (t : Spec (.of K) ⟶ X) (F : SmallEtaleAbelianSheaf Y) :
    (Scheme.pointSmallEtale (t ≫ f)).sheafFiber.map
        ((smallEtalePullbackPushforwardAdjunction f).unit.app F) ≫
      stalkMap f (t ≫ f) ((smallEtalePullback f).obj F) ⟨t, rfl⟩ =
    (sheafFiberPullbackIso f t).hom.app F := by
  apply (Scheme.pointSmallEtale (t ≫ f)).presheafFiber_hom_ext
  intro V x
  let pt := Scheme.pointSmallEtale (t ≫ f)
  let G := (smallEtalePullback f).obj F
  let η := (smallEtalePullbackPushforwardAdjunction f).unit.app F
  let a : FibPt f (t ≫ f) := ⟨t, rfl⟩
  let m := stalkMap f (t ≫ f) G a
  have h₁ := pt.toPresheafFiber_naturality_assoc η.hom V x m
  have h₂ := toPresheafFiber_stalkMap f (t ≫ f) G a V x
  have h₃ := toPresheafFiber_sheafFiberPullbackIso_hom f t F V x
  exact h₁.trans ((congrArg (fun k ↦ η.hom.app (Opposite.op V) ≫ k) h₂).trans h₃.symm)

variable (s : Spec (.of K) ⟶ Y)

/-- The stalk of `f^* F` at a fibre point identified with the stalk of `F`. -/
def componentIso (F : SmallEtaleAbelianSheaf Y) (t : FibPt f s) :
    (Scheme.pointSmallEtale t.val).sheafFiber.obj ((smallEtalePullback f).obj F) ≅
      (Scheme.pointSmallEtale s).sheafFiber.obj F := by
  rcases t with ⟨t, ht⟩
  subst s
  exact ((sheafFiberPullbackIso f t).app F).symm

/-- The component at a fibre point of the stalk of `f_* f^* F`. -/
def traceComponent (F : SmallEtaleAbelianSheaf Y) (t : FibPt f s) :
    (Scheme.pointSmallEtale s).sheafFiber.obj
      ((smallEtalePushforward f).obj ((smallEtalePullback f).obj F)) ⟶
    (Scheme.pointSmallEtale s).sheafFiber.obj F :=
  stalkMap f s ((smallEtalePullback f).obj F) t ≫ (componentIso f s F t).hom

variable [IsFinite f]

/-- The weighted sum of the components of the stalk of `f_* f^* F`. -/
def weightedStalkTrace (F : SmallEtaleAbelianSheaf Y) (w : FibPt f s → ℕ) :
    (Scheme.pointSmallEtale s).sheafFiber.obj
      ((smallEtalePushforward f).obj ((smallEtalePullback f).obj F)) ⟶
    (Scheme.pointSmallEtale s).sheafFiber.obj F := by
  letI : Finite (FibPt f s) := fibPt_finite
  exact ∑ᶠ t, w t • traceComponent f s F t

end WeilConjectures.Etale.TraceFlat


