-- Prove2me | Definitions.hex_e6.hex_71.Def_WeilConjectures_PoincareDuality_TraceFKHigherGlobalSectionGerm
-- name    : WeilConjectures_PoincareDuality_TraceFKHigherGlobalSectionGerm
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:34:04.820124+00:00
-- url     : https://prove2.me/theorems/e671b2a5-2a29-50fe-9c24-1d8a22861960
-- title:
--   Germs of global classes under base change
-- statement:
--   Germs of the global classes of higher direct images are compatible with base change.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_eb.hex_92.Def_WeilConjectures_PoincareDuality_TraceFKHigherGlobalSectionBaseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Germs of global classes under base change -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.GabberAffine
open WeilConjectures.HigherDirectImage.Sp (tP)
open WeilConjectures.HigherDirectImage.Curve (bcTopIsTerminal)

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in

theorem higherDirectImage_globalGerm {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X}
    {f' : Y' ⟶ X'} {g' : Y' ⟶ Y} (h : IsPullback g' f' f g)
    [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f'] [QuasiSeparated f']
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (p : Spec (.of Ω) ⟶ X')
    (q : ℕ) (F : SmallEtaleAbelianSheaf Y) (z : ((higherDirectImage f q).obj F).obj.obj (op (topEtale X))) :
    let R := (higherDirectImage f q).obj F
    let R' := (higherDirectImage f' q).obj ((smallEtalePullback g').obj F)
    let Φ := Scheme.pointSmallEtale p
    Φ.sheafFiber.map (higherDirectImageBaseChange h q F)
      ((sheafFiberPullbackIso g p).hom.app R
        ((Scheme.pointSmallEtale (p ≫ g)).toPresheafFiber (topEtale X) (tP (p ≫ g)) R.obj z)) =
    Φ.toPresheafFiber (topEtale X') (tP p) R'.obj
      (R'.obj.map (tZ g).op ((higherDirectImageToPush h q F).hom.app (op (topEtale X)) z)) := by
  let T := topEtale X
  let Φ := Scheme.pointSmallEtale p
  let R := (higherDirectImage f q).obj F
  let R' := (higherDirectImage f' q).obj ((smallEtalePullback g').obj F)
  let y := ((smallEtalePullbackPushforwardAdjunction g).unit.app R).hom.app (op T) z
  let V := (smallEtaleBaseChange g).obj T
  let v := fiberCompEquiv g p T (tP (p ≫ g))
  have h₁ := ConcreteCategory.congr_hom
    (toPresheafFiber_sheafFiberPullbackIso_hom g p R T (tP (p ≫ g))) z
  have h₂ := Φ.toPresheafFiber_naturality_apply (higherDirectImageBaseChange h q F).hom V v y
  have h₃ := ShStalk.baseChange_unit h q F T z
  have h₄ : Φ.fiber.map (tZ g) (tP p) = v := by
    let := Φ.uniqueFiberObj V (bcTopIsTerminal g)
    exact Subsingleton.elim _ _
  have h₅ := Φ.toPresheafFiber_w_apply (tZ g) (tP p) R'.obj
    ((higherDirectImageToPush h q F).hom.app (op T) z)
  have h₁' : (sheafFiberPullbackIso g p).hom.app R
      ((Scheme.pointSmallEtale (p ≫ g)).toPresheafFiber T (tP (p ≫ g)) R.obj z) =
        Φ.toPresheafFiber V v ((smallEtalePullback g).obj R).obj y :=
    h₁.trans (ConcreteCategory.comp_apply _ _ _)
  have h₃' := congrArg (fun w ↦ Φ.toPresheafFiber V v R'.obj w) h₃
  rw [h₄] at h₅
  exact (congrArg (fun w ↦ Φ.sheafFiber.map (higherDirectImageBaseChange h q F) w) h₁').trans
    (h₂.trans (h₃'.trans h₅.symm))

end WeilConjectures.PoincareDuality.TraceFK


