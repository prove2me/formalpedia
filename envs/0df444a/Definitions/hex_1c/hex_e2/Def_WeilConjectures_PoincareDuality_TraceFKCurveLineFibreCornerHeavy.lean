-- Prove2me | Definitions.hex_1c.hex_e2.Def_WeilConjectures_PoincareDuality_TraceFKCurveLineFibreCornerHeavy
-- name    : WeilConjectures_PoincareDuality_TraceFKCurveLineFibreCornerHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T16:00:05.504293+00:00
-- url     : https://prove2.me/theorems/1ce292b4-5bd1-5239-9692-9ee5d0b0377f
-- title:
--   Global sections of a finite curve to a stalk of the affine line
-- statement:
--   `curveGlobalFiniteCornerToAffineStalk`: the comparison map from global cohomology of a finite curve over $A$ to the stalk at an algebraically closed point.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_62.hex_22.Def_WeilConjectures_PoincareDuality_TraceFKRelativeCurveTransferClass
import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy
import Definitions.hex_ab.hex_08.Def_WeilConjectures_PoincareDuality_TraceFKAffineLineHigherHeavy
import Definitions.hex_a4.hex_9e.Def_WeilConjectures_PoincareDuality_TraceFKQfTraceConstZeroReadbackHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Global sections of a finite curve to a stalk of the affine line -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.Etale.TraceFlat WeilConjectures.Etale.GabberAffine
open WeilConjectures.HigherDirectImage.Sp (tP)
open WeilConjectures.HigherDirectImage.Curve

namespace WeilConjectures.PoincareDuality.TraceFK

/-- The comparison from global cohomology of a finite curve to a geometric stalk. -/
def curveGlobalFiniteCornerToAffineStalk
    {A Ω : Type} [CommRing A] [Field Ω] [IsAlgClosed Ω] (ρ : A →+* Ω)
    (m : ℕ) [NeZero m] {U P : Scheme.{0}}
    (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ P1 A) [IsFinite p]
    [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
    (z : ((shriek j).obj (constZN U m)).H 2) :
    ToType ((Scheme.pointSmallEtale
      (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))).sheafFiber.obj
        ((RfShriek.higher (P1.ιU A) (P1.π A) 2).obj
          (constZN (Spec (.of (Polynomial A))) m))) :=
  let Ψ := Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))
  let G := constZN (P1 A) m
  let R := (higherDirectImage (P1.π A) 2).obj G
  let t := Sheaf.H.map (openFiniteConstTrace j p (ZN.{0} m)) 2
    ((HFiniteEquiv p ((shriek j).obj (constZN U m)) 2).symm z)
  let x := extPrecompIso (freeSheafTerminalIso _ (termIsTerminal (P1 A))) G 2 t
  Ψ.sheafFiber.map ((affineLineHigherExcision A).inv.app (ZN.{0} m))
    (Ψ.toPresheafFiber (topEtale _) (tP _) R.obj (higherGlobalSection (P1.π A) 2 x))

end WeilConjectures.PoincareDuality.TraceFK


