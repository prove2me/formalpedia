-- Prove2me | Definitions.hex_36.hex_38.Def_WeilConjectures_Etale_O4e8e0
-- name    : WeilConjectures_Etale_O4e8e0
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:21:57.977773+00:00
-- url     : https://prove2.me/theorems/363853ba-2776-5701-91e0-658bd9f3c2ad
-- title:
--   Degree-zero readings of higher direct images and of pushed resolutions
-- statement:
--   * For $f:P\to S$ and an injective resolution $R$ of $F$, `o4e8e0 f R` is the isomorphism $R^0f_*F\cong H^0(f_*R)$.\n* In a general setting (a continuous functor of sites $\Phi$ and an injective resolution $R$ of a sheaf $G$), a degree-zero cocycle $c$ from the free sheaf on $\Phi(U)$ to $R^0$ gives a class `o4e8class0 c hc` in $H^0$ of the pushed complex at $U$; `o4e8_trFree_comp_d0` records that its transfer is still a cocycle.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.20.2 (tag 05TI), p. 71 (right derived functors computed on injective resolutions). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_19.hex_fa.Def_WeilConjectures_PoincareDuality_TraceFKHigherDirectImageRightDerivedNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Degree-zero readings of higher direct images and of pushed resolutions -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

universe u

/-- The isomorphism `R⁰ f_* F ≅ H⁰(f_* R)` for an injective resolution `R` of `F`. -/
def o4e8e0 {P S : Scheme.{0}} (f : P ⟶ S) {F : SmallEtaleAbelianSheaf P} (R : InjectiveResolution F) :
    (higherDirectImage f 0).obj F ≅
      (((smallEtalePushforward f).mapHomologicalComplex _).obj R.cocomplex).homology 0 :=
  (higherDirectImageRightDerivedNatIso f 0).app F ≪≫ R.isoRightDerivedObj (smallEtalePushforward f) 0

section Generic

variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C} [HasSheafify J Ab.{u + 1}]
  {C' : Type (u + 1)} [Category.{u} C'] (J' : GrothendieckTopology C')
  [HasSheafify J' Ab.{u + 1}] (Φ : C' ⥤ C) [Φ.IsContinuous J' J]
  {G : Sheaf J Ab.{u + 1}} (R : InjectiveResolution G)

/-- The transfer of a degree-zero cocycle is a cocycle of the pushed complex. -/
theorem o4e8_trFree_comp_d0 {U : C'} {c : freeSheaf J (Φ.obj U) ⟶ R.cocomplex.X 0}
    (hc : c ≫ R.cocomplex.d 0 1 = 0) :
    trFree J' Φ U _ c ≫ (pushCx J' Φ R).d 0 1 = 0 := by
  change trFree J' Φ U _ c ≫ (Φ.sheafPushforwardContinuous Ab.{u + 1} J' J).map (R.cocomplex.d 0 1) = 0
  rw [← trFree_comp, hc, trFree_zero]

/-- The class in `H⁰` of the pushed complex at `U` defined by a degree-zero cocycle. -/
def o4e8class0 {U : C'} (c : freeSheaf J (Φ.obj U) ⟶ R.cocomplex.X 0)
    (hc : c ≫ R.cocomplex.d 0 1 = 0) :
    ToType (((pushCx J' Φ R).homology 0).obj.obj (op U)) :=
  homFreeSheafEquiv J' U _ ((pushCx J' Φ R).liftCycles (trFree J' Φ U _ c) 1 (by simp)
    (o4e8_trFree_comp_d0 J' Φ R hc) ≫ (pushCx J' Φ R).homologyπ 0)

end Generic

end WeilConjectures.Etale


