-- Prove2me | solution 1 for WeilConjectures.Homological.mateEquiv_cube
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:33:09.965154+00:00
-- url     : https://prove2.me/submissions/fea6c145-4aeb-4748-81ba-7ab7659f478b

import Mathlib
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.mateEquiv_cube`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory

namespace WeilConjectures.Homological

section MateCube

open TwoSquare

variable {CY CV CX CP CY' CV' CX' CP' : Type*} [Category* CY] [Category* CV] [Category* CX]
  [Category* CP] [Category* CY'] [Category* CV'] [Category* CX'] [Category* CP']
  {ρV : CY ⥤ CV} {RjV : CV ⥤ CY} {ρP : CX ⥤ CP} {RjP : CP ⥤ CX}
  {ρV' : CY' ⥤ CV'} {RjV' : CV' ⥤ CY'} {ρP' : CX' ⥤ CP'} {RjP' : CP' ⥤ CX'}
  {Lv : CY ⥤ CY'} {Rv : CY' ⥤ CY} {LvV : CV ⥤ CV'} {RvV : CV' ⥤ CV}
  {LvX : CX ⥤ CX'} {RvX : CX' ⥤ CX} {LvP : CP ⥤ CP'} {RvP : CP' ⥤ CP}
  {Gg : CX ⥤ CY} {Hr : CP ⥤ CV} {Gg' : CX' ⥤ CY'} {Hr' : CP' ⥤ CV'}
  (aV : ρV ⊣ RjV) (aP : ρP ⊣ RjP) (aV' : ρV' ⊣ RjV') (aP' : ρP' ⊣ RjP')
  (bv : Lv ⊣ Rv) (bV : LvV ⊣ RvV) (bX : LvX ⊣ RvX) (bP : LvP ⊣ RvP)

/-- Mates and pastings of the faces of a cube -/
theorem _root_.solution (eH : TwoSquare RjP Hr Gg RjV) (eH' : TwoSquare RjP' Hr' Gg' RjV')
    (eG : TwoSquare RvX Gg' Gg Rv) (eR : TwoSquare RvP Hr' Hr RvV)
    (cV : RjV' ⋙ Rv ⟶ RvV ⋙ RjV) (cP : RjP' ⋙ RvX ⟶ RvP ⋙ RjP)
    (κV : ρV ⋙ LvV ⟶ Lv ⋙ ρV') (κP : ρP ⋙ LvP ⟶ LvX ⋙ ρP')
    (hκV : conjugateEquiv (bv.comp aV') (aV.comp bV) κV = cV)
    (hκP : conjugateEquiv (bX.comp aP') (aP.comp bP) κP = cP)
    (h : (eH' ≫ₕ eG).whiskerBottom cV = (eR ≫ₕ eH).whiskerTop cP) :
    (((mateEquiv bX bv).symm eG) ≫ᵥ ((mateEquiv aP' aV').symm eH')).whiskerRight κV =
      (((mateEquiv aP aV).symm eH) ≫ᵥ ((mateEquiv bP bV).symm eR)).whiskerLeft κP := by
  apply (mateEquiv (bX.comp aP') (aV.comp bV)).injective
  rw [mateEquiv_conjugateEquiv_vcomp (bX.comp aP') (bv.comp aV') (aV.comp bV),
    conjugateEquiv_mateEquiv_vcomp (bX.comp aP') (aP.comp bP) (aV.comp bV), mateEquiv_hcomp,
    mateEquiv_hcomp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, hκV, hκP]
  exact h

end MateCube

section Pseudofunctor

universe u v w w'

variable {S : Type u}
  [Category.{v} S]
  {D : S → Type w}
  [∀ X, Category.{w'} (D X)]
  {P : ∀ {X Y : S}, (X ⟶ Y) → (D X ⥤ D Y)}

end Pseudofunctor

end WeilConjectures.Homological

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry

namespace WeilConjectures.Etale

open WeilConjectures.Homological

variable {P X V Y P' X' V' Y' : Scheme.{0}}
  {jP : P ⟶ X}
  [IsOpenImmersion jP]
  {jV : V ⟶ Y}
  [IsOpenImmersion jV]
  {jP' : P' ⟶ X'}
  [IsOpenImmersion jP']
  {jV' : V' ⟶ Y'}
  [IsOpenImmersion jV']
  {v : Y' ⟶ Y}

end WeilConjectures.Etale
end

end
