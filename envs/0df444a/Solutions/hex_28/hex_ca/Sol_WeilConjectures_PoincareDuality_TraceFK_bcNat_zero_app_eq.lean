-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.bcNat_zero_app_eq
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T22:47:08.768725+00:00
-- url     : https://prove2.me/submissions/68dc4b2f-ffe0-43a7-b511-51ee2ceb7516

import Mathlib
import Definitions.hex_a2.hex_7d.Def_WeilConjectures_Etale_HigherDirectImageBaseChange
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_09.hex_ff.Def_FiniteFields_BettiNumbers
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.bcNat_zero_app_eq`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency false

section
variable {U P Y U' P' Y' : Scheme.{0}}
variable (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
variable [IsOpenImmersion j] [IsOpenImmersion j'] [IsFinite p] [IsFinite p']
variable {i : P' ⟶ P}
  {v : Y' ⟶ Y}
variable (hP : IsPullback i p' p v)
variable [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
variable [Flat (j' ≫ p')] [LocallyOfFinitePresentation (j' ≫ p')]

omit [IsOpenImmersion j] [IsOpenImmersion j'] [IsFinite p] [IsFinite p']
  [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
  [Flat (j' ≫ p')] [LocallyOfFinitePresentation (j' ≫ p')] in

/-- Component of the base-change natural transformation in degree zero -/
theorem _root_.solution (G : SmallEtaleAbelianSheaf P) :
    (higherDirectImageBaseChangeNat hP 0).app G = higherDirectImageBaseChange hP 0 G := rfl

end
end WeilConjectures.PoincareDuality.TraceFK
end

end
