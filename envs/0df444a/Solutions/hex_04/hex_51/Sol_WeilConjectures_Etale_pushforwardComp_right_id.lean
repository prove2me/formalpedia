-- Prove2me | solution 1 for WeilConjectures.Etale.pushforwardComp_right_id
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:45:17.203703+00:00
-- url     : https://prove2.me/submissions/2eb43f30-5380-4d15-895d-7b71e7219f58

import Mathlib
import Theorems.hex_87.hex_94.Thm_WeilConjectures_CurveTrace_GaloisPush_pushComp_id_right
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
# Solution of `WeilConjectures.Etale.pushforwardComp_right_id`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.CurveTrace.GaloisPush (pushComp_id_right)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Etale

local notation "PF" => smallEtalePushforward

section Faisceaux

variable {X Y X' : Scheme.{0}}

/-- The composition isomorphism of pushforwards with an identity -/
theorem _root_.solution (f : X ⟶ Y) :
    (smallEtalePushforwardComp f (𝟙 Y)).hom ≫
        eqToHom (congrArg (fun a : X ⟶ Y ↦ PF a) (Category.comp_id f)) =
      (Functor.isoWhiskerLeft (PF f) (smallEtalePushforwardId Y) ≪≫ Functor.rightUnitor (PF f)).hom := by
  rw [← Iso.eq_inv_comp]
  refine NatTrans.ext (funext fun H ↦ ?_)
  simp only [NatTrans.comp_app, Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    Functor.rightUnitor_hom_app]
  exact (pushComp_id_right f H).symm

end Faisceaux

end WeilConjectures.Etale
end

end
