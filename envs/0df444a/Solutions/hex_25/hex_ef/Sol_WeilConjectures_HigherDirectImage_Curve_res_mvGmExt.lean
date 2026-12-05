-- Prove2me | solution 1 for WeilConjectures.HigherDirectImage.Curve.res_mvGmExt
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T14:50:19.04573+00:00
-- url     : https://prove2.me/submissions/340cfe5b-d39b-4ac1-a0bc-dcc3a2fcf082

import Mathlib
import Definitions.hex_4c.hex_7f.Def_WeilConjectures_HigherDirectImage_CurveMVRes
import Theorems.hex_7f.hex_9b.Thm_WeilConjectures_HigherDirectImage_Curve_res_etaleMVDelta

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.HigherDirectImage.Curve.res_mvGmExt`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale WeilConjectures.Etale.GabberAffine

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {X Y : Scheme.{0}} (g : Y ⟶ X)

variable (U V : X.Opens)

/-- Restriction of $\delta_{MV}(t)$ in $H^1(\mathbb G_m)$ -/
theorem _root_.solution (hUV : U ⊔ V = ⊤) (t : Γ(mvInter U V, ⊤)ˣ) :
    (res g (Gm X) 1 (mvGmExt U V hUV t)).comp (Ext.mk₀ (flat g (betaGm g))) (add_zero 1) =
      mvGmExt (g ⁻¹ᵁ U) (g ⁻¹ᵁ V) (preimage_sup_eq_top g hUV)
        (Units.map (mvInterMap g U V).appTop.hom.toMonoidHom t) := by
  have h := res_etaleMVDelta g (opensEt U) (opensEt V) (opensEt (g ⁻¹ᵁ U)) (opensEt (g ⁻¹ᵁ V))
    (bcOpenHom g U) (bcOpenHom g V) (bcInterHom g U V) (bcInter_hu g U V) (bcInter_hv g U V)
    (range_opensEt_union U V hUV) (range_opensEt_union _ _ (preimage_sup_eq_top g hUV)) (Gm X) 0
    ((extFreeZeroEquiv _ _ (Gm X)).symm (Gm.mk X t))
  unfold mvGmExt
  erw [h]
  rw [etaleMVDelta_eq, etaleMVDelta_eq, Ext.comp_assoc_of_third_deg_zero, pbExt_Gm_section]
  congr 4
  ext1
  rw [show (bcInterHom g U V).left ≫ pullback.fst _ g = mvInterMap g U V from
    pullback.lift_fst _ _ _]

end WeilConjectures.HigherDirectImage.Curve
end

end
