-- Prove2me | Definitions.hex_d0.hex_6f.Def_WeilConjectures_HigherDirectImage_SpStalkHeavy2
-- name    : WeilConjectures_HigherDirectImage_SpStalkHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T22:38:59.993604+00:00
-- url     : https://prove2.me/theorems/d06f87ab-e66c-5994-b63d-24e2a10dd0d2
-- title:
--   Specialization and the stalk identification in degree zero
-- statement:
--   For geometric points $\bar s,\bar t$ of a scheme $S$ (separably closed fields), a morphism of points $\alpha:\bar t\to\bar s$ (a morphism of the fibre functors) is a specialization, with specialization maps $\mathrm{sp}_\alpha:F_{\bar s}\to F_{\bar t}$ on stalks. For $f:Y\to S$ qcqs and $Y_{\bar s}^{sh}=Y\times_S\operatorname{Spec}O^{sh}_{\bar s}$, `PhiSp α f q G`: $H^q(Y^{sh}_{\bar s},G)\to H^q(Y^{sh}_{\bar t},G)$ is the pullback along the induced map $Y^{sh}_{\bar t}\to Y^{sh}_{\bar s}$. The file proves the compatibility of the specialization map with the identification of stalks of $f_*$-type sheaves used for $R^qf_*$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Remarks 75.1 and 75.2 (tags 0GJ3, 0GJ4), p. 132. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 53.1 (tag 03Q9), p. 81. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d4.hex_42.Def_WeilConjectures_Etale_StalkBaseChangeSecHeavy2
import Definitions.hex_a7.hex_56.Def_WeilConjectures_HigherDirectImage_SpStalkHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Specialization and the stalk identification in degree zero -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Sp

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.Etale.ProLim WeilConjectures.Etale.CohPb

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000

variable {S : Scheme.{u}} {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
  {s : Spec (.of Ω) ⟶ S} {t : Spec (.of Ω') ⟶ S}
  (α : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s)

variable {Y : Scheme.{u}} (f : Y ⟶ S) [QuasiCompact f] [QuasiSeparated f]

set_option maxHeartbeats 1000000 in

theorem mu_sp (q : ℕ) (G : SmallEtaleAbelianSheaf Y) (j : I₀ s) (k : I₀ t)
    (b : (J₀ t).obj k ⟶ nbhdOf α j)
    (x : Ext (freeSheaf (smallEtaleSiteTopology Y)
      ((smallEtaleBaseChange f).obj ((D₀ s).obj j))) G q) :
    ProLim.mu (c := cY t f) (psh t f) (hpY t f) q G k
        ((Ext.mk₀ ((freeSheafFunctor _).map ((smallEtaleBaseChange f).map b.1))).comp x
          (zero_add q)) =
      PhiSp α f q G (ProLim.mu (c := cY s f) (psh s f) (hpY s f) q G j x) := by
  have hL : ProLim.mu (c := cY t f) (psh t f) (hpY t f) q G k
        ((Ext.mk₀ ((freeSheafFunctor _).map ((smallEtaleBaseChange f).map b.1))).comp x
          (zero_add q)) =
      (Ext.mk₀ ((freeSheafFunctor _).map (gamma (c := cY t f) (psh t f) (hpY t f) k ≫
          (smallEtaleBaseChange (psh t f)).map ((smallEtaleBaseChange f).map b.1)))).comp
        ((pbExt (psh t f) q G _ x).comp (Ext.mk₀ ((pstarIso (psh t f)).inv.app G))
          (add_zero q)) (zero_add q) := by
    rw [mu_eq_pbExt, pbExt_naturality, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc,
      Functor.map_comp]
    rfl
  have hR := mk₀_pbExt_mu (c := cY s f) (psh s f) (hpY s f) q G j (phiSp α f) (psh t f)
    (phiSp_psh α f) (tSp α f) (thetaSp α f G) x
  have hσ := congrArg (freeSheafFunctor (smallEtaleSiteTopology (Ysh t f))).map
    (sections_eq_sp α f j k b)
  have hθ : (pstarIso (psh t f)).inv.app G =
      eqToHom (by rw [phiSp_psh]) ≫
        (smallEtalePullbackComp (phiSp α f) (psh s f)).hom.app G ≫ thetaSp α f G := by
    simp only [thetaSp, Iso.hom_inv_id_app_assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
  exact hL.trans ((nf_congr _ hσ hθ).trans ((PhiSp_apply α f q G _).trans hR).symm)

end WeilConjectures.HigherDirectImage.Sp


