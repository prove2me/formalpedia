-- Prove2me | Definitions.hex_a7.hex_56.Def_WeilConjectures_HigherDirectImage_SpStalkHeavy1
-- name    : WeilConjectures_HigherDirectImage_SpStalkHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T18:24:59.143847+00:00
-- url     : https://prove2.me/theorems/a7567edf-4ee1-59b6-89f1-3d8d9a4de6ce
-- title:
--   Sections over the strict henselization and specialization
-- statement:
--   For geometric points $\bar s,\bar t$ of a scheme $S$ (separably closed fields), a morphism of points $\alpha:\bar t\to\bar s$ (a morphism of the fibre functors) is a specialization, with specialization maps $\mathrm{sp}_\alpha:F_{\bar s}\to F_{\bar t}$ on stalks. For $f:Y\to S$ qcqs and $Y_{\bar s}^{sh}=Y\times_S\operatorname{Spec}O^{sh}_{\bar s}$, `PhiSp α f q G`: $H^q(Y^{sh}_{\bar s},G)\to H^q(Y^{sh}_{\bar t},G)$ is the pullback along the induced map $Y^{sh}_{\bar t}\to Y^{sh}_{\bar s}$. The file proves that, through the identification of stalks with sections over the strictly local base change, the specialization map is restriction along $\operatorname{Spec}O^{sh}_{\bar t}\to\operatorname{Spec}O^{sh}_{\bar s}$.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.Etale.ShStalk.topEt_hom_ext` (imported as a statement).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Remarks 75.1 and 75.2 (tags 0GJ3, 0GJ4), p. 132. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_be.hex_4d.Thm_WeilConjectures_Etale_ShStalk_topEt_hom_ext
import Definitions.hex_eb.hex_26.Def_WeilConjectures_HigherDirectImage_SpStalk

attribute [local instance] WeilConjectures.HigherDirectImage.Sp.spStalkIsAffine WeilConjectures.HigherDirectImage.Sp.spStalkIsAffine2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Sections over the strict henselization and specialization -/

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

section Affine

variable {Y : Scheme.{u}} (f : Y ⟶ S) [QuasiCompact f] [QuasiSeparated f]

set_option maxHeartbeats 400000 in

lemma sections_eq_sp' (j : I₀ s) (k : I₀ t) (b : (J₀ t).obj k ⟶ nbhdOf α j) :
    gamma (c := cY t f) (psh t f) (hpY t f) k ≫
        (smallEtaleBaseChange (psh t f)).map ((smallEtaleBaseChange f).map b.1) =
      (tSp α f ≫ (smallEtaleBaseChange (phiSp α f)).map
          (gamma (c := cY s f) (psh s f) (hpY s f) j) ≫
        (bcComp (phiSp α f) (psh s f)).inv.app ((smallEtaleBaseChange f).obj ((D₀ s).obj j))) ≫
          eqToHom (by rw [phiSp_psh]) := by
  have : IsAffine ((J₀ s).obj j).1.left := ((incl s).obj j).2
  have : IsAffine ((J₀ t).obj k).1.left := ((incl t).obj k).2
  apply WeilConjectures.Etale.ShStalk.topEt_hom_ext (psh t f) f
  have hL : (gamma (c := cY t f) (psh t f) (hpY t f) k ≫
        (smallEtaleBaseChange (psh t f)).map ((smallEtaleBaseChange f).map b.1)).left ≫
        pullback.fst ((smallEtaleBaseChange f).obj ((D₀ s).obj j)).hom (psh t f) ≫
          pullback.fst ((D₀ s).obj j).hom f =
      pullback.snd f (tc t) ≫ sig t (nbhdOf α j) := by
    rw [MorphismProperty.Comma.comp_left, Category.assoc, bc_map_fst'_assoc, bc_map_fst',
      gamma_left_fst'_assoc]
    have h1 := congrArg (· ≫ b.1.left) (cY_π_fst f t k)
    simp only [Category.assoc] at h1
    refine h1.trans ?_
    rw [cD_π_app]
    exact congrArg (pullback.snd f (tc t) ≫ ·) (sig_comp t _ _ b)
  have hR : ((tSp α f ≫ (smallEtaleBaseChange (phiSp α f)).map
          (gamma (c := cY s f) (psh s f) (hpY s f) j) ≫
        (bcComp (phiSp α f) (psh s f)).inv.app ((smallEtaleBaseChange f).obj ((D₀ s).obj j))) ≫
          eqToHom (by rw [phiSp_psh])).left ≫
        pullback.fst ((smallEtaleBaseChange f).obj ((D₀ s).obj j)).hom (psh t f) ≫
          pullback.fst ((D₀ s).obj j).hom f =
      pullback.snd f (tc t) ≫ sig t (nbhdOf α j) := by
    rw [MorphismProperty.Comma.comp_left, Category.assoc]
    rw [eqToHom_bc_left_fst_assoc (phiSp_psh α f)]
    rw [comp_bc_inv_left_fst_assoc (phiSp α f) (psh s f)
      ((smallEtaleBaseChange f).obj ((D₀ s).obj j)) (tSp α f)
      (gamma (c := cY s f) (psh s f) (hpY s f) j)]
    rw [tSp_left_fst_assoc, gammaY_left_fst_assoc f s j]
    have h1 := congrArg (phiSp α f ≫ ·) (cY_π_fst f s j)
    refine h1.trans ?_
    rw [phiSp_snd_assoc, cD_π_app, cα_sig_of]
  exact hL.trans hR.symm

lemma sections_eq_sp (j : I₀ s) (k : I₀ t) (b : (J₀ t).obj k ⟶ nbhdOf α j) :
    gamma (c := cY t f) (psh t f) (hpY t f) k ≫
        (smallEtaleBaseChange (psh t f)).map ((smallEtaleBaseChange f).map b.1) =
      tSp α f ≫ (smallEtaleBaseChange (phiSp α f)).map
          (gamma (c := cY s f) (psh s f) (hpY s f) j) ≫
        (bcComp (phiSp α f) (psh s f)).inv.app ((smallEtaleBaseChange f).obj ((D₀ s).obj j)) ≫
          eqToHom (by rw [phiSp_psh]) := by
  rw [sections_eq_sp' α f j k b]
  simp only [Category.assoc]

end Affine

variable {Y : Scheme.{u}} (f : Y ⟶ S) [QuasiCompact f] [QuasiSeparated f]

end WeilConjectures.HigherDirectImage.Sp


