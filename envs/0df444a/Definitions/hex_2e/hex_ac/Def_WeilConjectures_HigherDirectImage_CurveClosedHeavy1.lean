-- Prove2me | Definitions.hex_2e.hex_ac.Def_WeilConjectures_HigherDirectImage_CurveClosedHeavy1
-- name    : WeilConjectures_HigherDirectImage_CurveClosedHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T18:38:40.373862+00:00
-- url     : https://prove2.me/theorems/2eac5b3c-dcec-5422-a725-1398d397b6fd
-- title:
--   `PhiSp` read on the strictly local base change
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An elementary fibration over $A$ (Lean `ElemFibData A`) is a scheme $X$ with $f:X\to\operatorname{Spec}A$ and a finite morphism $\pi:X\to\mathbb P^1_A$ with $f=p\circ\pi$; $X_O=X\times_AO^{sh}$, with $p_O:X_O\to X$ and $\pi_O:X_O\to\mathbb P^1_{O^{sh}}$, and $X_0=X_O\times_{\mathbb P^1_{O^{sh}}}\mathbb P^1_\kappa$, with $i_0:X_0\to X_O$. Through the identification of $X_O$ with the scheme computing stalks, `PhiSp α` is the pullback along $\varphi:X_{O,\bar t}\to X_{O,\bar s}$ followed by `kappa`.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Remarks 75.1 and 75.2 (tags 0GJ3, 0GJ4), p. 132. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_94.hex_ab.Def_WeilConjectures_HigherDirectImage_CurveResFiniteHeavy1
import Definitions.hex_e8.hex_76.Def_WeilConjectures_HigherDirectImage_CurveClosed

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # `PhiSp` read on the strictly local base change -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Closed

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.ElemFib WeilConjectures.Etale.GabberAffine WeilConjectures.HigherDirectImage.Res WeilConjectures.Etale.ProperBaseChangeP1

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Res

variable {A : Type} [CommRing A] (D : ElemFibData A)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A))

end Res

section PhiRes

universe u

variable {S Y : Scheme.{u}} {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω']
  [IsSepClosed Ω'] {s : Spec (.of Ω) ⟶ S} {t : Spec (.of Ω') ⟶ S}
  (α : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s)
  (f : Y ⟶ S) [QuasiCompact f] [QuasiSeparated f]

end PhiRes

section XO

variable {A : Type} [CommRing A] (D : ElemFibData A)
  {Ω Ω' : Type} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
  {s : Spec (.of Ω) ⟶ Spec (.of A)} {t : Spec (.of Ω') ⟶ Spec (.of A)}
  (α : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s)

theorem yshEquivXO_PhiSp (q : ℕ) (F : SmallEtaleAbelianSheaf D.X) w :
    yshEquivXO D t q F (Sp.PhiSp α D.f q F w) =
      (res (phiXO D α) _ q (yshEquivXO D s q F w)).comp (Ext.mk₀ (kappa D α F).hom)
        (add_zero q) := by
  rw [yshEquivXO_apply, yshEquivXO_apply, PhiSp_eq_res]
  generalize w.comp (Ext.mk₀ ((CohPb.pstarIso (ShStalk.psh s D.f)).hom.app F)) (add_zero q) = w'
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, thetaSp_pstar, Gabber.res_comp_mk₀,
    Gabber.res_comp_mk₀, res_comp, res_comp, res_congr (phiXO_hom D α).symm]
  simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
  have hk := kappa_spec D α F
  simp only [phi2, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, eqToIso.hom] at hk
  simp only [Category.assoc]
  rw [hk]

end XO

section ClosedSp

variable {A : Type} [CommRing A] (D : ElemFibData A)
  {Ω Ω' : Type} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
  {s : Spec (.of Ω) ⟶ Spec (.of A)} {t : Spec (.of Ω') ⟶ Spec (.of A)}
  (α : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s)
  (K : Type) [Field K] [PerfectField K] [Algebra K A] [Algebra.FiniteType K A]

end ClosedSp

end WeilConjectures.HigherDirectImage.Closed


