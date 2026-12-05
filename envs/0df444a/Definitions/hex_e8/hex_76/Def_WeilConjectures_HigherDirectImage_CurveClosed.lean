-- Prove2me | Definitions.hex_e8.hex_76.Def_WeilConjectures_HigherDirectImage_CurveClosed
-- name    : WeilConjectures_HigherDirectImage_CurveClosed
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T18:25:25.646544+00:00
-- url     : https://prove2.me/theorems/e8762479-7be1-5f53-8cdd-0d9e29732074
-- title:
--   The specialization pullback on the strictly local base changes
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An elementary fibration over $A$ (Lean `ElemFibData A`) is a scheme $X$ with $f:X\to\operatorname{Spec}A$ and a finite morphism $\pi:X\to\mathbb P^1_A$ with $f=p\circ\pi$; $X_O=X\times_AO^{sh}$, with $p_O:X_O\to X$ and $\pi_O:X_O\to\mathbb P^1_{O^{sh}}$, and $X_0=X_O\times_{\mathbb P^1_{O^{sh}}}\mathbb P^1_\kappa$, with $i_0:X_0\to X_O$. For a specialization $\alpha:\bar t\to\bar s$, the file introduces `phiXO`: $\varphi:X_{O,\bar t}\to X_{O,\bar s}$, the coefficient isomorphisms `phi2`, `theta'` and `kappa`: $\varphi^*p_{O,\bar s}^*F\cong p_{O,\bar t}^*F$, and proves that `PhiSp` is a restriction.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Remarks 75.1 and 75.2 (tags 0GJ3, 0GJ4), p. 132. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_71.hex_d4.Def_WeilConjectures_HigherDirectImage_CurveResBC
import Definitions.hex_eb.hex_26.Def_WeilConjectures_HigherDirectImage_SpStalk

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The specialization pullback on the strictly local base changes -/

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

lemma PhiSp_eq_res (q : ℕ) (G : SmallEtaleAbelianSheaf Y) w :
    Sp.PhiSp α f q G w = (res (Sp.phiSp α f) _ q
      (w.comp (Ext.mk₀ ((CohPb.pstarIso _).hom.app G)) (add_zero q))).comp
        (Ext.mk₀ (Sp.thetaSp α f G)) (add_zero q) := by
  rw [Sp.PhiSp_apply, res_eq_pbExt, Ext.comp_assoc_of_third_deg_zero]
  rfl

end PhiRes

section XO

variable {A : Type} [CommRing A] (D : ElemFibData A)
  {Ω Ω' : Type} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
  {s : Spec (.of Ω) ⟶ Spec (.of A)} {t : Spec (.of Ω') ⟶ Spec (.of A)}
  (α : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s)

/-- The map `X_{O,t} → X_{O,s}` induced by a specialization. -/
def phiXO : XO D t ⟶ XO D s :=
  (yshIsoXO D t).hom ≫ Sp.phiSp α D.f ≫ (yshIsoXO D s).inv

lemma phiXO_hom : phiXO D α ≫ (yshIsoXO D s).hom = (yshIsoXO D t).hom ≫ Sp.phiSp α D.f := by
  simp [phiXO]

lemma phiXO_pO : phiXO D α ≫ pO D s = pO D t := by
  rw [← yshIsoXO_hom_psh D s, ← Category.assoc, phiXO_hom, Category.assoc, Sp.phiSp_psh,
    yshIsoXO_hom_psh]

lemma yshEquivXO_apply (q : ℕ) (F : SmallEtaleAbelianSheaf D.X) w :
    yshEquivXO D s q F w = (res (yshIsoXO D s).hom _ q
      (w.comp (Ext.mk₀ ((CohPb.pstarIso (ShStalk.psh s D.f)).hom.app F)) (add_zero q))).comp
        (Ext.mk₀ ((smallEtalePullbackComp _ _).inv.app F ≫
          eqToHom (congrArg (fun g ↦ (smallEtalePullback g).obj F) (yshIsoXO_hom_psh D s))))
        (add_zero q) := rfl

/-- The identification of pulled-back coefficients on `X_O`. -/
def phi2 (s : Spec (.of Ω) ⟶ Spec (.of A)) (F : SmallEtaleAbelianSheaf D.X) :
    (smallEtalePullback (yshIsoXO D s).hom).obj ((smallEtalePullback (ShStalk.psh s D.f)).obj F) ≅
      (smallEtalePullback (pO D s)).obj F :=
  ((smallEtalePullbackComp _ _).app F).symm ≪≫
    eqToIso (congrArg (fun g ↦ (smallEtalePullback g).obj F) (yshIsoXO_hom_psh D s))

/-- The comparison of coefficients along `phiSp`. -/
def theta' (F : SmallEtaleAbelianSheaf D.X) :
    (smallEtalePullback (Sp.phiSp α D.f)).obj ((smallEtalePullback (ShStalk.psh s D.f)).obj F) ≅
      (smallEtalePullback (ShStalk.psh t D.f)).obj F :=
  ((smallEtalePullbackComp _ _).app F).symm ≪≫
    eqToIso (congrArg (fun g ↦ (smallEtalePullback g).obj F) (Sp.phiSp_psh α D.f))

lemma thetaSp_pstar (F : SmallEtaleAbelianSheaf D.X) :
    Sp.thetaSp α D.f F ≫ (CohPb.pstarIso _).hom.app F = (theta' D α F).hom := by
  simp [Sp.thetaSp, theta']

/-- The coefficient isomorphism `φ^* p_{O,s}^* F ≅ p_{O,t}^* F`. -/
def kappa (F : SmallEtaleAbelianSheaf D.X) :
    (smallEtalePullback (phiXO D α)).obj ((smallEtalePullback (pO D s)).obj F) ≅
      (smallEtalePullback (pO D t)).obj F :=
  ((smallEtalePullback (phiXO D α)).mapIso (phi2 D s F)).symm ≪≫
    ((smallEtalePullbackComp _ _).app _).symm ≪≫
    eqToIso (congrArg (fun g ↦ (smallEtalePullback g).obj
      ((smallEtalePullback (ShStalk.psh s D.f)).obj F)) (phiXO_hom D α)) ≪≫
    (smallEtalePullbackComp _ _).app _ ≪≫
    (smallEtalePullback (yshIsoXO D t).hom).mapIso (theta' D α F) ≪≫ phi2 D t F

lemma kappa_spec (F : SmallEtaleAbelianSheaf D.X) :
    eqToHom (congrArg (fun g ↦ (smallEtalePullback g).obj
      ((smallEtalePullback (ShStalk.psh s D.f)).obj F)) (phiXO_hom D α).symm) ≫
      (smallEtalePullbackComp (phiXO D α) (yshIsoXO D s).hom).hom.app _ ≫
      (smallEtalePullback (phiXO D α)).map (phi2 D s F).hom ≫ (kappa D α F).hom =
    (smallEtalePullbackComp (yshIsoXO D t).hom (Sp.phiSp α D.f)).hom.app _ ≫
      (smallEtalePullback (yshIsoXO D t).hom).map (theta' D α F).hom ≫ (phi2 D t F).hom := by
  simp only [kappa, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, Iso.app_inv, eqToIso.hom,
    Iso.app_hom, ← Functor.map_comp_assoc, Iso.hom_inv_id, Functor.mapIso_hom]
  rw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_app_assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

end XO

section ClosedSp

variable {A : Type} [CommRing A] (D : ElemFibData A)
  {Ω Ω' : Type} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
  {s : Spec (.of Ω) ⟶ Spec (.of A)} {t : Spec (.of Ω') ⟶ Spec (.of A)}
  (α : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s)
  (K : Type) [Field K] [PerfectField K] [Algebra K A] [Algebra.FiniteType K A]

end ClosedSp

end WeilConjectures.HigherDirectImage.Closed


