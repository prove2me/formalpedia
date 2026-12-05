-- Prove2me | Definitions.hex_e4.hex_3e.Def_WeilConjectures_HigherDirectImage_CurveSpSquare
-- name    : WeilConjectures_HigherDirectImage_CurveSpSquare
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T18:56:36.546739+00:00
-- url     : https://prove2.me/theorems/e43e6bb4-11c8-5459-bafe-99116bba68e6
-- title:
--   $\bar X_{0,\bar t}$ is a geometric fibre of $X_{O,\bar s}$
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An elementary fibration over $A$ (Lean `ElemFibData A`) is a scheme $X$ with $f:X\to\operatorname{Spec}A$ and a finite morphism $\pi:X\to\mathbb P^1_A$ with $f=p\circ\pi$; $X_O=X\times_AO^{sh}$, with $p_O:X_O\to X$ and $\pi_O:X_O\to\mathbb P^1_{O^{sh}}$, and $X_0=X_O\times_{\mathbb P^1_{O^{sh}}}\mathbb P^1_\kappa$, with $i_0:X_0\to X_O$. Assume moreover $f$ smooth of relative dimension $1$ and geometrically integral. Then $X_{0}$ is a curve over the separably closed field $\kappa$; $\bar X_0=X_0\times_\kappa\bar\kappa$ with $\bar g:\bar X_0\to X_0$. For a specialization $\alpha:\bar t\to\bar s$, $g_T:\bar X_{0,\bar t}\to X_{O,\bar s}$ is the composite $\bar X_{0,\bar t}\to X_{0,\bar t}\to X_{O,\bar t}\to X_{O,\bar s}$. The file introduces `fO`: $X_{O}\to\operatorname{Spec}O^{sh}$, `gT` and `ptT`: $\operatorname{Spec}\bar\kappa_{\bar t}\to\operatorname{Spec}O^{sh}_{\bar s}$, and proves that $g_T$ is the base change of $f_O$ along `ptT`.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8f.hex_49.Def_WeilConjectures_HigherDirectImage_CurveFibre

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # $\bar X_{0,\bar t}$ is a geometric fibre of $X_{O,\bar s}$ -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.ElemFib WeilConjectures.HigherDirectImage.Res WeilConjectures.HigherDirectImage.Closed

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {A : Type} [CommRing A] (D : ElemFibData A)

/-- The structure morphism `X_O → Spec O^sh`. -/
abbrev fO {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A)) :
    XO D s ⟶ Spec (OSh s) :=
  πO D s ≫ P1.π (OSh s)

variable {Ω Ω' : Type} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
  {s : Spec (.of Ω) ⟶ Spec (.of A)} {t : Spec (.of Ω') ⟶ Spec (.of A)}
  (α : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s)

lemma yshIsoXO_hom_snd (s : Spec (.of Ω) ⟶ Spec (.of A)) :
    (yshIsoXO D s).hom ≫ pullback.snd D.f (ShStalk.tc s) = fO D s :=
  (isPullback_XO D s).isoPullback_hom_snd

lemma phiXO_fO : phiXO D α ≫ fO D s = fO D t ≫ Sp.cα α := by
  rw [← yshIsoXO_hom_snd, ← Category.assoc, phiXO_hom, Category.assoc, Sp.phiSp_snd,
    ← Category.assoc, yshIsoXO_hom_snd]

theorem isPullback_phiXO : IsPullback (phiXO D α) (fO D t) (fO D s) (Sp.cα α) := by
  have big : IsPullback (phiXO D α ≫ pO D s) (fO D t) D.f (Sp.cα α ≫ ShStalk.tc s) := by
    rw [phiXO_pO, Sp.cα_tc]
    exact isPullback_XO D t
  exact big.of_right (phiXO_fO D α) (isPullback_XO D s)

theorem isPullback_i0_c0 (s : Spec (.of Ω) ⟶ Spec (.of A)) :
    IsPullback (i0 D s) (c0 D s) (fO D s)
      (Spec.map (CommRingCat.ofHom (algebraMap (OSh s) (kap s)))) :=
  isPullback_X0 D s

/-- The map `X̄_{0,t} → X_{O,s}`. -/
abbrev gT : X0bar D t ⟶ XO D s := gbar D t ≫ i0 D t ≫ phiXO D α

/-- The geometric point `Spec κ̄_t → Spec O^sh_s`. -/
abbrev ptT : Spec (.of (AlgebraicClosure (kap t))) ⟶ Spec (OSh s) :=
  specBar (kap t) ≫ Spec.map (CommRingCat.ofHom (algebraMap (OSh t) (kap t))) ≫ Sp.cα α

theorem isPullback_gT : IsPullback (gT D α) (cbar D t) (fO D s) (ptT α) := by
  have h1 : IsPullback (gbar D t) (cbar D t) (c0 D t) (specBar (kap t)) :=
    IsPullback.of_hasPullback _ _
  have h := (h1.paste_horiz (isPullback_i0_c0 D t)).paste_horiz (isPullback_phiXO D α)
  simpa only [Category.assoc] using h

end WeilConjectures.HigherDirectImage.Curve


