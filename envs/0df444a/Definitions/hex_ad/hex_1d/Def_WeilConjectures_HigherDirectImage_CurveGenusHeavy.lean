-- Prove2me | Definitions.hex_ad.hex_1d.Def_WeilConjectures_HigherDirectImage_CurveGenusHeavy
-- name    : WeilConjectures_HigherDirectImage_CurveGenusHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:10:47.57817+00:00
-- url     : https://prove2.me/theorems/ad1d1410-caed-5b9e-af1e-254c4931e88f
-- title:
--   The genus of the geometric fibres is constant
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An elementary fibration over $A$ (Lean `ElemFibData A`) is a scheme $X$ with $f:X\to\operatorname{Spec}A$ and a finite morphism $\pi:X\to\mathbb P^1_A$ with $f=p\circ\pi$; $X_O=X\times_AO^{sh}$, with $p_O:X_O\to X$ and $\pi_O:X_O\to\mathbb P^1_{O^{sh}}$, and $X_0=X_O\times_{\mathbb P^1_{O^{sh}}}\mathbb P^1_\kappa$, with $i_0:X_0\to X_O$. Assume moreover $f$ smooth of relative dimension $1$ and geometrically integral. Then $X_{0}$ is a curve over the separably closed field $\kappa$; $\bar X_0=X_0\times_\kappa\bar\kappa$ with $\bar g:\bar X_0\to X_0$. For a specialization $\alpha:\bar t\to\bar s$, $g_T:\bar X_{0,\bar t}\to X_{O,\bar s}$ is the composite $\bar X_{0,\bar t}\to X_{0,\bar t}\to X_{O,\bar t}\to X_{O,\bar s}$. There is $g$ such that every cartesian geometric fibre of $f_O$ has genus $g$; in particular $\bar X_{0,\bar t}$ and $\bar X_{0,\bar s}$ have the same genus.
--
--   **Formalization Note.** This file uses the separately published statement `AlgebraicGeometry.SmoothProperCurve.exists_genus_forall_geometricFibre_riemannRoch_imp_eq_of_twoAffineOpenCover` (imported as a statement).
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_e9.hex_79.Thm_AlgebraicGeometry_SmoothProperCurve_exists_genus_forall_geometricFibre_riemannRoch_imp_eq_of_twoAffineOpenCover
import Definitions.hex_e7.hex_d1.Def_WeilConjectures_Etale_HenselNoethStrictHeavy
import Definitions.hex_f2.hex_f0.Def_WeilConjectures_HigherDirectImage_CurveGenus

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The genus of the geometric fibres is constant -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.ElemFib

set_option backward.isDefEq.respectTransparency.types false

section Transport

variable {Y Y' : Scheme.{0}} [IsIntegral Y] [IsIntegral Y'] {k : Type} [Field k] [IsAlgClosed k]
  (c : Y ⟶ Spec (.of k)) (c' : Y' ⟶ Spec (.of k)) (θ : Y' ⟶ Y) [IsIso θ]

end Transport

section Fibre

variable {R : Type} [CommRing R] {C : Scheme.{0}} (c : C ⟶ Spec (.of R)) [IsProper c]
  [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]

end Fibre

variable {A : Type} [CommRing A] (D : ElemFibData A)

section Genus

variable [SmoothOfRelativeDimension 1 D.f] [GeometricallyIntegral D.f]
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A))

theorem exists_genus_fibre [IsNoetherianRing A] : ∃ g : ℕ, GenusOfFibres (fO D s) g :=
  SmoothProperCurve.exists_genus_forall_geometricFibre_riemannRoch_imp_eq_of_twoAffineOpenCover
    (OSh s) (fO D s) (xoCover D s)

theorem curveGenus_cbar_eq [IsNoetherianRing A] {Ω' : Type} [Field Ω'] [IsSepClosed Ω']
    {s : Spec (.of Ω) ⟶ Spec (.of A)} {t : Spec (.of Ω') ⟶ Spec (.of A)}
    (α : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s) :
    curveGenus (cbar D t) = curveGenus (cbar D s) := by
  obtain ⟨g, hg⟩ := exists_genus_fibre D s
  rw [curveGenus_eq_of_isPullback (fO D s) hg (isPullback_gT D α),
    curveGenus_eq_of_isPullback (fO D s) hg (isPullback_gT D (𝟙 _))]

end Genus

end WeilConjectures.HigherDirectImage.Curve


