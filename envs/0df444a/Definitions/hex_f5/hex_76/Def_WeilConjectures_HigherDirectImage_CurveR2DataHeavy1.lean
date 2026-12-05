-- Prove2me | Definitions.hex_f5.hex_76.Def_WeilConjectures_HigherDirectImage_CurveR2DataHeavy1
-- name    : WeilConjectures_HigherDirectImage_CurveR2DataHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:20:37.265514+00:00
-- url     : https://prove2.me/theorems/f57600a9-287d-599b-a30d-ace3eb8225be
-- title:
--   A section over the strict henselization
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An elementary fibration over $A$ (Lean `ElemFibData A`) is a scheme $X$ with $f:X\to\operatorname{Spec}A$ and a finite morphism $\pi:X\to\mathbb P^1_A$ with $f=p\circ\pi$; $X_O=X\times_AO^{sh}$, with $p_O:X_O\to X$ and $\pi_O:X_O\to\mathbb P^1_{O^{sh}}$, and $X_0=X_O\times_{\mathbb P^1_{O^{sh}}}\mathbb P^1_\kappa$, with $i_0:X_0\to X_O$. Assume moreover $f$ smooth of relative dimension $1$ and geometrically integral. Then $X_{0}$ is a curve over the separably closed field $\kappa$; $\bar X_0=X_0\times_\kappa\bar\kappa$ with $\bar g:\bar X_0\to X_0$. For a specialization $\alpha:\bar t\to\bar s$, $g_T:\bar X_{0,\bar t}\to X_{O,\bar s}$ is the composite $\bar X_{0,\bar t}\to X_{0,\bar t}\to X_{O,\bar t}\to X_{O,\bar s}$. $f_O:X_O\to\operatorname{Spec}O^{sh}$ has a section.
--
--   **Formalization Note.** This file uses the separately published statements `AlgebraicGeometry.exists_section_comp_eq_of_smooth_of_henselianLocalRing` and `WeilConjectures.HigherDirectImage.Curve.exists_section_of_smooth_of_isSepClosed` (imported as statements).
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_5e.hex_6b.Thm_AlgebraicGeometry_exists_section_comp_eq_of_smooth_of_henselianLocalRing
import Theorems.hex_04.hex_88.Thm_WeilConjectures_HigherDirectImage_Curve_exists_section_of_smooth_of_isSepClosed
import Definitions.hex_34.hex_29.Def_WeilConjectures_HigherDirectImage_CurveR2Data

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A section over the strict henselization -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.ElemFib WeilConjectures.HigherDirectImage.Res WeilConjectures.HigherDirectImage.Closed

set_option backward.isDefEq.respectTransparency.types false

variable {A : Type} [CommRing A] (D : ElemFibData A)
  [SmoothOfRelativeDimension 1 D.f] [GeometricallyIntegral D.f]

section Point

variable {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A))

theorem exists_section_fO : ∃ σ : Spec (OSh s) ⟶ XO D s, σ ≫ fO D s = 𝟙 _ := by
  have : Smooth (c0 D s) := SmoothOfRelativeDimension.smooth 1 _
  obtain ⟨p, hp⟩ := WeilConjectures.HigherDirectImage.Curve.exists_section_of_smooth_of_isSepClosed (c0 D s)
  have : Smooth (fO D s) := SmoothOfRelativeDimension.smooth 1 _
  obtain ⟨σ, hσ, -⟩ := exists_section_comp_eq_of_smooth_of_henselianLocalRing (R := OSh s)
    (fO D s) (p ≫ i0 D s) (by
      rw [Category.assoc, (isPullback_i0_c0 D s).w, ← Category.assoc]
      erw [hp, Category.id_comp]
      rfl)
  exact ⟨σ, hσ⟩

end Point

variable {D} {Ω Ω' : Type} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
  {s : Spec (.of Ω) ⟶ Spec (.of A)} {t : Spec (.of Ω') ⟶ Spec (.of A)}
  (α : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s)

end WeilConjectures.HigherDirectImage.Curve


