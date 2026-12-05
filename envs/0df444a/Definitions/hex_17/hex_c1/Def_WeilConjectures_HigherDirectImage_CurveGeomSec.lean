-- Prove2me | Definitions.hex_17.hex_c1.Def_WeilConjectures_HigherDirectImage_CurveGeomSec
-- name    : WeilConjectures_HigherDirectImage_CurveGeomSec
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:20:45.128411+00:00
-- url     : https://prove2.me/theorems/17c10bf7-7593-5c7a-9957-9c7255656f49
-- title:
--   The points of the closed fibre
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An elementary fibration over $A$ (Lean `ElemFibData A`) is a scheme $X$ with $f:X\to\operatorname{Spec}A$ and a finite morphism $\pi:X\to\mathbb P^1_A$ with $f=p\circ\pi$; $X_O=X\times_AO^{sh}$, with $p_O:X_O\to X$ and $\pi_O:X_O\to\mathbb P^1_{O^{sh}}$, and $X_0=X_O\times_{\mathbb P^1_{O^{sh}}}\mathbb P^1_\kappa$, with $i_0:X_0\to X_O$. Assume moreover $f$ smooth of relative dimension $1$ and geometrically integral. Then $X_{0}$ is a curve over the separably closed field $\kappa$; $\bar X_0=X_0\times_\kappa\bar\kappa$ with $\bar g:\bar X_0\to X_0$. For a specialization $\alpha:\bar t\to\bar s$, $g_T:\bar X_{0,\bar t}\to X_{O,\bar s}$ is the composite $\bar X_{0,\bar t}\to X_{0,\bar t}\to X_{O,\bar t}\to X_{O,\bar s}$. The file introduces `ptS` and proves the compatibility $f_O\circ i_0\circ\bar g$ with the closed point.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_55.hex_db.Def_WeilConjectures_HigherDirectImage_CurveAlg
import Definitions.hex_40.hex_28.Def_WeilConjectures_HigherDirectImage_CurveExtSec
import Definitions.hex_80.hex_a0.Def_WeilConjectures_HigherDirectImage_CurveR1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The points of the closed fibre -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.ElemFib WeilConjectures.HigherDirectImage.Res WeilConjectures.HigherDirectImage.Closed

set_option backward.isDefEq.respectTransparency.types false

variable {A : Type} [CommRing A] (D : ElemFibData A)
  {Ω Ω' : Type} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
  {s : Spec (.of Ω) ⟶ Spec (.of A)} {t : Spec (.of Ω') ⟶ Spec (.of A)}
  (α : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s)

/-- The geometric point `Spec κ̄_s → Spec O^sh_s`. -/
abbrev ptS : Spec (.of (AlgebraicClosure (kap s))) ⟶ Spec (OSh s) :=
  specBar (kap s) ≫ Spec.map (CommRingCat.ofHom (algebraMap (OSh s) (kap s)))

lemma gbar_i0_fO : (gbar D s ≫ i0 D s) ≫ fO D s = cbar D s ≫ ptS (s := s) := by
  rw [Category.assoc, (isPullback_i0_c0 D s).w, ← Category.assoc, pullback.condition,
    Category.assoc]

end WeilConjectures.HigherDirectImage.Curve


