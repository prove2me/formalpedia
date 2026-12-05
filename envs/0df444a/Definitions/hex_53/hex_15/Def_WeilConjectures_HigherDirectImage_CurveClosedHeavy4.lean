-- Prove2me | Definitions.hex_53.hex_15.Def_WeilConjectures_HigherDirectImage_CurveClosedHeavy4
-- name    : WeilConjectures_HigherDirectImage_CurveClosedHeavy4
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T02:35:02.439919+00:00
-- url     : https://prove2.me/theorems/5315616b-7ef3-53f3-b6f4-3db306b2f66c
-- title:
--   The specialization map of $R^qf_*$ is `closedSp`
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An elementary fibration over $A$ (Lean `ElemFibData A`) is a scheme $X$ with $f:X\to\operatorname{Spec}A$ and a finite morphism $\pi:X\to\mathbb P^1_A$ with $f=p\circ\pi$; $X_O=X\times_AO^{sh}$, with $p_O:X_O\to X$ and $\pi_O:X_O\to\mathbb P^1_{O^{sh}}$, and $X_0=X_O\times_{\mathbb P^1_{O^{sh}}}\mathbb P^1_\kappa$, with $i_0:X_0\to X_O$. For a specialization $\alpha:\bar t\to\bar s$, $\varphi:X_{O,\bar t}\to X_{O,\bar s}$ is the induced map and `closedSp α`: $H^q(X_{0,\bar s},F)\to H^q(X_{0,\bar t},F)$ is the composite of the inverse of the (bijective) restriction $H^q(X_{O,\bar s},F)\to H^q(X_{0,\bar s},F)$, pullback along $\varphi$, and restriction to $X_{0,\bar t}$. Through `stalkEquivElemFibRes` at $\bar s$ and $\bar t$, the specialization map of $R^qf_*F$ is `closedSp α`.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.HigherDirectImage.Sp.stalk_sp` (imported as a statement).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Remarks 75.1 and 75.2 (tags 0GJ3, 0GJ4), p. 132. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 91.11 (tag 095T), proper base change, and its proof, p. 186–187. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_9d.hex_12.Thm_WeilConjectures_HigherDirectImage_Sp_stalk_sp
import Definitions.hex_2e.hex_ac.Def_WeilConjectures_HigherDirectImage_CurveClosedHeavy1
import Definitions.hex_3a.hex_e3.Def_WeilConjectures_HigherDirectImage_CurveClosedHeavy3

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The specialization map of $R^qf_*$ is `closedSp` -/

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

end XO

section ClosedSp

variable {A : Type} [CommRing A] (D : ElemFibData A)
  {Ω Ω' : Type} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
  {s : Spec (.of Ω) ⟶ Spec (.of A)} {t : Spec (.of Ω') ⟶ Spec (.of A)}
  (α : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s)
  (K : Type) [Field K] [PerfectField K] [Algebra K A] [Algebra.FiniteType K A]

theorem stalkEquivElemFibRes_sp (q : ℕ) (F : SmallEtaleAbelianSheaf D.X)
    (hF : HenselPair.IsTorsionSheaf F)
    (z : ToType ((Scheme.pointSmallEtale s).sheafFiber.obj ((higherDirectImage D.f q).obj F))) :
    stalkEquivElemFibRes D t K q F hF (Sp.sp α ((higherDirectImage D.f q).obj F) z) =
      closedSp D α K q F hF (stalkEquivElemFibRes D s K q F hF z) := by
  simp only [stalkEquivElemFibRes, stalkEquivXO, AddEquiv.trans_apply]
  rw [WeilConjectures.HigherDirectImage.Sp.stalk_sp, yshEquivXO_PhiSp]
  simp only [closedSp, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_apply]
  rfl

end ClosedSp

end WeilConjectures.HigherDirectImage.Closed


