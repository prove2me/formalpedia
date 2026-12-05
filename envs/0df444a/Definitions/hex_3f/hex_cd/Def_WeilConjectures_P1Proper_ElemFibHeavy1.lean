-- Prove2me | Definitions.hex_3f.hex_cd.Def_WeilConjectures_P1Proper_ElemFibHeavy1
-- name    : WeilConjectures_P1Proper_ElemFibHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:36:49.0794+00:00
-- url     : https://prove2.me/theorems/3fcd3e41-34ca-507b-be0f-945d40c37a84
-- title:
--   Stalks of higher direct images of an elementary fibration
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An elementary fibration over $A$ (Lean `ElemFibData A`) is a scheme $X$ with $f:X\to\operatorname{Spec}A$ and a finite morphism $\pi:X\to\mathbb P^1_A$ with $f=p\circ\pi$; $X_O=X\times_AO^{sh}$, with $p_O:X_O\to X$ and $\pi_O:X_O\to\mathbb P^1_{O^{sh}}$, and $X_0=X_O\times_{\mathbb P^1_{O^{sh}}}\mathbb P^1_\kappa$, with $i_0:X_0\to X_O$. `stalkEquivXO`: $(R^qf_*F)_{\bar s}\cong H^q(X_O,p_O^*F)$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 53.1 (tag 03Q9), p. 81. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_79.hex_05.Def_WeilConjectures_Etale_ProLimitStalkHeavy
import Definitions.hex_2b.hex_f0.Def_WeilConjectures_P1Proper_ElemFib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stalks of higher direct images of an elementary fibration -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.P1Proper.ElemFib

open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.Etale.ProperBaseChangeP1 WeilConjectures.P1Proper.Torsor0A5G

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [instance] ElemFibData.isFinite_π

section Fibres

variable {A : Type} [CommRing A] (D : ElemFibData A)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A))

end Fibres

section Step1

variable {A : Type} [CommRing A] (D : ElemFibData A)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A))

/-- `(R^q f_* F)_s̄ ≃ H^q(X_O, p_O^* F)`. -/
def stalkEquivXO (q : ℕ) (F : SmallEtaleAbelianSheaf D.X) :
    ToType ((Scheme.pointSmallEtale s).sheafFiber.obj ((higherDirectImage D.f q).obj F)) ≃+
      Ext (freeSheaf (smallEtaleSiteTopology (XO D s)) (topEtale _))
        ((smallEtalePullback (pO D s)).obj F) q :=
  (ShStalk.stalkEquiv s D.f q F).trans (yshEquivXO D s q F)

end Step1

section Steps

variable {A : Type} [CommRing A] (D : ElemFibData A)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A))

end Steps

section Final

variable {A : Type} [CommRing A] (D : ElemFibData A)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A))

end Final

end WeilConjectures.P1Proper.ElemFib


