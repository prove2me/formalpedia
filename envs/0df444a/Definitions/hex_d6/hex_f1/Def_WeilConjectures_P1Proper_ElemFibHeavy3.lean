-- Prove2me | Definitions.hex_d6.hex_f1.Def_WeilConjectures_P1Proper_ElemFibHeavy3
-- name    : WeilConjectures_P1Proper_ElemFibHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:36:05.958082+00:00
-- url     : https://prove2.me/theorems/d6f16064-8fc7-5ec1-b8db-87c7a058a404
-- title:
--   Finite base change to the closed fibre
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An elementary fibration over $A$ (Lean `ElemFibData A`) is a scheme $X$ with $f:X\to\operatorname{Spec}A$ and a finite morphism $\pi:X\to\mathbb P^1_A$ with $f=p\circ\pi$; $X_O=X\times_AO^{sh}$, with $p_O:X_O\to X$ and $\pi_O:X_O\to\mathbb P^1_{O^{sh}}$, and $X_0=X_O\times_{\mathbb P^1_{O^{sh}}}\mathbb P^1_\kappa$, with $i_0:X_0\to X_O$. `bcClosed G`: the isomorphism $i^*\pi_{O*}G\cong\pi_{0*}i_0^*G$ (finite base change).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 55.3 (tag 0959), p. 84. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ed.hex_85.Def_WeilConjectures_Etale_FiniteBaseChangeHeavy
import Definitions.hex_2b.hex_f0.Def_WeilConjectures_P1Proper_ElemFib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finite base change to the closed fibre -/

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

end Step1

section Steps

variable {A : Type} [CommRing A] (D : ElemFibData A)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A))

/-- The finite base change isomorphism `i^* π_{O*} G ≅ π_{0*} i_0^* G`. -/
def bcClosed (G : SmallEtaleAbelianSheaf (XO D s)) :
    (smallEtalePullback (iP1 (mSh s))).obj ((smallEtalePushforward (πO D s)).obj G) ≅
      (smallEtalePushforward (π0 D s)).obj ((smallEtalePullback (i0 D s)).obj G) :=
  (bcIso (isPullback_π0 D s)).app G

end Steps

section Final

variable {A : Type} [CommRing A] (D : ElemFibData A)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A))

end Final

end WeilConjectures.P1Proper.ElemFib


