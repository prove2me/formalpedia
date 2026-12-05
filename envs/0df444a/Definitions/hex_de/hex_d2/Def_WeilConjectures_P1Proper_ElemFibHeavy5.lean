-- Prove2me | Definitions.hex_de.hex_d2.Def_WeilConjectures_P1Proper_ElemFibHeavy5
-- name    : WeilConjectures_P1Proper_ElemFibHeavy5
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T18:24:48.652907+00:00
-- url     : https://prove2.me/theorems/ded25b2a-b6eb-5533-ad75-91af64f3c36d
-- title:
--   Stalks of an elementary fibration from bijective restriction
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An elementary fibration over $A$ (Lean `ElemFibData A`) is a scheme $X$ with $f:X\to\operatorname{Spec}A$ and a finite morphism $\pi:X\to\mathbb P^1_A$ with $f=p\circ\pi$; $X_O=X\times_AO^{sh}$, with $p_O:X_O\to X$ and $\pi_O:X_O\to\mathbb P^1_{O^{sh}}$, and $X_0=X_O\times_{\mathbb P^1_{O^{sh}}}\mathbb P^1_\kappa$, with $i_0:X_0\to X_O$. `stalkEquivElemFibGen`: under the same bijectivity hypothesis, $(R^qf_*F)_{\bar s}\cong H^q(X_0,i_0^*p_O^*F)$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 53.1 (tag 03Q9), p. 81. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemmas 91.8 and 91.9 (tags 0A4D, 0A4E), p. 185. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_3f.hex_cd.Def_WeilConjectures_P1Proper_ElemFibHeavy1
import Definitions.hex_7c.hex_31.Def_WeilConjectures_P1Proper_ElemFibHeavy4

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stalks of an elementary fibration from bijective restriction -/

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

/-- `(R^q f_* F)_s̄ ≃ H^q(X_0, F|)` when restriction on `ℙ¹` is bijective. -/
def stalkEquivElemFibGen (q : ℕ) (F : SmallEtaleAbelianSheaf D.X)
    (hres : Function.Bijective (GabberAffine.res (iP1 (mSh s))
      ((smallEtalePushforward (πO D s)).obj ((smallEtalePullback (pO D s)).obj F)) q)) :
    ToType ((Scheme.pointSmallEtale s).sheafFiber.obj ((higherDirectImage D.f q).obj F)) ≃+
      Ext (freeSheaf (smallEtaleSiteTopology (X0 D s)) (topEtale _))
        ((smallEtalePullback (i0 D s)).obj ((smallEtalePullback (pO D s)).obj F)) q :=
  (stalkEquivXO D s q F).trans (closedEquiv D s q F hres)

end Steps

section Final

variable {A : Type} [CommRing A] (D : ElemFibData A)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A))

end Final

end WeilConjectures.P1Proper.ElemFib


