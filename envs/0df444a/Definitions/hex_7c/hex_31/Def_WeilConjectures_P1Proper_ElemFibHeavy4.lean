-- Prove2me | Definitions.hex_7c.hex_31.Def_WeilConjectures_P1Proper_ElemFibHeavy4
-- name    : WeilConjectures_P1Proper_ElemFibHeavy4
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T18:00:29.216522+00:00
-- url     : https://prove2.me/theorems/7c310e16-5eee-595e-acc3-adfd9507da30
-- title:
--   From the generic to the closed fibre by restriction
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An elementary fibration over $A$ (Lean `ElemFibData A`) is a scheme $X$ with $f:X\to\operatorname{Spec}A$ and a finite morphism $\pi:X\to\mathbb P^1_A$ with $f=p\circ\pi$; $X_O=X\times_AO^{sh}$, with $p_O:X_O\to X$ and $\pi_O:X_O\to\mathbb P^1_{O^{sh}}$, and $X_0=X_O\times_{\mathbb P^1_{O^{sh}}}\mathbb P^1_\kappa$, with $i_0:X_0\to X_O$. `closedEquiv`: if the restriction $H^q(\mathbb P^1_{O^{sh}},\pi_{O*}p_O^*F)\to H^q(\mathbb P^1_\kappa,i^*\pi_{O*}p_O^*F)$ is bijective, then $H^q(X_O,p_O^*F)\cong H^q(X_0,i_0^*p_O^*F)$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 55.2 (tag 03QP), p. 83. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 54.2 (tag 03QC), Leray spectral sequence, p. 82. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 55.3 (tag 0959), p. 84. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d6.hex_f1.Def_WeilConjectures_P1Proper_ElemFibHeavy3
import Definitions.hex_8c.hex_fd.Def_WeilConjectures_P1Proper_ElemFibTorsionHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # From the generic to the closed fibre by restriction -/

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

/-- `H^q(X_O, p_O^* F) ≃ H^q(X_0, i_0^* p_O^* F)` when restriction on `ℙ¹` is bijective. -/
def closedEquiv (q : ℕ) (F : SmallEtaleAbelianSheaf D.X)
    (hres : Function.Bijective (GabberAffine.res (iP1 (mSh s))
      ((smallEtalePushforward (πO D s)).obj ((smallEtalePullback (pO D s)).obj F)) q)) :
    Ext (freeSheaf (smallEtaleSiteTopology (XO D s)) (topEtale _))
        ((smallEtalePullback (pO D s)).obj F) q ≃+
      Ext (freeSheaf (smallEtaleSiteTopology (X0 D s)) (topEtale _))
        ((smallEtalePullback (i0 D s)).obj ((smallEtalePullback (pO D s)).obj F)) q :=
  (HFiniteExtEquiv (πO D s) _ q).symm.trans <|
    (AddEquiv.ofBijective _ hres).trans <|
      (extIsoEquiv (bcClosed D s _) q).trans (HFiniteExtEquiv (π0 D s) _ q)

end Steps

section Final

variable {A : Type} [CommRing A] (D : ElemFibData A)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A))

end Final

end WeilConjectures.P1Proper.ElemFib


