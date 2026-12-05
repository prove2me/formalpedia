-- Prove2me | Definitions.hex_29.hex_cd.Def_WeilConjectures_P1Proper_ElemFibHeavy6
-- name    : WeilConjectures_P1Proper_ElemFibHeavy6
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:44:33.865011+00:00
-- url     : https://prove2.me/theorems/29cd5852-240d-59c9-9155-ba8615d9b360
-- title:
--   Stalks of an elementary fibration under the extension hypothesis
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An elementary fibration over $A$ (Lean `ElemFibData A`) is a scheme $X$ with $f:X\to\operatorname{Spec}A$ and a finite morphism $\pi:X\to\mathbb P^1_A$ with $f=p\circ\pi$; $X_O=X\times_AO^{sh}$, with $p_O:X_O\to X$ and $\pi_O:X_O\to\mathbb P^1_{O^{sh}}$, and $X_0=X_O\times_{\mathbb P^1_{O^{sh}}}\mathbb P^1_\kappa$, with $i_0:X_0\to X_O$. For a local ring $A$ with residue field $\kappa$ and a morphism $f:X\to\operatorname{Spec}A$, $X_0=X\times_A\kappa$ denotes the closed fibre. `ESurj0A48 A` says: for every proper $X$ over $A$, every finite étale $U_0\to X_0$ is, up to isomorphism over $X_0$, the closed fibre of a finite étale $U\to X$. `stalkEquivElemFib_of_esurj`: for $A$ noetherian, if `ESurj0A48` holds for $O^{sh}$, then $(R^qf_*F)_{\bar s}\cong H^q(X_0,F|_{X_0})$ for every torsion sheaf $F$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 91.11 (tag 095T), proper base change, and its proof, p. 186–187. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemmas 91.8 and 91.9 (tags 0A4D, 0A4E), p. 185. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e7.hex_d1.Def_WeilConjectures_Etale_HenselNoethStrictHeavy
import Definitions.hex_a1.hex_eb.Def_WeilConjectures_P1Proper_ElemFibHeavy2
import Definitions.hex_de.hex_d2.Def_WeilConjectures_P1Proper_ElemFibHeavy5
import Definitions.hex_a4.hex_b5.Def_WeilConjectures_P1Proper_StalkClosedHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stalks of an elementary fibration under the extension hypothesis -/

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

end Steps

section Final

variable {A : Type} [CommRing A] (D : ElemFibData A)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A))

/-- `(R^q f_* F)_s̄ ≃ H^q(X_0, F|)` under the extension hypothesis for `O^sh`. -/
def stalkEquivElemFib_of_esurj [IsNoetherianRing A] (hE : ESurj0A48 (OSh s)) (q : ℕ)
    (F : SmallEtaleAbelianSheaf D.X) (hF : HenselPair.IsTorsionSheaf F) :
    ToType ((Scheme.pointSmallEtale s).sheafFiber.obj ((higherDirectImage D.f q).obj F)) ≃+
      Ext (freeSheaf (smallEtaleSiteTopology (X0 D s)) (topEtale _))
        ((smallEtalePullback (i0 D s)).obj ((smallEtalePullback (pO D s)).obj F)) q :=
  stalkEquivElemFibGen D s q F
    (Assembly.bijective_res_P1_of_esurj hE q _ (isTorsionSheaf_GO D s hF))

end Final

end WeilConjectures.P1Proper.ElemFib


