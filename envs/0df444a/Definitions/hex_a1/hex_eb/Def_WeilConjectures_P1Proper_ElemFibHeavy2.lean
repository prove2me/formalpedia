-- Prove2me | Definitions.hex_a1.hex_eb.Def_WeilConjectures_P1Proper_ElemFibHeavy2
-- name    : WeilConjectures_P1Proper_ElemFibHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:36:52.587431+00:00
-- url     : https://prove2.me/theorems/a1eb6069-c979-523a-94fd-92ff4a699d8a
-- title:
--   Torsion is preserved on the strictly local base change
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An elementary fibration over $A$ (Lean `ElemFibData A`) is a scheme $X$ with $f:X\to\operatorname{Spec}A$ and a finite morphism $\pi:X\to\mathbb P^1_A$ with $f=p\circ\pi$; $X_O=X\times_AO^{sh}$, with $p_O:X_O\to X$ and $\pi_O:X_O\to\mathbb P^1_{O^{sh}}$, and $X_0=X_O\times_{\mathbb P^1_{O^{sh}}}\mathbb P^1_\kappa$, with $i_0:X_0\to X_O$. For a torsion sheaf $F$ on $X$, $\pi_{O*}p_O^*F$ is a torsion sheaf.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.P1Proper.ElemFib.isTorsionSheaf_pushforward` (imported as a statement).
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_e3.hex_94.Thm_WeilConjectures_P1Proper_ElemFib_isTorsionSheaf_pushforward
import Definitions.hex_2b.hex_f0.Def_WeilConjectures_P1Proper_ElemFib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Torsion is preserved on the strictly local base change -/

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

theorem isTorsionSheaf_GO {F : SmallEtaleAbelianSheaf D.X} (hF : HenselPair.IsTorsionSheaf F) :
    HenselPair.IsTorsionSheaf
      ((smallEtalePushforward (πO D s)).obj ((smallEtalePullback (pO D s)).obj F)) :=
  WeilConjectures.P1Proper.ElemFib.isTorsionSheaf_pushforward _ (P1BaseChange.isTorsionSheaf_pullback _ hF)

end Steps

section Final

variable {A : Type} [CommRing A] (D : ElemFibData A)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A))

end Final

end WeilConjectures.P1Proper.ElemFib


