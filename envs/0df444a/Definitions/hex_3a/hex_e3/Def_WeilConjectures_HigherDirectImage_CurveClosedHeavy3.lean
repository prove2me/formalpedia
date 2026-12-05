-- Prove2me | Definitions.hex_3a.hex_e3.Def_WeilConjectures_HigherDirectImage_CurveClosedHeavy3
-- name    : WeilConjectures_HigherDirectImage_CurveClosedHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:59:05.175067+00:00
-- url     : https://prove2.me/theorems/3ae31cc3-729c-5039-abde-b1a322a16cf4
-- title:
--   Stalks of an elementary fibration by restrictions
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An elementary fibration over $A$ (Lean `ElemFibData A`) is a scheme $X$ with $f:X\to\operatorname{Spec}A$ and a finite morphism $\pi:X\to\mathbb P^1_A$ with $f=p\circ\pi$; $X_O=X\times_AO^{sh}$, with $p_O:X_O\to X$ and $\pi_O:X_O\to\mathbb P^1_{O^{sh}}$, and $X_0=X_O\times_{\mathbb P^1_{O^{sh}}}\mathbb P^1_\kappa$, with $i_0:X_0\to X_O$. `stalkEquivElemFibRes`: $(R^qf_*F)_{\bar s}\cong H^q(X_0,i_0^*p_O^*F)$, the composite of the stalk identification with $H^q(X_O,p_O^*F)$ and `resI0Equiv`.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 53.1 (tag 03Q9), p. 81. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 91.11 (tag 095T), proper base change, and its proof, p. 186–187. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_29.hex_25.Def_WeilConjectures_HigherDirectImage_CurveClosedHeavy2
import Definitions.hex_3f.hex_cd.Def_WeilConjectures_P1Proper_ElemFibHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stalks of an elementary fibration by restrictions -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Closed

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.ElemFib WeilConjectures.Etale.GabberAffine WeilConjectures.HigherDirectImage.Res WeilConjectures.Etale.ProperBaseChangeP1

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Res

variable {A : Type} [CommRing A] (D : ElemFibData A)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A))

/-- `(R^q f_* F)_s̄ ≃ H^q(X_0, F|)` through restrictions. -/
def stalkEquivElemFibRes (K : Type) [Field K] [PerfectField K] [Algebra K A]
    [Algebra.FiniteType K A] (q : ℕ) (F : SmallEtaleAbelianSheaf D.X)
    (hF : HenselPair.IsTorsionSheaf F) :
    ToType ((Scheme.pointSmallEtale s).sheafFiber.obj ((higherDirectImage D.f q).obj F)) ≃+
      Ext (freeSheaf (smallEtaleSiteTopology (X0 D s)) (topEtale _))
        ((smallEtalePullback (i0 D s)).obj ((smallEtalePullback (pO D s)).obj F)) q :=
  (stalkEquivXO D s q F).trans (resI0Equiv D s K q F hF)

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

end ClosedSp

end WeilConjectures.HigherDirectImage.Closed


