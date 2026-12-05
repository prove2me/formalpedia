-- Prove2me | Definitions.hex_74.hex_46.Def_WeilConjectures_P1Proper_ElemFibAllHeavy
-- name    : WeilConjectures_P1Proper_ElemFibAllHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:58:10.311159+00:00
-- url     : https://prove2.me/theorems/7446ad92-1f43-57e2-a72f-3559f947fed7
-- title:
--   Proper base change for elementary fibrations at every geometric point
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An elementary fibration over $A$ (Lean `ElemFibData A`) is a scheme $X$ with $f:X\to\operatorname{Spec}A$ and a finite morphism $\pi:X\to\mathbb P^1_A$ with $f=p\circ\pi$; $X_O=X\times_AO^{sh}$, with $p_O:X_O\to X$ and $\pi_O:X_O\to\mathbb P^1_{O^{sh}}$, and $X_0=X_O\times_{\mathbb P^1_{O^{sh}}}\mathbb P^1_\kappa$, with $i_0:X_0\to X_O$. `stalkEquivElemFib_all`: for $A$ of finite type over a perfect field $K$ and every torsion sheaf $F$ on $X$, $(R^qf_*F)_{\bar s}\cong H^q(X_0,F|_{X_0})$ for every $q$ and every geometric point $\bar s$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 91.11 (tag 095T), proper base change, and its proof, p. 186–187. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemmas 91.8 and 91.9 (tags 0A4D, 0A4E), p. 185. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_29.hex_cd.Def_WeilConjectures_P1Proper_ElemFibHeavy6
import Definitions.hex_52.hex_88.Def_WeilConjectures_P1Proper_StrictDescentAllHeavy3

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Proper base change for elementary fibrations at every geometric point -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.P1Proper.ElemFib

open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.Etale.ProperBaseChangeP1 WeilConjectures.P1Proper.Torsor0A5G

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {A : Type} [CommRing A] (D : ElemFibData A)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A))

/-- `(R^q f_* F)_s̄ ≃ H^q(X_0, F|)` for an elementary fibration over a finite type algebra over a perfect field. -/
def stalkEquivElemFib_all (K : Type) [Field K] [PerfectField K] [Algebra K A]
    [Algebra.FiniteType K A] (q : ℕ)
    (F : SmallEtaleAbelianSheaf D.X) (hF : HenselPair.IsTorsionSheaf F) :
    ToType ((Scheme.pointSmallEtale s).sheafFiber.obj ((higherDirectImage D.f q).obj F)) ≃+
      Ext (freeSheaf (smallEtaleSiteTopology (X0 D s)) (topEtale _))
        ((smallEtalePullback (i0 D s)).obj ((smallEtalePullback (pO D s)).obj F)) q :=
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  stalkEquivElemFib_of_esurj D s
    (WeilConjectures.P1Proper.StrictDescent.esurj0A48_OSh_all (s := s) K) q F hF

end WeilConjectures.P1Proper.ElemFib


