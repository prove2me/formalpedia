-- Prove2me | Definitions.hex_05.hex_ec.Def_WeilConjectures_P1Proper_StalkClosedHeavy2
-- name    : WeilConjectures_P1Proper_StalkClosedHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:42:24.02234+00:00
-- url     : https://prove2.me/theorems/05ec0671-ac71-5f95-aae8-bf79c4cef3f5
-- title:
--   Proper base change for $\mathbb P^1$ at every geometric point
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. `stalkEquivP1_all`: for $A$ of finite type over a perfect field $K$, every torsion sheaf $F$ on $\mathbb P^1_A$ and every $q$, $(R^qp_*F)_{\bar s}\cong H^q(\mathbb P^1_\kappa,F|_{\mathbb P^1_\kappa})$.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.P1Proper.TorsorClass.torsorClassHyp` (imported as a statement).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 91.11 (tag 095T), proper base change, and its proof, p. 186–187. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 53.1 (tag 03Q9), p. 81. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1d.hex_42.Def_WeilConjectures_P1Proper_TorsorClass
import Theorems.hex_c0.hex_21.Thm_WeilConjectures_P1Proper_TorsorClass_torsorClassHyp
import Definitions.hex_81.hex_8c.Def_WeilConjectures_P1Proper_AssemblyFinalHeavy2
import Definitions.hex_52.hex_88.Def_WeilConjectures_P1Proper_StrictDescentAllHeavy3

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Proper base change for $\mathbb P^1$ at every geometric point -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.P1Proper.Assembly

open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.P1Proper.Torsor0A5G WeilConjectures.Etale.ProperBaseChangeP1

/-- `(R^q p_* F)_s̄ ≃ H^q(ℙ¹_κ, F|)` for a finite type algebra over a perfect field. -/
noncomputable def stalkEquivP1_all (K : Type) [Field K] [PerfectField K] {A : Type}
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A))
    (q : ℕ) (F : SmallEtaleAbelianSheaf (P1 A)) (hF : HenselPair.IsTorsionSheaf F) :
    ToType ((Scheme.pointSmallEtale s).sheafFiber.obj ((higherDirectImage (P1.π A) q).obj F)) ≃+
      Ext (freeSheaf (smallEtaleSiteTopology
          (P1 (OSh s ⧸ IsLocalRing.maximalIdeal (OSh s)))) (topEtale _))
        ((smallEtalePullback (iP1 (IsLocalRing.maximalIdeal (OSh s)))).obj
          ((smallEtalePullback (P1.bcMap A (OSh s))).obj F)) q :=
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  stalkEquivP1_of_torsor_esurj s (fun M _ ↦ WeilConjectures.P1Proper.TorsorClass.torsorClassHyp M)
    (WeilConjectures.P1Proper.StrictDescent.esurj0A48_OSh_all K) q F hF

end WeilConjectures.P1Proper.Assembly


