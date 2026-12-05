-- Prove2me | Definitions.hex_81.hex_8c.Def_WeilConjectures_P1Proper_AssemblyFinalHeavy2
-- name    : WeilConjectures_P1Proper_AssemblyFinalHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:39:28.60499+00:00
-- url     : https://prove2.me/theorems/818c1198-8159-5967-8fe8-baf77f97a5e3
-- title:
--   Stalks of $R^qp_*$ on $\mathbb P^1$ under the torsor and extension hypotheses
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. `TorsorClassHyp M` says that there are maps $\mathrm{cl}_X$ from finite étale $M$-torsors over $X$ to $H^1(X,M)$, for all schemes $X$, which are surjective, vanish exactly on the torsors with a section, and are compatible with pullback along equivariant cartesian squares (Lean `TorsorClass`). `stalkEquivP1_of_torsor_esurj`: for $A$ noetherian, if `TorsorClassHyp M` holds for every finite $M$ and `ESurj0A48` holds for $O^{sh}$, then for every torsion sheaf $F$ on $\mathbb P^1_A$ and every $q$, $(R^qp_*F)_{\bar s}\cong H^q(\mathbb P^1_\kappa,F|_{\mathbb P^1_\kappa})$ (additive isomorphism).
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.P1Proper.Assembly.closedFibreVanishingDeg1_of_P1` (imported as a statement).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 91.11 (tag 095T), proper base change, and its proof, p. 186–187. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 53.1 (tag 03Q9), p. 81. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_95.hex_57.Def_WeilConjectures_P1Proper_AssemblyVanish
import Theorems.hex_1d.hex_90.Thm_WeilConjectures_P1Proper_Assembly_closedFibreVanishingDeg1_of_P1
import Definitions.hex_54.hex_cb.Def_WeilConjectures_Etale_P1BaseChangeP1OnlyHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stalks of $R^qp_*$ on $\mathbb P^1$ under the torsor and extension hypotheses -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.P1Proper.Assembly

open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.P1Proper.Torsor0A5G WeilConjectures.Etale.ProperBaseChangeP1

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

/-- `(R^q p_* F)_s̄ ≃ H^q(ℙ¹_κ, F|)` under the torsor and extension hypotheses. -/
noncomputable def stalkEquivP1_of_torsor_esurj {A : Type} [CommRing A] [IsNoetherianRing A]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A))
    (hT : ∀ (M : Ab.{1}) [Finite M], TorsorClassHyp M) (hE : ESurj0A48 (OSh s))
    (q : ℕ) (F : SmallEtaleAbelianSheaf (P1 A)) (hF : HenselPair.IsTorsionSheaf F) :
    ToType ((Scheme.pointSmallEtale s).sheafFiber.obj ((higherDirectImage (P1.π A) q).obj F)) ≃+
      Ext (freeSheaf (smallEtaleSiteTopology
          (P1 (OSh s ⧸ IsLocalRing.maximalIdeal (OSh s)))) (topEtale _))
        ((smallEtalePullback (iP1 (IsLocalRing.maximalIdeal (OSh s)))).obj
          ((smallEtalePullback (P1.bcMap A (OSh s))).obj F)) q :=
  haveI : IsNoetherianRing (OSh s) := WeilConjectures.Etale.HenselNoeth.isNoetherianRing_OSh s
  P1BaseChange.stalkEquivP1_of_deg1 s (closedFibreVanishingDeg1_of_P1 hT hE) q F hF

end WeilConjectures.P1Proper.Assembly


