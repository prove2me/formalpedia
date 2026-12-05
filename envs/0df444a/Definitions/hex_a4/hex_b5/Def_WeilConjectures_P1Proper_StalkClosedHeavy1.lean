-- Prove2me | Definitions.hex_a4.hex_b5.Def_WeilConjectures_P1Proper_StalkClosedHeavy1
-- name    : WeilConjectures_P1Proper_StalkClosedHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:41:49.16162+00:00
-- url     : https://prove2.me/theorems/a4b58b94-2c17-5cb3-bbc1-6bb737fa4cdd
-- title:
--   Cohomology of $\mathbb P^1$ over a henselian local ring under the extension hypothesis
-- statement:
--   For a local ring $A$ with maximal ideal $\mathfrak m$ and residue field $\kappa$, $p:\mathbb P^1_A\to\operatorname{Spec}A$ is the projection and $i:\mathbb P^1_\kappa\to\mathbb P^1_A$ the closed fibre. For a local ring $A$ with residue field $\kappa$ and a morphism $f:X\to\operatorname{Spec}A$, $X_0=X\times_A\kappa$ denotes the closed fibre. `ESurj0A48 A` says: for every proper $X$ over $A$, every finite étale $U_0\to X_0$ is, up to isomorphism over $X_0$, the closed fibre of a finite étale $U\to X$. For $A$ noetherian henselian local with `ESurj0A48 A`, the restriction $H^q(\mathbb P^1_A,F)\to H^q(\mathbb P^1_\kappa,i^*F)$ is bijective for every torsion sheaf $F$ and every $q$.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.P1Proper.TorsorClass.torsorClassHyp` (imported as a statement).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 91.11 (tag 095T), proper base change, and its proof, p. 186–187. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 85.1 (tag 0A5G), p. 160. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 85.2 (tag 0A5H) and its proof, p. 161. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_10.hex_a0.Def_WeilConjectures_ArtinApprox_SepReduction
import Definitions.hex_e9.hex_b7.Def_WeilConjectures_P1Proper_StrictDescentProper
import Definitions.hex_1d.hex_42.Def_WeilConjectures_P1Proper_TorsorClass
import Theorems.hex_c0.hex_21.Thm_WeilConjectures_P1Proper_TorsorClass_torsorClassHyp
import Definitions.hex_d2.hex_7a.Def_WeilConjectures_P1Proper_AssemblyFinalHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Cohomology of $\mathbb P^1$ over a henselian local ring under the extension hypothesis -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.P1Proper.Assembly

open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.P1Proper.Torsor0A5G WeilConjectures.Etale.ProperBaseChangeP1

theorem bijective_res_P1_of_esurj {A : Type} [CommRing A] [IsNoetherianRing A]
    [HenselianLocalRing A] (hE : ESurj0A48 A) (q : ℕ) (F : SmallEtaleAbelianSheaf (P1 A))
    (hF : HenselPair.IsTorsionSheaf F) :
    Function.Bijective (GabberAffine.res (iP1 (IsLocalRing.maximalIdeal A)) F q) :=
  bijective_res_P1_of_torsor_esurj (fun M _ ↦ WeilConjectures.P1Proper.TorsorClass.torsorClassHyp M) hE q F hF

end WeilConjectures.P1Proper.Assembly


