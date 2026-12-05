-- Prove2me | Definitions.hex_d2.hex_7a.Def_WeilConjectures_P1Proper_AssemblyFinalHeavy1
-- name    : WeilConjectures_P1Proper_AssemblyFinalHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:39:53.210153+00:00
-- url     : https://prove2.me/theorems/d27a4d0b-e1f4-5a56-acd0-eff2d50bc009
-- title:
--   Cohomology of $\mathbb P^1$ over a henselian local ring and of its closed fibre
-- statement:
--   For a local ring $A$ with maximal ideal $\mathfrak m$ and residue field $\kappa$, $p:\mathbb P^1_A\to\operatorname{Spec}A$ is the projection and $i:\mathbb P^1_\kappa\to\mathbb P^1_A$ the closed fibre. `TorsorClassHyp M` says that there are maps $\mathrm{cl}_X$ from finite étale $M$-torsors over $X$ to $H^1(X,M)$, for all schemes $X$, which are surjective, vanish exactly on the torsors with a section, and are compatible with pullback along equivariant cartesian squares (Lean `TorsorClass`). For a local ring $A$ with residue field $\kappa$ and a morphism $f:X\to\operatorname{Spec}A$, $X_0=X\times_A\kappa$ denotes the closed fibre. `ESurj0A48 A` says: for every proper $X$ over $A$, every finite étale $U_0\to X_0$ is, up to isomorphism over $X_0$, the closed fibre of a finite étale $U\to X$. For $A$ noetherian henselian local, if `TorsorClassHyp M` holds for every finite $M$ and `ESurj0A48 A`, then for every torsion sheaf $F$ on $\mathbb P^1_A$ and every $q$ the restriction $H^q(\mathbb P^1_A,F)\to H^q(\mathbb P^1_\kappa,i^*F)$ is bijective.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.P1Proper.Assembly.closedFibreVanishingDeg1_of_P1` (imported as a statement).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 91.11 (tag 095T), proper base change, and its proof, p. 186–187. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 85.2 (tag 0A5H) and its proof, p. 161. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_95.hex_57.Def_WeilConjectures_P1Proper_AssemblyVanish
import Theorems.hex_1d.hex_90.Thm_WeilConjectures_P1Proper_Assembly_closedFibreVanishingDeg1_of_P1
import Definitions.hex_fd.hex_0f.Def_WeilConjectures_Etale_P1BaseChangeP1OnlyHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Cohomology of $\mathbb P^1$ over a henselian local ring and of its closed fibre -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.P1Proper.Assembly

open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.P1Proper.Torsor0A5G WeilConjectures.Etale.ProperBaseChangeP1

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

theorem bijective_res_P1_of_torsor_esurj {A : Type} [CommRing A] [IsNoetherianRing A]
    [HenselianLocalRing A] (hT : ∀ (M : Ab.{1}) [Finite M], TorsorClassHyp M)
    (hE : ESurj0A48 A) (q : ℕ) (F : SmallEtaleAbelianSheaf (P1 A))
    (hF : HenselPair.IsTorsionSheaf F) :
    Function.Bijective (GabberAffine.res (iP1 (IsLocalRing.maximalIdeal A)) F q) :=
  P1BaseChange.bijective_res_P1_of_deg1 (closedFibreVanishingDeg1_of_P1 hT hE) q F hF

end WeilConjectures.P1Proper.Assembly


