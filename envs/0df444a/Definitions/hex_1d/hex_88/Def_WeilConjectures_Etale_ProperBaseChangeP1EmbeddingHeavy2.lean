-- Prove2me | Definitions.hex_1d.hex_88.Def_WeilConjectures_Etale_ProperBaseChangeP1EmbeddingHeavy2
-- name    : WeilConjectures_Etale_ProperBaseChangeP1EmbeddingHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T18:56:18.343186+00:00
-- url     : https://prove2.me/theorems/1d8839e0-67b7-5dd6-9cd7-26ed9554e339
-- title:
--   Global sections of torsion sheaves on $\mathbb P^1$ over a henselian pair, from idempotent lifting
-- statement:
--   Let $(A,I)$ be a henselian pair with $A$ noetherian such that for every finite $\pi:Y\to\mathbb P^1_A$, restriction induces a bijection between idempotents of $\Gamma(Y,\mathcal O)$ and of $\Gamma(Y\times_{\mathbb P^1_A}\mathbb P^1_{A/I},\mathcal O)$. For every torsion sheaf $F$ on $\mathbb P^1_A$, $\Gamma(\mathbb P^1_A,F)\to\Gamma(\mathbb P^1_{A/I},F|)$ is bijective (`bijective_unitTop_P1_of_idempotentLifting`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 91.1 (tag 0A0B): for $f:X\to\operatorname{Spec}A$ proper over a henselian pair, $\Gamma(X,F)=\Gamma(X\times_A A/I,F|)$, p. 181. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_81.hex_81.Def_WeilConjectures_Etale_ProperBaseChangeP1EmbeddingHeavy1
import Definitions.hex_e8.hex_8b.Def_WeilConjectures_Etale_ProperBaseChangeP1Heavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Global sections of torsion sheaves on $\mathbb P^1$ over a henselian pair, from idempotent lifting -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.ProperBaseChangeP1

open WeilConjectures.Etale.HenselPair WeilConjectures.ProjLine

variable {X : Scheme.{u}}

theorem bijective_unitTop_P1_of_idempotentLifting {A : Type u} [CommRing A] (I : Ideal A) [IsNoetherianRing A]
    [HenselianRing A I] (hIdem : IdempotentLiftingHyp A I)
    (F : SmallEtaleAbelianSheaf (P1 A)) (hF : IsTorsionSheaf F) :
    Function.Bijective
      (((smallEtalePullbackPushforwardAdjunction (P1.bcMap A (A ⧸ I))).unit.app F).hom.app
        (op (topEtale _))) :=
  bijective_unitTop_P1 I hIdem (finitePushforwardEmbeddingP1Hyp A) F hF

end WeilConjectures.Etale.ProperBaseChangeP1


