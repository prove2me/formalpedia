-- Prove2me | Definitions.hex_cb.hex_bd.Def_WeilConjectures_Etale_P1BaseChangeHeavy
-- name    : WeilConjectures_Etale_P1BaseChangeHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:07:33.784092+00:00
-- url     : https://prove2.me/theorems/cbbd9573-05f9-5fd1-b497-25ef7590108a
-- title:
--   Gabber's affine theorem on the projective line over a henselian pair
-- statement:
--   Let $(A,I)$ be a henselian pair with $A$ noetherian. Assume the idempotent lifting hypothesis (for every finite $\pi:Y\to\mathbb P^1_A$, restriction induces a bijection between idempotents of $\Gamma(Y,\mathcal O)$ and of $\Gamma(Y\times_{\mathbb P^1_A}\mathbb P^1_{A/I},\mathcal O)$) and the vanishing hypothesis (for every injective sheaf $J$ on $\mathbb P^1_A$, every $n\ne0$ and every $q$, $H^{q+1}(\mathbb P^1_{A/I},i^{*}J[n])=0$, where $J[n]$ is the $n$-torsion of $J$ and $i:\mathbb P^1_{A/I}\to\mathbb P^1_A$). For every torsion sheaf $F$ on $\mathbb P^1_A$ and every $q$, restriction $H^q(\mathbb P^1_A,F)\to H^q(\mathbb P^1_{A/I},F|)$ is bijective (`bijective_res_P1`, with the resulting isomorphism `resEquivP1`); in particular for $A$ henselian local and its maximal ideal (`bijective_res_P1_local`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 91.3 (tag 0A3S): proper base change over a henselian local ring, p. 182. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_7b.hex_bf.Thm_WeilConjectures_Etale_GabberAffine_bijective_res_zero_of_unit
import Theorems.hex_e9.hex_8d.Thm_WeilConjectures_Etale_LambdaInj_killsTorsionClasses
import Theorems.hex_a1.hex_50.Thm_WeilConjectures_Etale_P1BaseChange_killsRestrictedTorsionClasses_P1
import Theorems.hex_64.hex_d8.Thm_WeilConjectures_Gabber_bijective_res_of_gabber
import Definitions.hex_09.hex_bb.Def_WeilConjectures_Etale_GabberRestrictionHeavy1
import Definitions.hex_1d.hex_88.Def_WeilConjectures_Etale_ProperBaseChangeP1EmbeddingHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Gabber's affine theorem on the projective line over a henselian pair -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.P1BaseChange

open WeilConjectures.Etale.HenselPair WeilConjectures.ProjLine
open WeilConjectures.Etale.ProperBaseChangeP1 WeilConjectures.Etale.LambdaInj

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

variable (A : Type u) [CommRing A] (I : Ideal A)

variable {A I}

theorem bijective_res_P1 [IsNoetherianRing A] [HenselianRing A I]
    (hIdem : IdempotentLiftingHyp A I) (hV : ClosedFibreVanishing A I) (q : ℕ)
    (F : SmallEtaleAbelianSheaf (P1 A)) (hF : IsTorsionSheaf F) :
    Function.Bijective (GabberAffine.res (iP1 I) F q) :=
  WeilConjectures.Gabber.bijective_res_of_gabber (smallEtalePullback (iP1 I)) (GabberAffine.tau (iP1 I))
    IsTorsionSheaf (fun m _ _ hF' ↦ GabberAffine.isTorsionSheaf_cokernel m hF')
    (fun F hF ↦ WeilConjectures.Etale.GabberAffine.bijective_res_zero_of_unit _ F
      (bijective_unitTop_P1_of_idempotentLifting I hIdem F hF))
    (killsTorsionClasses (P1 A)) (killsRestrictedTorsionClasses_P1 hV) q F hF

/-- The restriction isomorphism on cohomology from the projective line to its closed fibre. -/
def resEquivP1 [IsNoetherianRing A] [HenselianRing A I]
    (hIdem : IdempotentLiftingHyp A I) (hV : ClosedFibreVanishing A I) (q : ℕ)
    (F : SmallEtaleAbelianSheaf (P1 A)) (hF : IsTorsionSheaf F) :
    Ext (freeSheaf (smallEtaleSiteTopology (P1 A)) (topEtale _)) F q ≃+
      Ext (freeSheaf (smallEtaleSiteTopology (P1 (A ⧸ I))) (topEtale _))
        ((smallEtalePullback (iP1 I)).obj F) q :=
  AddEquiv.ofBijective (GabberAffine.res (iP1 I) F q) (bijective_res_P1 hIdem hV q F hF)

theorem bijective_res_P1_local [IsNoetherianRing A] [HenselianLocalRing A]
    (hIdem : IdempotentLiftingHyp A (IsLocalRing.maximalIdeal A))
    (hV : ClosedFibreVanishing A (IsLocalRing.maximalIdeal A)) (q : ℕ)
    (F : SmallEtaleAbelianSheaf (P1 A)) (hF : IsTorsionSheaf F) :
    Function.Bijective (GabberAffine.res (iP1 (IsLocalRing.maximalIdeal A)) F q) :=
  bijective_res_P1 hIdem hV q F hF

end WeilConjectures.Etale.P1BaseChange


