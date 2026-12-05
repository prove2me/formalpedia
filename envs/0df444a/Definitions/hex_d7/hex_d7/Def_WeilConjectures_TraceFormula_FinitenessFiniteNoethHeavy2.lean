-- Prove2me | Definitions.hex_d7.hex_d7.Def_WeilConjectures_TraceFormula_FinitenessFiniteNoethHeavy2
-- name    : WeilConjectures_TraceFormula_FinitenessFiniteNoethHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:55:02.196752+00:00
-- url     : https://prove2.me/theorems/d7d7f8c7-5885-5a56-b6b5-95d8a06bfd07
-- title:
--   Stratifications for finite pushforwards
-- statement:
--   Under `GenericPushforwardLcc`, for $\pi$ finite onto a noetherian $X$ and $G$ constructible torsion, $\pi_*G$ is finite locally constant on the strata of some stratification (`exists_stratification_pushforward_finite_of_generic`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_56.hex_c1.Thm_WeilConjectures_TraceFormula_Finiteness_exists_generic_stratum_pushforward
import Definitions.hex_77.hex_68.Def_WeilConjectures_TraceFormula_FinitenessFiniteNoethHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stratifications for finite pushforwards -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

theorem exists_stratification_pushforward_finite_of_generic (hgen : GenericPushforwardLcc.{u})
    {X Y : Scheme.{u}} [IsNoetherian X] (π : Y ⟶ X) [IsFinite π]
    {G : SmallEtaleAbelianSheaf Y} (hG : IsConstructibleTorsion G) :
    ∃ S : ConstructibleEtaleStratification X,
      ∀ k, IsFiniteLocallyConstant ((smallEtalePullback (S.map k)).obj
        ((smallEtalePushforward π).obj G)) :=
  exists_stratification_of_generic (WeilConjectures.TraceFormula.Finiteness.exists_generic_stratum_pushforward hgen π hG)

end WeilConjectures.TraceFormula.Finiteness


