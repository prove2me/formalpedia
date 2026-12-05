-- Prove2me | Definitions.hex_64.hex_00.Def_WeilConjectures_Etale_FiniteStrataStratificationHeavy1
-- name    : WeilConjectures_Etale_FiniteStrataStratificationHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:52:59.670647+00:00
-- url     : https://prove2.me/theorems/6400f3ff-b705-5348-bf56-30b3c7904991
-- title:
--   A constructible stratification over which an étale morphism is finite
-- statement:
--   For $j:U\to X$ étale, separated and quasi-compact with $X$ noetherian, there is a constructible étale stratification of $X$ by immersions $S_i\to X$ with $U\times_XS_i\to S_i$ finite (`exists_stratification_isFinite`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 72.1 (tag 03S0): partition of $X$ over whose parts an étale $U\to X$ becomes finite, p. 120. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_4d.hex_e6.Thm_WeilConjectures_Etale_finiteStrata_of_closeds

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A constructible stratification over which an étale morphism is finite -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology FiniteFields.Etale

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {U X : Scheme.{u}} (j : U ⟶ X)

variable [Etale j] [IsSeparated j] [QuasiCompact j]

theorem exists_stratification_isFinite [IsNoetherian X] :
    ∃ S : ConstructibleEtaleStratification X, ∀ i, IsFinite (pullback.snd j (S.map i)) := by
  obtain ⟨ι, hι, T, t, hi, hf, hd, hu⟩ := finiteStrata_of_closeds j ⊤
  exact ⟨{
    ι := ι
    stratum := T
    map := t
    map_isImmersion := hi
    range_constructible' := fun i ↦ isConstructible_of_isLocallyClosed (t i).isLocallyClosed_range
    pairwise_disjoint' := hd
    iUnion_range' := hu }, hf⟩

end WeilConjectures.Etale


