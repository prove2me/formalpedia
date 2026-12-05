-- Prove2me | Definitions.hex_eb.hex_3e.Def_WeilConjectures_Etale_FiniteEtaleSplittingHeavy1
-- name    : WeilConjectures_Etale_FiniteEtaleSplittingHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:28:55.716986+00:00
-- url     : https://prove2.me/theorems/eb3e2e77-ffa7-5dd6-a8f7-05dab62004df
-- title:
--   Extension by zero along a finite étale morphism preserves finite locally constant sheaves
-- statement:
--   For $\pi:Y\to X$ finite étale, $\pi_!$ sends finite locally constant sheaves to finite locally constant sheaves (`shriekPreservesFLC_finiteEtale`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 70.7 (tag 03S7): $j_!\to j_*$ is an isomorphism for $j$ finite étale, p. 116. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_95.hex_1f.Thm_WeilConjectures_Etale_exists_splitCover_nbhd
import Theorems.hex_3d.hex_4e.Thm_WeilConjectures_Etale_isFiniteLocallyConstant_of_etale_local
import Theorems.hex_95.hex_4b.Thm_WeilConjectures_Etale_shriekPreservesFLC_split
import Definitions.hex_1f.hex_16.Def_WeilConjectures_Etale_FiniteEtaleSplitting

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extension by zero along a finite étale morphism preserves finite locally constant sheaves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}}

theorem shriekPreservesFLC_finiteEtale (π : Y ⟶ X) [Etale π] [IsFinite π] :
    ShriekPreservesFLC π := by
  intro G hG
  choose V g hg hx S using fun x ↦ exists_splitCover_nbhd π x
  refine isFiniteLocallyConstant_of_etale_local V g hx (fun x ↦ ?_)
  refine (isFiniteLocallyConstant_iso ((shriekBaseChangeIso π (g x)).app G)).mpr ?_
  exact shriekPreservesFLC_split (S x).some _ (isFiniteLocallyConstant_pullback _ hG)

end WeilConjectures.Etale


