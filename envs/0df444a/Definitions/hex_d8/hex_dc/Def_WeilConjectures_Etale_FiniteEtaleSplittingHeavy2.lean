-- Prove2me | Definitions.hex_d8.hex_dc.Def_WeilConjectures_Etale_FiniteEtaleSplittingHeavy2
-- name    : WeilConjectures_Etale_FiniteEtaleSplittingHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:29:11.088676+00:00
-- url     : https://prove2.me/theorems/d8dcf2aa-25a0-5a33-b997-0ce74efac50d
-- title:
--   Pushforward along a finite étale morphism preserves finite locally constant sheaves
-- statement:
--   For $\pi:Y\to X$ finite étale and $G$ finite locally constant on $Y_{ét}$, $\pi_*G$ is finite locally constant (`isFiniteLocallyConstant_pushforward_finiteEtale`); in particular $\pi_*\underline M$ for a finite abelian group $M$. This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.3 (tag 095B): pushforward along a finite étale morphism preserves (finite) locally constant sheaves, p. 100. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_95.hex_1f.Thm_WeilConjectures_Etale_exists_splitCover_nbhd
import Theorems.hex_3d.hex_4e.Thm_WeilConjectures_Etale_isFiniteLocallyConstant_of_etale_local
import Theorems.hex_f5.hex_c9.Thm_WeilConjectures_Etale_isFiniteLocallyConstant_pushforward_split
import Definitions.hex_ed.hex_85.Def_WeilConjectures_Etale_FiniteBaseChangeHeavy
import Definitions.hex_1f.hex_16.Def_WeilConjectures_Etale_FiniteEtaleSplitting

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pushforward along a finite étale morphism preserves finite locally constant sheaves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}}

theorem isFiniteLocallyConstant_pushforward_finiteEtale (π : Y ⟶ X) [Etale π] [IsFinite π]
    {G : SmallEtaleAbelianSheaf Y} (hG : IsFiniteLocallyConstant G) :
    IsFiniteLocallyConstant ((smallEtalePushforward π).obj G) := by
  choose V g hg hx S using fun x ↦ exists_splitCover_nbhd π x
  refine isFiniteLocallyConstant_of_etale_local V g hx (fun x ↦ ?_)
  refine (isFiniteLocallyConstant_iso ((bcIso (IsPullback.of_hasPullback π (g x))).app G)).mpr ?_
  exact isFiniteLocallyConstant_pushforward_split (S x).some
    (isFiniteLocallyConstant_pullback _ hG)

theorem isFiniteLocallyConstant_pushforward_constant (π : Y ⟶ X) [Etale π] [IsFinite π]
    (M : Ab.{u + 1}) [Finite (ToType M)] :
    IsFiniteLocallyConstant ((smallEtalePushforward π).obj
      ((constantSheaf (smallEtaleSiteTopology Y) Ab.{u + 1}).obj M)) :=
  isFiniteLocallyConstant_pushforward_finiteEtale π (isFiniteLocallyConstant_constant Y M)

end WeilConjectures.Etale


