-- Prove2me | Definitions.hex_c1.hex_23.Def_WeilConjectures_HigherDirectImage_SpLccHeavy
-- name    : WeilConjectures_HigherDirectImage_SpLccHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:21:15.127383+00:00
-- url     : https://prove2.me/theorems/c123dd72-e95c-50c2-86af-88528eb6e6dc
-- title:
--   Finite stalks and bijective specializations give a finite locally constant sheaf
-- statement:
--   For geometric points $\bar s,\bar t$ of a scheme $S$ (separably closed fields), a morphism of points $\alpha:\bar t\to\bar s$ (a morphism of the fibre functors) is a specialization, with specialization maps $\mathrm{sp}_\alpha:F_{\bar s}\to F_{\bar t}$ on stalks. Let $S$ be locally noetherian and $F$ an abelian sheaf on $S_{\text{ét}}$ with finite stalks and all specialization maps bijective. Then $F$ is finite locally constant.
--
--   **Formalization Note.** This file uses the separately published statements `WeilConjectures.Etale.isFiniteLocallyConstant_of_etale_local` and `WeilConjectures.HigherDirectImage.Sp.exists_local_trivialization` (imported as statements).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 75.5 (tag 0GJ7), p. 133. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_15.hex_44.Def_FiniteFields_Etale_StratificationComplement
import Definitions.hex_64.hex_50.Def_WeilConjectures_Etale_EtalePointData
import Definitions.hex_b9.hex_0d.Def_WeilConjectures_Etale_HenselNoethStrict
import Definitions.hex_4f.hex_d0.Def_WeilConjectures_Etale_OShMap
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers
import Definitions.hex_97.hex_8b.Def_WeilConjectures_Etale_StalkPullbackUnit
import Definitions.hex_96.hex_93.Def_WeilConjectures_HigherDirectImage_SpConst
import Definitions.hex_ca.hex_44.Def_WeilConjectures_HigherDirectImage_SpLift
import Definitions.hex_35.hex_f2.Def_WeilConjectures_HigherDirectImage_SpOSh
import Definitions.hex_27.hex_d7.Def_WeilConjectures_HigherDirectImage_SpSection
import Theorems.hex_3d.hex_4e.Thm_WeilConjectures_Etale_isFiniteLocallyConstant_of_etale_local
import Theorems.hex_20.hex_75.Thm_WeilConjectures_HigherDirectImage_Sp_exists_local_trivialization

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finite stalks and bijective specializations give a finite locally constant sheaf -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Sp

open WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {S : Scheme.{u}} [IsLocallyNoetherian S] {F : SmallEtaleAbelianSheaf S}

theorem isFiniteLocallyConstant_of_sp (hfin : FiniteStalks F) (hsp : SpBijective F) :
    IsFiniteLocallyConstant F := by
  choose V g hg hx hF using WeilConjectures.HigherDirectImage.Sp.exists_local_trivialization hfin hsp
  exact WeilConjectures.Etale.isFiniteLocallyConstant_of_etale_local V g hx hF

end WeilConjectures.HigherDirectImage.Sp


