-- Prove2me | Definitions.hex_ea.hex_55.Def_WeilConjectures_Etale_TraceFlatRealization
-- name    : WeilConjectures_Etale_TraceFlatRealization
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T08:59:22.907407+00:00
-- url     : https://prove2.me/theorems/ea55a3bf-bcc8-5af8-bc8b-f23aad30c449
-- title:
--   Base change of étale objects is cartesian
-- statement:
--   For $f:X\to Y$ and a morphism $k:W\to U$ of étale $Y$-objects, the square formed by $W\times_YX\to U\times_YX$ and $k$ is cartesian (`isPullback_baseChangeMap`).
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_15.hex_44.Def_FiniteFields_Etale_StratificationComplement
import Definitions.hex_76.hex_97.Def_WeilConjectures_Etale_Cech
import Definitions.hex_be.hex_6d.Def_WeilConjectures_Etale_FiniteEtaleAlgebraSplitting
import Definitions.hex_1f.hex_16.Def_WeilConjectures_Etale_FiniteEtaleSplitting
import Definitions.hex_a0.hex_d2.Def_WeilConjectures_Etale_LocallyConstantFunctionsComplement
import Definitions.hex_e2.hex_4a.Def_WeilConjectures_Etale_ProEtaleLimitKanExtension
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers
import Definitions.hex_0d.hex_17.Def_WeilConjectures_Etale_TraceFlatIntrinsic
import Definitions.hex_b6.hex_f1.Def_WeilConjectures_Etale_TraceFlatLocalFactor
import Definitions.hex_37.hex_8a.Def_WeilConjectures_Etale_TraceFlatLocalSections
import Definitions.hex_22.hex_f2.Def_WeilConjectures_Etale_TraceFlatNormalization
import Definitions.hex_97.hex_2c.Def_WeilConjectures_Etale_TraceFlatPiece
import Definitions.hex_f2.hex_d6.Def_WeilConjectures_Etale_TraceFlatWeightedStalk
import Definitions.hex_11.hex_34.Def_WeilConjectures_TraceFormula_FinitenessTraceBasic
import Definitions.hex_05.hex_4e.Def_WeilConjectures_Etale_TraceFlatGluing
import Definitions.hex_a8.hex_db.Def_WeilConjectures_TraceFormula_FinitenessTrace
import Definitions.hex_3a.hex_c5.Def_WeilConjectures_TraceFormula_FinitenessTraceLocal

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Base change of étale objects is cartesian -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.TraceFlat

variable {X Y : Scheme.{0}} (f : X ⟶ Y)

local notation "Q" => smallEtaleBaseChange f

set_option backward.isDefEq.respectTransparency.types false in
theorem isPullback_baseChangeMap {U W : Y.Etale} (k : W ⟶ U) :
    IsPullback ((Q).map k).left (pullback.fst W.hom f) (pullback.fst U.hom f) k.left := by
  let z := ((Q).map k).left
  have h₁ : z ≫ pullback.snd U.hom f = pullback.snd W.hom f := ProLim.bc_map_snd f k
  have h₂ : k.left ≫ U.hom = W.hom := MorphismProperty.Over.w k
  have outer : IsPullback (z ≫ pullback.snd U.hom f) (pullback.fst W.hom f)
      f (k.left ≫ U.hom) :=
    h₁.symm ▸ h₂.symm ▸ (IsPullback.of_hasPullback W.hom f).flip
  exact outer.of_right (ProLim.bc_map_fst f k) (IsPullback.of_hasPullback U.hom f).flip

variable [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]
  (F : SmallEtaleAbelianSheaf Y)


end WeilConjectures.Etale.TraceFlat


