-- Prove2me | Definitions.hex_95.hex_d5.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ChartMatrices
-- name    : Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ChartMatrices
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T09:58:22.012243+00:00
-- url     : https://prove2.me/theorems/95d57f86-e05b-54e2-aaaf-1c14d2f4e13b
-- title:
--   Chart Matrices
-- statement:
--   Definitions and structural lemmas for Chart Matrices, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ChartMatrices.lean

import Mathlib
import Definitions.hex_af.hex_cd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsDerAt0
import Definitions.hex_5e.hex_e0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_IsFractionRingOfIntegers
import Definitions.hex_74.hex_4c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FreeOfFg
import Definitions.hex_1f.hex_b8.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GdChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
open scoped Matrix
noncomputable section
namespace PositivityTheory.Xgn.TestGroupPoint
section Pt
variable {C O : Type} [Field C] [CommRing O] [Algebra O C] {E : Type} [Field E] [NumberField E]
  {c : E ≃+* E} {κ : O} {N : ℕ}
  {V Ω' : Type} [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V]
  [AddCommGroup Ω'] [Module C Ω'] [Module O Ω'] [IsScalarTower O C Ω']
end Pt
end PositivityTheory.Xgn.TestGroupPoint


