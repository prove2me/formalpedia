-- Prove2me | Definitions.hex_60.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvcPowRight
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvcPowRight
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T03:35:04.641504+00:00
-- url     : https://prove2.me/theorems/60965736-030b-5e7a-a812-c3f8a651cad3
-- title:
--   Evc Pow Right
-- statement:
--   Definitions and structural lemmas for Evc Pow Right, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvcPowRight.lean

import Mathlib
import Definitions.hex_90.hex_80.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsTjCorrDiagModel
import Definitions.hex_a6.hex_6c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_IsStableFlag
import Definitions.hex_31.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleProdIsoOfPowIsoBirigidified
import Definitions.hex_16.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicEqZeroOfFpqc
import Definitions.hex_84.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomFactorsThroughMulN
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.UPel.HT.ES.KerFin
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {b : Base D R} {N : ℕ}
end GlobalTheory.UPel.HT.ES.KerFin


