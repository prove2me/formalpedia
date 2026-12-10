-- Prove2me | Definitions.hex_86.hex_79.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowTwUHolds
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowTwUHolds
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T15:57:51.100304+00:00
-- url     : https://prove2.me/theorems/867939c4-a681-5f8e-aa6d-9e6e1feda4c4
-- title:
--   Row Tw UHolds
-- statement:
--   Definitions and structural lemmas for Row Tw UHolds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RowTwUHolds.lean

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HasPartAnd
import Definitions.hex_30.hex_91.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryWeightModels
import Definitions.hex_0c.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwoRGLeKOfSize
import Definitions.hex_90.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CapLeWidth
import Definitions.hex_9e.hex_0b.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_LocalBoundElevenComparison
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Theorems.hex_45.hex_34.Thm_Formalism_BasicNotions_nuD_rows
import Theorems.hex_c7.hex_6c.Thm_Formalism_BasicNotions_nuRowOK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Ker Formalism.L2.Forms GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.Svd NumberField IsDedekindDomain
namespace GlobalTheory.Svd
noncomputable def entStd (D : D7) : Formalism.MainNotions.OrbitPlaces.Ent D := ⟨nuD D, nuRowOK D, nuD_rows D, 0, 0, 0, 0⟩
end GlobalTheory.Svd


