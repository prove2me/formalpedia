-- Prove2me | Definitions.hex_ad.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridConductorIdealCMIsCoprimeHalfDifferent
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridConductorIdealCMIsCoprimeHalfDifferent
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T13:47:25.773884+00:00
-- url     : https://prove2.me/theorems/ad9da748-fed8-59e7-a2d6-e501d2b55360
-- title:
--   Grid Conductor Ideal CMIs Coprime Half Different
-- statement:
--   Definitions and structural lemmas for Grid Conductor Ideal CMIs Coprime Half Different, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridConductorIdealCMIsCoprimeHalfDifferent.lean

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_b8.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeDvdAbsNormHalfDifferent
import Definitions.hex_dc.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CondEIsCoprimeHalfDifferent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open GlobalTheory.ChiGrid GlobalTheory.FunObj.SqNum
namespace GlobalTheory.FunObj.StdDatum.HalfDiff
end GlobalTheory.FunObj.StdDatum.HalfDiff


