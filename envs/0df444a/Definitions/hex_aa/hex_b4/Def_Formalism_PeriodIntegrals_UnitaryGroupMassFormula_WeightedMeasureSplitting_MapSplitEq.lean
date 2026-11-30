-- Prove2me | Definitions.hex_aa.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_MapSplitEq
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_MapSplitEq
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T12:33:48.755256+00:00
-- url     : https://prove2.me/theorems/aab4735b-79ed-42af-bea7-1f28ff457cdd
-- title:
--   Map Split Eq
-- statement:
--   Definitions and structural lemmas for Map Split Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeightedMeasureSplitting/MapSplitEq.lean

import Mathlib
import Definitions.hex_93.hex_77.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_ContSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.UnitaryGroupMassFormula.MeasWCore
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures NumberField IsDedekindDomain MeasureTheory
open scoped TensorProduct
end PI.UnitaryGroupMassFormula.MeasWCore


