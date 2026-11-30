-- Prove2me | Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMeasWPrescribed
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMeasWPrescribed
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T13:07:02.519074+00:00
-- url     : https://prove2.me/theorems/81a83dcd-7155-511e-8c17-ff8f719b670e
-- title:
--   Exists Meas WPrescribed
-- statement:
--   Definitions and structural lemmas for Exists Meas WPrescribed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsMeasWPrescribed.lean

import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_5a.hex_5d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_HermitianMeasureSplitting
import Definitions.hex_bd.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsHaarMapProdEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal
namespace GlobalTheory.St.MeasWord
end GlobalTheory.St.MeasWord


