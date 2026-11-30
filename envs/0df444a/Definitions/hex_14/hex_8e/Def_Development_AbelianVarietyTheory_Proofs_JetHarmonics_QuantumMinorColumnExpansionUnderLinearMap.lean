-- Prove2me | Definitions.hex_14.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuantumMinorColumnExpansionUnderLinearMap
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuantumMinorColumnExpansionUnderLinearMap
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T12:39:29.087663+00:00
-- url     : https://prove2.me/theorems/148ed172-1001-5334-84a1-75b34dff8166
-- title:
--   Quantum Minor Column Expansion Under Linear Map
-- statement:
--   Definitions and structural lemmas for Quantum Minor Column Expansion Under Linear Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/QuantumMinorColumnExpansionUnderLinearMap.lean

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_0a.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExponentialFirstColumn_FirstColumnSplitBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.CapStepCol
end GlobalTheory.CapStepCol


