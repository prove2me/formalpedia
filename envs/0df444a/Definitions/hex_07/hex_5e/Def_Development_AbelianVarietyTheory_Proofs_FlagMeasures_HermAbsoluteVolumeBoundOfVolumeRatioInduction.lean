-- Prove2me | Definitions.hex_07.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermAbsoluteVolumeBoundOfVolumeRatioInduction
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermAbsoluteVolumeBoundOfVolumeRatioInduction
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T01:42:59.592357+00:00
-- url     : https://prove2.me/theorems/075e698c-868d-54dd-bf9f-32f55f1a1806
-- title:
--   Herm Absolute Volume Bound Of Volume Ratio Induction
-- statement:
--   Definitions and structural lemmas for Herm Absolute Volume Bound Of Volume Ratio Induction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HermAbsoluteVolumeBoundOfVolumeRatioInduction.lean

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_e5.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSigmaFiniteHaarFiniteAdelicUnitaryStatement
import Definitions.hex_e8.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermVolumeRatioSameKindOfVolumeRatioInductionStatement
import Definitions.hex_64.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RankTwoDefiniteUnimodularHermitianClassBoundStatement
import Definitions.hex_e3.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryGaugeVolumeLeClassNumberDefiniteStatement
import Definitions.hex_03.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeExistsPosUniqueStatement
import Definitions.hex_5a.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutInstDegreeRootDiscriminantRankStatement
import Definitions.hex_68.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AbsoluteHermitianVolumeBoundArithStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
namespace GlobalTheory.FlagMeas.AbsVol
end GlobalTheory.FlagMeas.AbsVol


