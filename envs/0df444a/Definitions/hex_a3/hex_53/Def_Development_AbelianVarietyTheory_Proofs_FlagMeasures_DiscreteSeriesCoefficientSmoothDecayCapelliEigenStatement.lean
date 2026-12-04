-- Prove2me | Definitions.hex_a3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscreteSeriesCoefficientSmoothDecayCapelliEigenStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscreteSeriesCoefficientSmoothDecayCapelliEigenStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T14:07:30.602378+00:00
-- url     : https://prove2.me/theorems/a35368bf-d3c4-5ee2-b34e-009047f4eb31
-- title:
--   Discrete Series Coefficient Smooth Decay Capelli Eigen Statement
-- statement:
--   Definitions and structural lemmas for Discrete Series Coefficient Smooth Decay Capelli Eigen Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DiscreteSeriesCoefficientSmoothDecayCapelliEigenStatement.lean

import Mathlib
import Definitions.hex_90.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscreteSeriesCoefficientSmoothDecayCapelliEigen
import Definitions.hex_84.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UniqGapOfUniq
import Definitions.hex_03.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Jets_SupWOfSup
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_04.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSqUnitNormalizationLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport BpJoin Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal


