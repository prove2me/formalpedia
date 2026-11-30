-- Prove2me | Definitions.hex_f7.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GapCoefficientDerivativeBound
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_GapCoefficientDerivativeBound
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T15:41:57.321086+00:00
-- url     : https://prove2.me/theorems/f7c329d6-5c5c-5458-99d9-75e360f606a4
-- title:
--   Gap Coefficient Derivative Bound
-- statement:
--   Definitions and structural lemmas for Gap Coefficient Derivative Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/GapCoefficientDerivativeBound.lean

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_f7.hex_75.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselGapDimensionFormulaStatement
import Definitions.hex_96.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsKTypeNonzeroBessel
import Definitions.hex_7c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesUnitarySmoothBasic
import Definitions.hex_7d.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UhMeasurableSet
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
namespace GlobalTheory
end GlobalTheory


