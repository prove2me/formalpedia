-- Prove2me | Definitions.hex_51.hex_64.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuotientMeasureIntegralRmulBesselGroup
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuotientMeasureIntegralRmulBesselGroup
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:34:11.911583+00:00
-- url     : https://prove2.me/theorems/5164bb83-3f78-4f67-873e-82987541f6e2
-- title:
--   Quotient Measure Integral Rmul Bessel Group
-- statement:
--   Definitions and structural lemmas for Quotient Measure Integral Rmul Bessel Group, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/QuotientMeasureIntegralRmulBesselGroup.lean

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_9f.hex_ed.Def_Formalism_PeriodIntegrals_QuotSetU
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_7d.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UhMeasurableSet
import Definitions.hex_75.hex_43.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UnitaryGroupMatGroupUnimodularStatement
import Definitions.hex_6a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuotientMeasureRightInvariantStatement
import Definitions.hex_b8.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselSubgroupProductMeasureIsHaarStatement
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


