-- Prove2me | Definitions.hex_c5.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AemeasurableBesselNormIntegrandBigCell
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_AemeasurableBesselNormIntegrandBigCell
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T11:04:15.058225+00:00
-- url     : https://prove2.me/theorems/c5c31f7a-6f20-58d8-9d9d-97b7f6ff83dd
-- title:
--   Aemeasurable Bessel Norm Integrand Big Cell
-- statement:
--   Definitions and structural lemmas for Aemeasurable Bessel Norm Integrand Big Cell, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/AemeasurableBesselNormIntegrandBigCell.lean

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_a4.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Jets_TauZero
import Definitions.hex_03.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLemB
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_2d.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointnessPolynomiallyBounded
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


