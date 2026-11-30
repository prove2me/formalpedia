-- Prove2me | Definitions.hex_b4.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselFrameEntryRelation
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselFrameEntryRelation
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:16:48.693661+00:00
-- url     : https://prove2.me/theorems/b4d54bb8-5015-5c5b-a109-212d801e1fdf
-- title:
--   Bessel Frame Entry Relation
-- statement:
--   Definitions and structural lemmas for Bessel Frame Entry Relation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BesselFrameEntryRelation.lean

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_80.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightTypeAction
import Definitions.hex_1a.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameWConjMatrixUnitsStatement
import Definitions.hex_f9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrechetContinuousContinuousOnOrbitHasDerivAtStatement
import Definitions.hex_4a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DerivedActionDiscreteSeriesProperties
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
namespace GlobalTheory.BesselIntertwine
end GlobalTheory.BesselIntertwine


