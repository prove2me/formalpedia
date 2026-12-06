-- Prove2me | Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsBesselMapRankOneFactorisationTranslateSpan
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsBesselMapRankOneFactorisationTranslateSpan
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T18:56:56.983294+00:00
-- url     : https://prove2.me/theorems/721be518-9e7b-5ce8-a3d5-cb19b14c9975
-- title:
--   Exists Bessel Map Rank One Factorisation Translate Span
-- statement:
--   Definitions and structural lemmas for Exists Bessel Map Rank One Factorisation Translate Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsBesselMapRankOneFactorisationTranslateSpan.lean

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_a1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetNotGG
import Definitions.hex_a3.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFunctionalStandardSideStatement
import Definitions.hex_d8.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFormConvergesEquivariantHermitianStatement
import Definitions.hex_69.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousBesselMapSmoothVectorsStatement
import Definitions.hex_87.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormIdentityBesselCoefficientQuotientStatement
import Definitions.hex_c0.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothVectorsDenseInvariantStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
namespace GlobalTheory.SgInf.BeRankOne
end GlobalTheory.SgInf.BeRankOne


