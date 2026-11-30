-- Prove2me | Definitions.hex_e5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightedProjectiveEmbeddingSep
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightedProjectiveEmbeddingSep
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:35:57.197819+00:00
-- url     : https://prove2.me/theorems/e5d3665c-5ec2-55fd-aba9-e2db0a4ca81d
-- title:
--   Weighted Projective Embedding Sep
-- statement:
--   Definitions and structural lemmas for Weighted Projective Embedding Sep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeightedProjectiveEmbeddingSep.lean

import Mathlib
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_e3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LocallyQuasiFiniteOfFiniteGeometricPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory
namespace GlobalTheory.AmpleSeparateOverRing
end GlobalTheory.AmpleSeparateOverRing


