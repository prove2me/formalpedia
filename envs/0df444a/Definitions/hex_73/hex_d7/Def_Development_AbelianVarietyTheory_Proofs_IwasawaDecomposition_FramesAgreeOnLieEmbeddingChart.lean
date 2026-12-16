-- Prove2me | Definitions.hex_73.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FramesAgreeOnLieEmbeddingChart
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FramesAgreeOnLieEmbeddingChart
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T19:08:08.526258+00:00
-- url     : https://prove2.me/theorems/73d708a0-e2ed-5744-b1c6-694f32e9b812
-- title:
--   Frames Agree On Lie Embedding Chart
-- statement:
--   Definitions and structural lemmas for Frames Agree On Lie Embedding Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FramesAgreeOnLieEmbeddingChart.lean

import Mathlib
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_06.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentCombinationEigenAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace GlobalTheory.FlagEmb
open Formalism.MainNotions.DIV.Cons (intO)
noncomputable section
namespace GlobalTheory.FlagEmb
end GlobalTheory.FlagEmb


