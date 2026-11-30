-- Prove2me | Definitions.hex_69.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThetaNormLieNormUniqueAtEmbeddingStatement
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThetaNormLieNormUniqueAtEmbeddingStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T09:04:04.178905+00:00
-- url     : https://prove2.me/theorems/69a44616-4282-5550-83f5-6997b28fea31
-- title:
--   Theta Norm Lie Norm Unique At Embedding Statement
-- statement:
--   Definitions and structural lemmas for Theta Norm Lie Norm Unique At Embedding Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ThetaNormLieNormUniqueAtEmbeddingStatement.lean

import Mathlib
import Definitions.hex_68.hex_25.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThetaNormLieNormUniqueAtEmbedding
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries


