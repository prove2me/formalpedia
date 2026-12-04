-- Prove2me | Definitions.hex_a8.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieAlgebraMetricConjEmbeddingEqConj
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieAlgebraMetricConjEmbeddingEqConj
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T21:03:17.90116+00:00
-- url     : https://prove2.me/theorems/a821623b-fbce-5b58-bf9f-5c3bb2d4c88d
-- title:
--   Lie Algebra Metric Conj Embedding Eq Conj
-- statement:
--   Definitions and structural lemmas for Lie Algebra Metric Conj Embedding Eq Conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieAlgebraMetricConjEmbeddingEqConj.lean

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_1c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LinearIndependentOfIsLieBasis
import Definitions.hex_73.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniformisationOfComplexConjugateKeyDatum
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory GlobalTheory.CM GlobalTheory.ArchMetricCompare
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.CM.LieMetricConj
variable {K : Type} [Field K]
end GlobalTheory.CM.LieMetricConj
namespace GlobalTheory.CM.LieMetricConj
open GlobalTheory.ConjUnif
variable {K : Type} [Field K] [NumberField K]
end GlobalTheory.CM.LieMetricConj


