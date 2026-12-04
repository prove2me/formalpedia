-- Prove2me | Definitions.hex_50.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SobolevEmbeddingDiscreteSeriesHilbertSchmidtStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SobolevEmbeddingDiscreteSeriesHilbertSchmidtStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T17:07:21.392154+00:00
-- url     : https://prove2.me/theorems/50789f0b-5e42-5a2a-972a-3073a315f9f6
-- title:
--   Sobolev Embedding Discrete Series Hilbert Schmidt Statement
-- statement:
--   Definitions and structural lemmas for Sobolev Embedding Discrete Series Hilbert Schmidt Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SobolevEmbeddingDiscreteSeriesHilbertSchmidtStatement.lean

import Mathlib
import Definitions.hex_2d.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SobolevEmbeddingDiscreteSeriesHilbertSchmidt
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open scoped InnerProductSpace Topology


