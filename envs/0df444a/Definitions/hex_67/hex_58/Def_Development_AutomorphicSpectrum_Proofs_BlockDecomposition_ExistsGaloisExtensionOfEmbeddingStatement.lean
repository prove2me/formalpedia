-- Prove2me | Definitions.hex_67.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsGaloisExtensionOfEmbeddingStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsGaloisExtensionOfEmbeddingStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T00:04:01.168547+00:00
-- url     : https://prove2.me/theorems/67582531-3791-53d3-9959-82c243a86196
-- title:
--   Exists Galois Extension Of Embedding Statement
-- statement:
--   Definitions and structural lemmas for Exists Galois Extension Of Embedding Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsGaloisExtensionOfEmbeddingStatement.lean

import Mathlib
import Definitions.hex_51.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsGaloisExtensionOfEmbedding
import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_cd.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationLtOneOfEq
import Definitions.hex_46.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalEmbeddingRangeEqField
import Definitions.hex_c8.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniformizerGaloisAction
import Definitions.hex_92.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormSubLeOfNear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTPer
open scoped Classical
open GlobalTheory.CompanionTheory.LTPer.Tilt


