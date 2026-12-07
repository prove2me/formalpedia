-- Prove2me | Definitions.hex_15.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_BlockEmbeddingAdaptedBasisStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GlobalProofs_BlockEmbeddingAdaptedBasisStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T16:23:35.957435+00:00
-- url     : https://prove2.me/theorems/1518fa94-04fc-544c-adba-7aff68831f04
-- title:
--   Block Embedding Adapted Basis Statement
-- statement:
--   Definitions and structural lemmas for Block Embedding Adapted Basis Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/BlockEmbeddingAdaptedBasisStatement.lean

import Mathlib
import Definitions.hex_e7.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_BlockEmbeddingAdaptedBasis
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet


