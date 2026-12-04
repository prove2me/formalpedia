-- Prove2me | Definitions.hex_fb.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimitiveVectorExtendsHyperbolic
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimitiveVectorExtendsHyperbolic
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T15:53:20.918175+00:00
-- url     : https://prove2.me/theorems/fb335a99-c6f3-5c24-a6f2-a4872ec77d6d
-- title:
--   Primitive Vector Extends Hyperbolic
-- statement:
--   Definitions and structural lemmas for Primitive Vector Extends Hyperbolic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrimitiveVectorExtendsHyperbolic.lean

import Mathlib
import Definitions.hex_01.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCovolOne
import Definitions.hex_b5.hex_9c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GermConstantsEqAlongAffineSpaceSquare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep
noncomputable section
namespace GlobalTheory.CompanionTheory.WeilSiegel.HypStep.PrimTrans
open GlobalTheory.CompanionTheory.SW.QuasiRefl Matrix
end GlobalTheory.CompanionTheory.WeilSiegel.HypStep.PrimTrans


