-- Prove2me | Definitions.hex_e3.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DiagonalConjugateCongruenceBox
-- name    : Development_AutomorphicSpectrum_Proofs_GlobalProofs_DiagonalConjugateCongruenceBox
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T20:17:16.831293+00:00
-- url     : https://prove2.me/theorems/e3fdaec1-2900-4c9f-8b0a-7f4f90055f7e
-- title:
--   Diagonal Conjugate Congruence Box
-- statement:
--   Definitions and structural lemmas for Diagonal Conjugate Congruence Box, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/DiagonalConjugateCongruenceBox.lean

import Definitions.hex_e7.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MemConjSub
import Definitions.hex_13.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MemIntegralGLIffIntegralUnitDet
import Definitions.hex_ce.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LocalFieldUniformizerNormProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.CompanionTheory.QL GlobalTheory.CompanionTheory.QL.QIndex
open scoped ComplexConjugate ValuativeRel
namespace GlobalTheory.CompanionTheory.QL.QIndex.ConjLe
section Field
variable {F : Type} [Field F]
end Field
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {O : Subring F} {ϖ : F} {nrm : AbsoluteValue F ℝ} {q : ℕ}
end GlobalTheory.CompanionTheory.QL.QIndex.ConjLe


