-- Prove2me | Definitions.hex_1e.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentLengthTwoIrreducibleSub
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentLengthTwoIrreducibleSub
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:56:44.253811+00:00
-- url     : https://prove2.me/theorems/1e2cd316-2d7e-52de-b8db-217aa7e7f81d
-- title:
--   Segment Length Two Irreducible Sub
-- statement:
--   Definitions and structural lemmas for Segment Length Two Irreducible Sub, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SegmentLengthTwoIrreducibleSub.lean

import Mathlib
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_02.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyEquivOfJhMultNeZero
import Definitions.hex_8f.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_BernsteinZelevinskyFiniteness
import Definitions.hex_8e.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GeometricLemma
import Definitions.hex_5c.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityPos
import Definitions.hex_83.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityCuspidalProduct
import Definitions.hex_18.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicitySubquotientLe
import Definitions.hex_2e.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleSubquotientCuspidalPermutation
import Definitions.hex_07.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FineJacquetSegmentLengthTwo
import Definitions.hex_46.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SizeMatrixPermutationEquivsExist
import Definitions.hex_74.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ToQuotEqZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Seg
namespace GlobalTheory.CompanionTheory.SegTwo
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
abbrev clx {n : ℕ} (c : Fin 2 → IrrCl (GL (Fin n) k)) : Fin 2 → IrrGL k := fun a => ⟨n, c a⟩
end GlobalTheory.CompanionTheory.SegTwo
end


