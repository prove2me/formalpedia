-- Prove2me | Definitions.hex_74.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteWeightsInvariantHom
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteWeightsInvariantHom
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T18:12:32.127286+00:00
-- url     : https://prove2.me/theorems/74364850-1012-57ac-8259-5ec66ef5cdfb
-- title:
--   Finite Weights Invariant Hom
-- statement:
--   Definitions and structural lemmas for Finite Weights Invariant Hom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteWeightsInvariantHom.lean

import Mathlib
import Definitions.hex_ec.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WtRInjective
import Definitions.hex_da.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumMemOfStable
import Definitions.hex_21.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryEuclideanModelStatement
import Definitions.hex_d9.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantIntertwinesDualStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCountG
open GlobalTheory.CompanionTheory.RealCount.InjHw
namespace GlobalTheory.CompanionTheory.RealCountG.InjG
variable {n : ℕ}
section Dual
variable {E : KMod n} {G : Fin n → Fin n → Module.End ℂ (E.V →L[ℂ] ℂ)}
end Dual
section Main
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
end Main
end GlobalTheory.CompanionTheory.RealCountG.InjG


