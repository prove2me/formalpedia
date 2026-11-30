-- Prove2me | Definitions.hex_d7.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LaplacianCasimirRelation
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LaplacianCasimirRelation
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T03:30:05.073485+00:00
-- url     : https://prove2.me/theorems/d76cf248-b9d4-5114-a90b-ffba4c944206
-- title:
--   Laplacian Casimir Relation
-- statement:
--   Definitions and structural lemmas for Laplacian Casimir Relation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LaplacianCasimirRelation.lean

import Mathlib
import Definitions.hex_f0.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_CalcSteps
import Definitions.hex_f5.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lap
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
import Definitions.hex_42.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RdSkewEqConst
import Definitions.hex_df.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevOperatorFacts
import Definitions.hex_ad.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionNormBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty ENNReal
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.CompanionTheory.FcSmooth
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
abbrev skY (a c : Fin n) : Mat n := Matrix.single a c (1 : ℂ) - Matrix.single c a (1 : ℂ)
abbrev skZ (a c : Fin n) : Mat n := Matrix.single a c Complex.I + Matrix.single c a Complex.I
end GlobalTheory.CompanionTheory.FcSmooth


