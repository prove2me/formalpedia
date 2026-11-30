-- Prove2me | Definitions.hex_25.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralDoubleSum
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralDoubleSum
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T15:56:54.946788+00:00
-- url     : https://prove2.me/theorems/259465fb-543d-4c71-87b8-b274c15c5cd2
-- title:
--   Integral Double Sum
-- statement:
--   Definitions and structural lemmas for Integral Double Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralDoubleSum.lean

import Mathlib
import Definitions.hex_80.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageDerivativeL1Bound
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
import Definitions.hex_bd.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Rr
import Theorems.hex_7e.hex_7b.Thm_GlobalTheory_CompanionTheory_RCalc_Rd_add
import Theorems.hex_c4.hex_36.Thm_GlobalTheory_CompanionTheory_RCalc_Rd_contDiffOn
import Theorems.hex_45.hex_6a.Thm_GlobalTheory_CompanionTheory_RCalc_Rd_smul
import Theorems.hex_83.hex_c5.Thm_GlobalTheory_CompanionTheory_RCalc_differentiableAt_of_smooth
import Theorems.hex_47.hex_10.Thm_GlobalTheory_CompanionTheory_RCalc_isOpen_GLs
import Theorems.hex_86.hex_af.Thm_GlobalTheory_CompanionTheory_WaveSpd_isOpen_GLs
import Theorems.hex_3f.hex_56.Thm_GlobalTheory_CompanionTheory_WaveSpd_val_mem_GLs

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
open scoped ContDiff ComplexConjugate InnerProductSpace
namespace GlobalTheory.CompanionTheory.WaveK.Sym
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open GlobalTheory.CompanionTheory.RCalc (Rd_add Rd_smul differentiableAt_of_smooth Rd_contDiffOn isOpen_GLs)
open GlobalTheory.CompanionTheory.WaveSpd (val_mem_GLs)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
section Expand
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
end Expand
section Pairing
variable [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
end Pairing
end GlobalTheory.CompanionTheory.WaveK.Sym


