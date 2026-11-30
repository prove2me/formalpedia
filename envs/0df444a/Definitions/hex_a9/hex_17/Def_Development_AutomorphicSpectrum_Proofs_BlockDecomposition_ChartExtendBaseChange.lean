-- Prove2me | Definitions.hex_a9.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartExtendBaseChange
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartExtendBaseChange
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T20:49:14.034758+00:00
-- url     : https://prove2.me/theorems/a917ba5b-d25c-5dec-8b1d-818bbfd512df
-- title:
--   Chart Extend Base Change
-- statement:
--   Definitions and structural lemmas for Chart Extend Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartExtendBaseChange.lean

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_3b.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMulPowEqIncl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4.ThetaLoc
variable {K : Type} [Field K] {n d : ℕ}
def cE (S : Finset (Fin d)) (k : Fin d) : Gam n d := ∑ j ∈ S, ratE k j
end GlobalTheory.CompanionTheory.SurjectionOntoH4.ThetaLoc
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4.ThetaLoc
end GlobalTheory.CompanionTheory.SurjectionOntoH4.ThetaLoc


