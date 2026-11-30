-- Prove2me | Definitions.hex_72.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonLNegOneEMul
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonLNegOneEMul
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T20:49:30.322294+00:00
-- url     : https://prove2.me/theorems/721f55ed-96b3-5df8-b1ff-becc87a7ebb3
-- title:
--   Mon LNeg One EMul
-- statement:
--   Definitions and structural lemmas for Mon LNeg One EMul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MonLNegOneEMul.lean

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_3b.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMulPowEqIncl
import Definitions.hex_4d.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolyEqPolyEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4.OmBasis
def allE {n d : ℕ} : Gam n d := ∑ e, oneE e
end GlobalTheory.CompanionTheory.SurjectionOntoH4.OmBasis


