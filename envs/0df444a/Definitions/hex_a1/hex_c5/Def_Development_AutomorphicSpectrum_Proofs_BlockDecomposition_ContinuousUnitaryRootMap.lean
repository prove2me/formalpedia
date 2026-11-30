-- Prove2me | Definitions.hex_a1.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousUnitaryRootMap
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousUnitaryRootMap
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T15:18:25.369947+00:00
-- url     : https://prove2.me/theorems/a1c590f7-72a8-5543-9db2-2e3aaa2b35e2
-- title:
--   Continuous Unitary Root Map
-- statement:
--   Definitions and structural lemmas for Continuous Unitary Root Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousUnitaryRootMap.lean

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_03.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeAntidiagFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.SwapRoot
namespace GlobalTheory.CompanionTheory.SwapRoot
section Cont
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
end Cont
end GlobalTheory.CompanionTheory.SwapRoot
end


