-- Prove2me | Definitions.hex_48.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalTwistedKernelTop
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalTwistedKernelTop
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T06:22:36.505074+00:00
-- url     : https://prove2.me/theorems/4895101c-33e7-592f-9231-a0fb8f12aa62
-- title:
--   Cuspidal Twisted Kernel Top
-- statement:
--   Definitions and structural lemmas for Cuspidal Twisted Kernel Top, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalTwistedKernelTop.lean

import Mathlib
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_dc.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StdMaxParabolicRadicalLeBlockUnipotentRadical
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir
noncomputable section
namespace GlobalTheory.CompanionTheory.BZMir
section Groups
variable {k : Type} [Field k]
end Groups
section Chars
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end Chars
end GlobalTheory.CompanionTheory.BZMir


