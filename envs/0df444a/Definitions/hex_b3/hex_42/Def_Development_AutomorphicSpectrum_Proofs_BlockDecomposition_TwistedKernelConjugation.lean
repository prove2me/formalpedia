-- Prove2me | Definitions.hex_b3.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedKernelConjugation
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedKernelConjugation
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T06:46:51.146713+00:00
-- url     : https://prove2.me/theorems/b3423b7a-ee3a-5b3e-a73b-4dd08ea4899e
-- title:
--   Twisted Kernel Conjugation
-- statement:
--   Definitions and structural lemmas for Twisted Kernel Conjugation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedKernelConjugation.lean

import Mathlib
import Definitions.hex_ca.hex_28.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_TwistedKernels_ExPhiPlusOnto
import Definitions.hex_1f.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaAEqOfUnip
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.BZMir GlobalTheory.BZMir.Fun
namespace GlobalTheory.CompanionTheory.BZMirabolic
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.CompanionTheory.BZMirabolic
end


