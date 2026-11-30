-- Prove2me | Definitions.hex_fc.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNontrivialDerivative
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNontrivialDerivative
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T07:45:26.910491+00:00
-- url     : https://prove2.me/theorems/fc7eaafd-a2ce-5325-b3d5-f50581ef6efa
-- title:
--   Exists Nontrivial Derivative
-- statement:
--   Definitions and structural lemmas for Exists Nontrivial Derivative, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsNontrivialDerivative.lean

import Mathlib
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_49.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicTwistedKernelDerivativeZeroStatement
import Definitions.hex_7d.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetPhiMinusEquivStatement
import Definitions.hex_d6.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothMirabolicKernelEqZeroStatement
import Definitions.hex_7e.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedActionSmoothStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir
namespace GlobalTheory.CompanionTheory.BZMirDer.NonZero
section Alg
variable {k : Type} [Field k]
end Alg
section Top
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end Top
end GlobalTheory.CompanionTheory.BZMirDer.NonZero
end


