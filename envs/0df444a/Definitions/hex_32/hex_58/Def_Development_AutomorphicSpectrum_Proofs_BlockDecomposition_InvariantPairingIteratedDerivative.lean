-- Prove2me | Definitions.hex_32.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantPairingIteratedDerivative
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantPairingIteratedDerivative
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:03:32.060403+00:00
-- url     : https://prove2.me/theorems/325808d0-4208-56fd-973f-facfce9d9c57
-- title:
--   Invariant Pairing Iterated Derivative
-- statement:
--   Definitions and structural lemmas for Invariant Pairing Iterated Derivative, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InvariantPairingIteratedDerivative.lean

import Mathlib
import Definitions.hex_8f.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMulVec
import Definitions.hex_85.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairIterPhiMir
import Definitions.hex_ca.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeTwistedIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd GlobalTheory.SplitWeil GlobalTheory.JHMult
  GlobalTheory.CompanionTheory.BZShell GlobalTheory.CompanionTheory.MirPair
namespace GlobalTheory.CompanionTheory.BZShell
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.CompanionTheory.BZShell
end


