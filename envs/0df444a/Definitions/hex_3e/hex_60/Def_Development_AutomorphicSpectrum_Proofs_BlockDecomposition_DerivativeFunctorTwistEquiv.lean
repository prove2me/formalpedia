-- Prove2me | Definitions.hex_3e.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeFunctorTwistEquiv
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeFunctorTwistEquiv
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T07:22:46.105602+00:00
-- url     : https://prove2.me/theorems/3e60feff-0694-57b1-b636-0ed85b92c518
-- title:
--   Derivative Functor Twist Equiv
-- statement:
--   Definitions and structural lemmas for Derivative Functor Twist Equiv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeFunctorTwistEquiv.lean

import Mathlib
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibPhi Topology
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.CompanionTheory.LeibPhiTw
variable {k : Type} [Field k]
section Local
variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end Local
end GlobalTheory.CompanionTheory.LeibPhiTw
end


