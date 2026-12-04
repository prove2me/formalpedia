-- Prove2me | Definitions.hex_8b.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedSystemPullback
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedSystemPullback
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T20:48:32.118076+00:00
-- url     : https://prove2.me/theorems/8bfc8954-5c83-5dfc-96ac-c0b56c91db8d
-- title:
--   Closed System Pullback
-- statement:
--   Definitions and structural lemmas for Closed System Pullback, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosedSystemPullback.lean

import Mathlib
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_e3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSections
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh TensorProduct
namespace GlobalTheory.CompanionTheory.GE
attribute [local instance] algebraOfOver
variable {X Z : Scheme.{0}}
variable {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
end GlobalTheory.CompanionTheory.GE


