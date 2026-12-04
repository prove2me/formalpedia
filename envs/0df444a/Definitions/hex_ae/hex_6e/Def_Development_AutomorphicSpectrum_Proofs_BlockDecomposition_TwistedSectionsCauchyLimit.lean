-- Prove2me | Definitions.hex_ae.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedSectionsCauchyLimit
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedSectionsCauchyLimit
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T20:37:56.544288+00:00
-- url     : https://prove2.me/theorems/ae6e5ee9-bc4e-59b1-b6bf-58d816372356
-- title:
--   Twisted Sections Cauchy Limit
-- statement:
--   Definitions and structural lemmas for Twisted Sections Cauchy Limit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedSectionsCauchyLimit.lean

import Mathlib
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishing
import Definitions.hex_8d.hex_0c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LimitOfFinite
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
namespace GlobalTheory.CompanionTheory.GE
attribute [local instance] algebraOfOver
end GlobalTheory.CompanionTheory.GE


