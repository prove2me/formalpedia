-- Prove2me | Definitions.hex_ce.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PushforwardSystemAffineSections
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PushforwardSystemAffineSections
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T22:50:39.035347+00:00
-- url     : https://prove2.me/theorems/ce446c76-f5f1-597a-80a0-8cc75e3733d3
-- title:
--   Pushforward System Affine Sections
-- statement:
--   Definitions and structural lemmas for Pushforward System Affine Sections, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PushforwardSystemAffineSections.lean

import Mathlib
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_8b.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedSystemPullback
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE TensorProduct
namespace GlobalTheory.CompanionTheory.GE.Chart
attribute [local instance] algebraOfOver
variable {X Z : Scheme.{0}}
end GlobalTheory.CompanionTheory.GE.Chart


