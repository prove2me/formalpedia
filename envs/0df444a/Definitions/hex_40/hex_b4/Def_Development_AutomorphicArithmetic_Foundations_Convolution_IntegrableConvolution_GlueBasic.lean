-- Prove2me | Definitions.hex_40.hex_b4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_GlueBasic
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_GlueBasic
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T00:38:36.648057+00:00
-- url     : https://prove2.me/theorems/40b49c31-91f5-55e8-ac36-5dcd1f091e3d
-- title:
--   Glue Basic
-- statement:
--   Definitions and structural lemmas for Glue Basic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/GlueBasic.lean

import Mathlib
import Definitions.hex_e3.hex_89.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_ClosedProperAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.Tf.Geo
open scoped Fin.NatCast Fin.CommRing
namespace UpperTheory.ConvolutionTheory.L1
section SlopeTestRemainingChoices
variable {R S : Type} [CommRing R] [CommRing S] [TopologicalSpace R] [TopologicalSpace S]
  {ι : R →+* S} {s : S →+* S} {m : ℕ} (D : Split ι s m) (n : ℕ)
end SlopeTestRemainingChoices
end UpperTheory.ConvolutionTheory.L1


