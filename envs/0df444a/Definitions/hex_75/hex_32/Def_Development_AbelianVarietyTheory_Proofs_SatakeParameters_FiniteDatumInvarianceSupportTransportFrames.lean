-- Prove2me | Definitions.hex_75.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumInvarianceSupportTransportFrames
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumInvarianceSupportTransportFrames
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T14:32:38.045835+00:00
-- url     : https://prove2.me/theorems/75321748-98e3-5d01-a47e-06f43f397b9e
-- title:
--   Finite Datum Invariance Support Transport Frames
-- statement:
--   Definitions and structural lemmas for Finite Datum Invariance Support Transport Frames, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteDatumInvarianceSupportTransportFrames.lean

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.DatTransport
section Gen
variable {E : Type} [Field E] [NumberField E]
end Gen
end GlobalTheory.DatTransport
namespace GlobalTheory.DatTransport
section PerO
variable {E : Type} [Field E] [NumberField E] [StarRing E] {a b : ℕ}
end PerO
end GlobalTheory.DatTransport
namespace GlobalTheory.DatTransport
section Seam
variable {D : D7} {X : Fields} (s : Seam D X)
end Seam
end GlobalTheory.DatTransport
namespace GlobalTheory.DatTransport
section Hom
variable {D : D7} {X : Fields} (s : Seam D X) {a b : ℕ}
end Hom
end GlobalTheory.DatTransport
namespace GlobalTheory.DatTransport
end GlobalTheory.DatTransport


