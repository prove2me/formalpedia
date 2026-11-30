-- Prove2me | Definitions.hex_ba.hex_3d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevG
-- name    : Formalism_LocalRingCardinality_SpanPowerMembership_NZLevG
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T16:32:13.796485+00:00
-- url     : https://prove2.me/theorems/ba3d76d1-b6f7-45b7-8366-0792ed6fc096
-- title:
--   NZLev G
-- statement:
--   Definitions and structural lemmas for NZLev G, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevG.lean

import Definitions.hex_d4.hex_8b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevF
import Definitions.hex_90.hex_0d.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
namespace Formalism.BasicNotions.Examples₂.NZ
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.L2.G.Model Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [CharZero Kf] (P : Places p O Kf)
def IsZPow (b x : Kf) : Prop := ∃ z : ℤ, x = b ^ z
def LowT {k : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin k) (Fin k) R) : Prop := ∀ i j, i < j → A i j = 0
end Formalism.BasicNotions.Examples₂.NZ


