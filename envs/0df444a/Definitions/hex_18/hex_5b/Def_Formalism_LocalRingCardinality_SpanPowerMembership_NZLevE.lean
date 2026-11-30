-- Prove2me | Definitions.hex_18.hex_5b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevE
-- name    : Formalism_LocalRingCardinality_SpanPowerMembership_NZLevE
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T15:53:28.122238+00:00
-- url     : https://prove2.me/theorems/185bed83-0fa0-5d4e-9315-cf39041c71ab
-- title:
--   NZLev E
-- statement:
--   Definitions and structural lemmas for NZLev E, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevE.lean

import Definitions.hex_d6.hex_c3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevD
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
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G
section Scale
variable {σ K : Type*} [Field K]
end Scale
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [CharZero Kf] (P : Places p O Kf)
def Gtor (v0 : Fin P.nV) (a0 : Fin (P.m + 1)) : ∀ v, Fin (P.n' v) → Matrix (Fin (P.m + 1)) (Fin (P.m + 1)) Kf :=
  fun v _ => Matrix.diagonal fun a => if v = v0 ∧ a = a0 then (2 : Kf)⁻¹ else 1
end Formalism.BasicNotions.Examples₂.NZ


