-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_two_inv_pow_inj_12db2392a80f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:58:23.571422+00:00
-- url     : https://prove2.me/submissions/5b5dce7d-23d1-49d8-85a5-97fe9ec82c65

import Definitions.hex_d6.hex_c3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevD
import Definitions.hex_18.hex_5b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevE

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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [CharZero Kf] (P : Places p O Kf)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution {a b : ℕ} (h : (2 : Kf)⁻¹ ^ a = (2 : Kf)⁻¹ ^ b) : a = b := by
  rw [inv_pow, inv_pow, inv_inj] at h
  have h2 : ((2 ^ a : ℕ) : Kf) = ((2 ^ b : ℕ) : Kf) := by push_cast; exact h
  exact Nat.pow_right_injective le_rfl (Nat.cast_injective h2)
end Formalism.BasicNotions.Examples₂.NZ
