-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_IsZPow_mul_ff60357e3300
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:53:26.172008+00:00
-- url     : https://prove2.me/submissions/60d46ee9-45f3-40c1-87c7-4a2f76922abb

import Definitions.hex_d4.hex_8b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevF
import Definitions.hex_90.hex_0d.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataForm
import Definitions.hex_ba.hex_3d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevG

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
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.L2.G.Model Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [CharZero Kf] (P : Places p O Kf)
namespace Formalism.BasicNotions.Examples₂.NZ
namespace IsZPow
theorem _root_.solution {b x y : Kf} (hb : b ≠ 0) (hx : IsZPow b x) (hy : IsZPow b y) : IsZPow b (x * y) := by
  obtain ⟨z, rfl⟩ := hx; obtain ⟨z', rfl⟩ := hy; exact ⟨z + z', by rw [zpow_add₀ hb]⟩
end IsZPow
end Formalism.BasicNotions.Examples₂.NZ
