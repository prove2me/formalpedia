-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__Ur_iC_int_20e4d913da1f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:50:39.040052+00:00
-- url     : https://prove2.me/submissions/9ce8cbf4-eb4c-4472-835b-f69808e62e0d

import Mathlib
import Definitions.hex_3f.hex_90.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UrRing
import Theorems.hex_83.hex_18.Thm_P2M_Formalism_BasicNotions_Examples__Ur_iC_alg_9b12d021d70a
import Theorems.hex_9f.hex_97.Thm_P2M_Formalism_BasicNotions_Examples__Ur_iC_mem_c3593b2e6a3a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.Ur
open Polynomial IsLocalRing
variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
variable (M : Subfield C)
namespace Formalism.BasicNotions.Examples₂.Ur
theorem _root_.solution (x : FractionRing (ball M)) :
    ‖iC M x‖ ≤ 1 ↔ x ∈ (algebraMap (ball M) (FractionRing (ball M))).range :=
  ⟨fun h => ⟨⟨iC M x, iC_mem M x, h⟩, (iC M).injective (iC_alg M _)⟩,
    fun ⟨a, h⟩ => by rw [← h, iC_alg]; exact a.2.2⟩
end Formalism.BasicNotions.Examples₂.Ur
