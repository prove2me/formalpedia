-- Prove2me | solution 1 for GlobalTheory.LKCount.LeftCosets.mk_eq_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:02:25.218811+00:00
-- url     : https://prove2.me/submissions/5be5dc14-bb2d-49ae-8f99-848213488f9d

import Mathlib
import Definitions.hex_e4.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointSide
import Definitions.hex_11.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabEqStabilizer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LKCount
open GlobalTheory.LKCount.LeftCosets
variable {Γ G : Type} [Group Γ] [Group G] (ι : Γ →* G) (K : Subgroup G)
variable {ι K}
namespace GlobalTheory.LKCount.LeftCosets
theorem _root_.solution {x y : G} : mk ι K x = mk ι K y ↔ x⁻¹ * y ∈ K :=
  QuotientGroup.eq
end GlobalTheory.LKCount.LeftCosets
