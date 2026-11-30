-- Prove2me | solution 1 for GlobalTheory.Glue.EvRing.zp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:47:17.626832+00:00
-- url     : https://prove2.me/submissions/332d61e1-c2b3-436d-badd-261629580688

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_7b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvOfFintype

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.Glue GlobalTheory.Glue.EvRing
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.Glue.EvRing
theorem _root_.solution (z : ℤ_[p]) : zp Ω z = zpH p Ω z := rfl
end GlobalTheory.Glue.EvRing
