-- Prove2me | solution 1 for GlobalTheory.KumDlog.qq_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:03:00.584787+00:00
-- url     : https://prove2.me/submissions/bf4b818b-1a7b-4dc4-9ebd-382303aeb879

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
import Theorems.hex_2c.hex_5f.Thm_GlobalTheory_KumDlog_ppow_pos
import Theorems.hex_43.hex_f4.Thm_GlobalTheory_KumDlog_kummerTower_qq_pow_level_eq_q
import Theorems.hex_46.hex_37.Thm_GlobalTheory_KumDlog_isUnit_qO
import Theorems.hex_fe.hex_d1.Thm_GlobalTheory_K5_Basic_isUnit_qO


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KumDlog
open GlobalTheory.K5
variable {p : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.KumDlog
theorem _root_.solution (T : Tower p Ω) (n : ℕ) : T.qq n ≠ 0 := by
  intro h
  have h1 := kummerTower_qq_pow_level_eq_q T n
  rw [h, zero_pow (ppow_pos (p := p) n).ne'] at h1
  exact ((isUnit_qO (p := p)).map (algebraMap (O0 p) Ω)).ne_zero h1.symm
end GlobalTheory.KumDlog
