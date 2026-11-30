-- Prove2me | solution 1 for GlobalTheory.PD.Model.isFinCover_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:00:32.717972+00:00
-- url     : https://prove2.me/submissions/4011ab01-35c9-4fcf-955b-12a219385b79

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_5a.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFracOfAdjoinEqTop
import Theorems.hex_ad.hex_a8.Thm_GlobalTheory_PD_Model_rB_self_eq
import Theorems.hex_7f.hex_fa.Thm_GlobalTheory_PD_Model_smooth_chart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PD GlobalTheory.PD.Model
open GlobalTheory.PD
variable (k : Type) [Field k] (d : ℕ)
variable (k : Type) [Field k] {F : Type} [Field F] [Algebra k F] {d : ℕ} (x : Fin (d + 1) → F)
namespace GlobalTheory.PD.Model
theorem _root_.solution (hP : IsPd k x) : IsFinCover k F x where
  pd := hP
  fin := inferInstance
  smooth i := by
    rw [rB_self_eq k x hP i]
    exact smooth_chart k x hP i
  sep := inferInstance
end GlobalTheory.PD.Model
