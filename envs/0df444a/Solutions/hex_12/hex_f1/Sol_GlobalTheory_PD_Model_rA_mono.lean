-- Prove2me | solution 1 for GlobalTheory.PD.Model.rA_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:51:25.715705+00:00
-- url     : https://prove2.me/submissions/8b9ddc93-e84c-4288-8d96-0dbf71ea3b5c

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_5a.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFracOfAdjoinEqTop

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
theorem _root_.solution {I J : Finset (Fin (d + 1))} (h : I ⊆ J) : rA k x I ≤ rA k x J := by
  unfold rA
  exact Algebra.adjoin_mono fun y ⟨i, hi, j, hj⟩ => ⟨i, h hi, j, hj⟩
end GlobalTheory.PD.Model
