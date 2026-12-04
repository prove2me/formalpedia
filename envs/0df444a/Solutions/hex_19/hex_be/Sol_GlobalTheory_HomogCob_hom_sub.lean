-- Prove2me | solution 1 for GlobalTheory.HomogCob.hom_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:43:00.192089+00:00
-- url     : https://prove2.me/submissions/98466e11-6ec2-4526-aac6-910d391613d2

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_e0.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFormalGroupCoboundaryHomogeneous

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HomogCob
variable {R : Type} [CommRing R]
namespace GlobalTheory.HomogCob
theorem _root_.solution {σ : Type} {n : ℕ} {g h : MvPowerSeries σ R}
    (hg : ∀ e : σ →₀ ℕ, e.degree ≠ n → coeff e g = 0)
    (hh : ∀ e : σ →₀ ℕ, e.degree ≠ n → coeff e h = 0) :
    ∀ e : σ →₀ ℕ, e.degree ≠ n → coeff e (g - h) = 0 := by
  intro e he; rw [map_sub, hg e he, hh e he, sub_zero]
end GlobalTheory.HomogCob
