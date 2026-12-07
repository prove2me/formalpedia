-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelberg.RealGamma.shift_differentiableAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:17:01.587311+00:00
-- url     : https://prove2.me/submissions/ff555c99-36f0-410a-82a0-11578a5bc35b

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_60.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergGammaBound
import Theorems.hex_48.hex_bd.Thm_GlobalTheory_CompanionTheory_RankinSelberg_RealGamma_gammaC_differentiableAt
import Theorems.hex_bb.hex_fd.Thm_GlobalTheory_CompanionTheory_RankinSelberg_RealGamma_shift_re_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Complex
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelberg GlobalTheory.CompanionTheory.RankinSelberg.RealGamma
namespace GlobalTheory.CompanionTheory.RankinSelberg.RealGamma
theorem _root_.solution {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun z : ℂ => Gammaℂ (z + (k : ℂ) - 1)) s :=
  DifferentiableAt.comp (𝕜 := ℂ) (g := Gammaℂ) (f := fun z : ℂ => z + (k : ℂ) - 1) s
    (gammaC_differentiableAt (shift_re_pos hk hs))
    ((differentiableAt_id.add_const _).sub_const 1)
end GlobalTheory.CompanionTheory.RankinSelberg.RealGamma
