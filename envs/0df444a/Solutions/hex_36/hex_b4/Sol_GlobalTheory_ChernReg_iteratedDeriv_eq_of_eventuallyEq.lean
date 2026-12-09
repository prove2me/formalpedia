-- Prove2me | solution 1 for GlobalTheory.ChernReg.iteratedDeriv_eq_of_eventuallyEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-09T18:42:09.486842+00:00
-- url     : https://prove2.me/submissions/c84e17de-749c-40ea-af60-d43b14c345fa

import Mathlib
import Definitions.hex_ef.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolSprayApply
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_b7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeodesicJetHolomorphic
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Matrix
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.L2DbarEstimates
open GlobalTheory GlobalTheory.ChernReg
variable {d : ℕ}
namespace GlobalTheory.ChernReg
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {t₀ : ℝ} (h : f =ᶠ[𝓝 t₀] g) (n : ℕ) : iteratedDeriv n f t₀ = iteratedDeriv n g t₀ := by
  rw [← iteratedDerivWithin_univ, ← iteratedDerivWithin_univ]
  exact Filter.EventuallyEq.iteratedDerivWithin_eq (by rwa [nhdsWithin_univ]) h.eq_of_nhds
end GlobalTheory.ChernReg
