-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.StepW.GramPot.linearIndependent_mul_selM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:30:22.504967+00:00
-- url     : https://prove2.me/submissions/f5f54673-a4bf-446f-ae53-1b8944378570

import Mathlib
import Definitions.hex_3a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HasStepCharts
import Definitions.hex_8e.hex_70.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SelM
import Definitions.hex_f3.hex_95.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LinearIndependentMulSelM
import Theorems.hex_45.hex_94.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_GramPot_linearIndependent_selM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GlobalTheory.CompanionTheory.Ar.PB.StepW.GramPot
variable {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.StepW.GramPot
theorem _root_.solution {h : Matrix (Fin N) (Fin N) ℂ} (hd : h.det ≠ 0) (S : Finset (Fin N)) :
    LinearIndependent ℂ (h * selM S)ᵀ := by
  have hu : IsUnit h := (Matrix.isUnit_iff_isUnit_det h).2 hd.isUnit
  have hi : Function.Injective h.mulVecLin := Matrix.mulVec_injective_of_isUnit hu
  have := (linearIndependent_selM S).map' h.mulVecLin (LinearMap.ker_eq_bot.2 hi)
  have e : (h * selM S)ᵀ = h.mulVecLin ∘ (selM S)ᵀ := by
    funext b
    ext a
    rfl
  rw [e]
  exact this
end GlobalTheory.CompanionTheory.Ar.PB.StepW.GramPot
