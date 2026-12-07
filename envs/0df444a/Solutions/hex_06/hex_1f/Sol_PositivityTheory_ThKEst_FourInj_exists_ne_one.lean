-- Prove2me | solution 1 for PositivityTheory.ThKEst.FourInj.exists_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:00:54.252544+00:00
-- url     : https://prove2.me/submissions/828b227e-eac6-42db-9627-8dd18351f501

import Mathlib
import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_0f.hex_cc.Def_Development_WeilBound_ThetaLifts_FrameEstimates_FourierInjA
import Definitions.hex_fc.hex_18.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionHeisenbergInvariant
import Definitions.hex_d6.hex_21.Def_Development_WeilBound_ThetaLifts_FrameEstimates_FourierInj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst
open scoped NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels BoundedContinuousFunction
open PositivityTheory.ThKEst.FourInj
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace PositivityTheory.ThKEst.FourInj
theorem _root_.solution {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) : ∃ x, ψ x ≠ 1 := by
  set n : ℕ := Module.finrank ℝ (mixedEmbedding.mixedSpace F)
  have hn : 0 < n := Module.finrank_pos
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hat : At (evI F) (realAd F (1 / (2 * n))) := by
    intro u hu
    have h1 : u.1 = 0 := (InfiniteAdeleRing.ringEquiv_mixedSpace F).injective (by rw [map_zero]; exact hu)
    refine Prod.ext ?_ ?_
    · show u.1 * _ = 0
      rw [h1, zero_mul]
    · show u.2 * 0 = 0
      rw [mul_zero]
  have hev : evI F (realAd F (1 / (2 * n))) = algebraMap ℝ _ (1 / (2 * n) : ℝ) := RingEquiv.apply_symm_apply _ _
  refine ⟨realAd F (1 / (2 * n)), ?_⟩
  rw [hψ.2.2 _ hat, hev, Algebra.trace_algebraMap]
  have eR : (n • (1 / (2 * n) : ℝ) : ℝ) = 1 / 2 := by
    rw [nsmul_eq_mul]
    field_simp
  rw [eR]
  have : -(2 * (Real.pi : ℂ) * Complex.I) * ((1 / 2 : ℝ) : ℂ) = -(Real.pi * Complex.I) := by push_cast; ring
  rw [this, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num
end PositivityTheory.ThKEst.FourInj
