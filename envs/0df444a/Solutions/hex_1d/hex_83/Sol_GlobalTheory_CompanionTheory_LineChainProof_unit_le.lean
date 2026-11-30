-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LineChainProof.unit_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:02:26.080451+00:00
-- url     : https://prove2.me/submissions/4e5ede68-4806-4d96-a465-c46d2f30496c

import Mathlib
import Definitions.hex_1f.hex_5a.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HaarExists
import Definitions.hex_dc.hex_1e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_IntegrableOfLtTop
import Theorems.hex_3c.hex_31.Thm_GlobalTheory_CompanionTheory_LineChainProof_wt_cont

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LineChainProof
variable {u g : ℝ → ℂ} {z : ℂ} {R a : ℝ}
namespace GlobalTheory.CompanionTheory.LineChainProof
theorem _root_.solution (hu : Continuous u) :
    ∫ t in (0 : ℝ)..1, wt R u t ≤ Real.exp (2 * |R|) * ∫ t in Ioc (0 : ℝ) 1, ‖u t‖ ^ 2 := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
  have i1 : IntegrableOn (wt R u) (Ioc 0 1) := (wt_cont R hu).integrableOn_Ioc
  have i2 : IntegrableOn (fun t => Real.exp (2 * |R|) * ‖u t‖ ^ 2) (Ioc 0 1) :=
    Continuous.integrableOn_Ioc (by fun_prop)
  refine setIntegral_mono_on i1 i2 measurableSet_Ioc fun t ht => ?_
  unfold wt
  rw [mul_comm]
  have : 2 * R * t ≤ 2 * |R| := by
    have h1 : R * t ≤ |R| * t := by
      have := le_abs_self R
      have := ht.1.le
      gcongr
    have h2 : |R| * t ≤ |R| * 1 := by
      have := ht.2
      gcongr
    linarith
  gcongr
end GlobalTheory.CompanionTheory.LineChainProof
