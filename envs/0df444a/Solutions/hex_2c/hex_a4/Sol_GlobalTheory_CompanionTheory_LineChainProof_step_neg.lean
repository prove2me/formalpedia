-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LineChainProof.step_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:29:27.828228+00:00
-- url     : https://prove2.me/submissions/5384fd46-f21a-458a-b21a-daf682d93f60

import Mathlib
import Definitions.hex_1f.hex_5a.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HaarExists
import Definitions.hex_dc.hex_1e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_IntegrableOfLtTop
import Theorems.hex_2a.hex_93.Thm_GlobalTheory_CompanionTheory_LineChainProof_wt_nonneg
import Theorems.hex_dd.hex_09.Thm_GlobalTheory_CompanionTheory_LineChainProof_energy_le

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
theorem _root_.solution {b : ℝ} (hae : z.re + R = -b) (hb : 0 < b) (hu : Continuous u) (hg : Continuous g)
    (hd : ∀ t, 0 ≤ t → HasDerivAt u (z * u t + g t) t)
    (iu : IntegrableOn (wt R u) (Ioi 0)) {P : ℝ}
    (hP : ∀ T, 0 ≤ T → ∫ t in (0 : ℝ)..T, wt R g t ≤ P) :
    b * ∫ t in Ioi (0 : ℝ), wt R u t ≤ wt R u 0 + P / b := by
  have base : ∀ n : ℕ, b * ∫ t in (0 : ℝ)..n, wt R u t ≤ wt R u 0 + P / b := by
    intro n
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have h1 := energy_le hae hu hg hd hn hb
    have h3 := wt_nonneg R u n
    have h4 : (∫ t in (0 : ℝ)..n, wt R g t) / b ≤ P / b := by
      have := hP n hn
      gcongr
    have e : 2 * -b + b = -b := by ring
    rw [e] at h1
    linarith
  have t1 := intervalIntegral_tendsto_integral_Ioi 0 iu tendsto_natCast_atTop_atTop
  exact le_of_tendsto' (t1.const_mul b) base
end GlobalTheory.CompanionTheory.LineChainProof
