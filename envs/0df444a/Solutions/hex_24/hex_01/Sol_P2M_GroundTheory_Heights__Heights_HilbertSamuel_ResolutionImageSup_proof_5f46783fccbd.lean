-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionImageSup_proof_5f46783fccbd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:42:34.597686+00:00
-- url     : https://prove2.me/submissions/3c905d4e-310c-4ddc-a83d-c4eadd5e2115

import Mathlib
import Definitions.hex_c5.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionImageSup
import Definitions.hex_e4.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartSup
import Definitions.hex_30.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResolutionSupBound
import Definitions.hex_65.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResolutionImageSup
import Theorems.hex_31.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionImageSup_lift_ne_zero_d16287b44a97
import Theorems.hex_c8.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionImageSup_local_bound_66894acdb2fa

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory Set Filter Topology
noncomputable section
open ResolutionImageSup
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace ResolutionImageSup
theorem _root_.solution (hC : ChartSupBound.Statement) : ResolutionImageSup.Statement := by
  intro D Ω _ _ κ _ d
  choose N hNo hxN C hC0 hCb using fun x => local_bound hC d x
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover N hNo fun x _ => mem_iUnion.2 ⟨x, hxN x⟩
  refine ⟨Real.sqrt (∑ x ∈ t, C x), fun n hn f hf y => ?_⟩
  obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (ht (mem_univ y))
  have hS : C x ≤ ∑ x ∈ t, C x := Finset.single_le_sum (fun i _ => hC0 i) hxt
  have hS0 : 0 ≤ ∑ x ∈ t, C x := Finset.sum_nonneg fun i _ => hC0 i
  have hr0 : 0 ≤ resolutionVolumeL2Complex d n f := Real.sqrt_nonneg _
  have hn0 : (0 : ℝ) ≤ (n : ℝ) ^ D := by positivity
  have h2 : ptNorm d.m (RingHom.id ℂ) n f (resPt d y) ^ 2 ≤
      (∑ x ∈ t, C x) * (n : ℝ) ^ D * resolutionVolumeL2Complex d n f ^ 2 :=
    (hCb x n hn f hf y hyx).trans (by gcongr)
  have hp : 0 ≤ ptNorm d.m (RingHom.id ℂ) n f (resPt d y) :=
    div_nonneg (norm_nonneg _) (pow_nonneg (d.m.pos _ (lift_ne_zero d (d.R.mem_U y))).le n)
  have hpow : Real.sqrt ((n : ℝ) ^ D) = (n : ℝ) ^ ((D : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    ring_nf
  calc ptNorm d.m (RingHom.id ℂ) n f (resPt d y)
      = Real.sqrt (ptNorm d.m (RingHom.id ℂ) n f (resPt d y) ^ 2) := (Real.sqrt_sq hp).symm
    _ ≤ Real.sqrt ((∑ x ∈ t, C x) * (n : ℝ) ^ D * resolutionVolumeL2Complex d n f ^ 2) := Real.sqrt_le_sqrt h2
    _ = Real.sqrt (∑ x ∈ t, C x) * (n : ℝ) ^ ((D : ℝ) / 2) * resolutionVolumeL2Complex d n f := by
      rw [Real.sqrt_mul (mul_nonneg hS0 hn0), Real.sqrt_mul hS0, Real.sqrt_sq hr0, hpow]
end ResolutionImageSup
end GroundTheory.Heights₂.Heights.HilbertSamuel
