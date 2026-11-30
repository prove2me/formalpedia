-- Prove2me | solution 1 for GlobalTheory.UnipAvg.setLIntegral_mul_right_of_covolume_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:09:39.417039+00:00
-- url     : https://prove2.me/submissions/5f0be14a-3617-4879-b33f-2b839380e4e3

import Mathlib
import Definitions.hex_b3.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsMulRightInvariantOfCovolumeOne
import Definitions.hex_64.hex_02.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsFundamentalDomainAndQuotMeasureEq
import Definitions.hex_fd.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SetLIntegralAverageAbelianQuotient
import Theorems.hex_b8.hex_ce.Thm_GlobalTheory_UnipAvg_isMulRightInvariant_of_covolume_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Pointwise
open GlobalTheory GlobalTheory.UnipAvg
variable {U : Type*} [Group U] [MeasurableSpace U] [MeasurableMul₂ U] [MeasurableInv U]
namespace GlobalTheory.UnipAvg
theorem _root_.solution (ν : Measure U) [SigmaFinite ν] [ν.IsMulLeftInvariant]
    (U₀ : Subgroup U) [Countable U₀] {D : Set U} (hD : IsFundamentalDomain U₀ D ν) (hνD : ν D = 1)
    (f : U → ℝ≥0∞) (hf : ∀ b ∈ U₀, ∀ u, f (b * u) = f u) (v : U) :
    ∫⁻ u in D, f (u * v) ∂ν = ∫⁻ u in D, f u ∂ν := by
  haveI : SMulInvariantMeasure U₀ U ν := ⟨fun γ s _ => measure_preimage_mul ν (γ : U) s⟩
  haveI := isMulRightInvariant_of_covolume_one ν U₀ hD hνD
  have hD' : IsFundamentalDomain U₀ ((· * v) ⁻¹' D) ν :=
    hD.preimage_of_equiv (quasiMeasurePreserving_mul_right ν v) (e := id) Function.bijective_id
      (fun g x => mul_assoc (g : U) x v)
  rw [hD.setLIntegral_eq hD' (fun u => f (u * v)) (fun b x => by
    change f ((b : U) * x * v) = _
    rw [mul_assoc, hf _ b.2])]
  exact (measurePreserving_mul_right ν v).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.mulRight v).measurableEmbedding f D
end GlobalTheory.UnipAvg
