-- Prove2me | solution 1 for GlobalTheory.UnipAvg.tsum_setLIntegral_eq_cosets
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:41:30.271951+00:00
-- url     : https://prove2.me/submissions/f499f5f0-5a8c-4e5b-9d09-5ea0153bd333

import Mathlib
import Definitions.hex_b3.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsMulRightInvariantOfCovolumeOne
import Theorems.hex_af.hex_95.Thm_GlobalTheory_UnipAvg_tsum_eq_tsum_quotient
import Theorems.hex_de.hex_37.Thm_GlobalTheory_UnipAvg_tsum_setLIntegral_eq_index

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal
open GlobalTheory GlobalTheory.UnipAvg
variable {G U : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  [Group U] [MeasurableSpace U] [MeasurableMul₂ U] [MeasurableInv U]
omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] [MeasurableInv U]
namespace GlobalTheory.UnipAvg
theorem _root_.solution (ι : U →* G) (hι : Function.Injective ι) (ν : Measure U) [ν.IsMulLeftInvariant]
    (Γ : Subgroup G) (U₀ : Subgroup U) [Countable U₀] (hle : U₀ ≤ Γ.comap ι) {D : Set U}
    (hD : IsFundamentalDomain U₀ D ν) (φ : G → ℝ≥0∞) :
    ∑' γ : Γ, ∫⁻ u in D, φ (γ * ι u) ∂ν =
      ∑' q : Γ ⧸ ι.range.subgroupOf Γ, ∑' _k : Γ.comap ι ⧸ U₀.subgroupOf (Γ.comap ι),
        ∫⁻ u, φ ((q.out : Γ) * ι u) ∂ν := by
  rw [tsum_eq_tsum_quotient (ι.range.subgroupOf Γ)]
  refine tsum_congr fun q => ?_
  rw [← tsum_setLIntegral_eq_index ν U₀ _ hle hD (fun u => φ ((q.out : Γ) * ι u))]
  let e : Γ.comap ι → ι.range.subgroupOf Γ := fun l => ⟨⟨ι l, l.2⟩, ⟨l, rfl⟩⟩
  have he : Function.Bijective e := by
    constructor
    · intro l l' h
      exact Subtype.ext (hι (congrArg (fun s : ι.range.subgroupOf Γ => ((s : Γ) : G)) h))
    · rintro ⟨⟨γ, hγ⟩, ⟨l, hl⟩⟩
      have hl' : ι l = γ := hl
      subst hl'
      exact ⟨⟨l, hγ⟩, rfl⟩
  rw [← (Equiv.ofBijective e he).tsum_eq]
  refine tsum_congr fun l => lintegral_congr fun u => ?_
  simp [e, mul_assoc]
end GlobalTheory.UnipAvg
