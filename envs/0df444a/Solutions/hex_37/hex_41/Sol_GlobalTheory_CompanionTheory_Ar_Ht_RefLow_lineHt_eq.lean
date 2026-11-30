-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Ht.RefLow.lineHt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:31:34.933109+00:00
-- url     : https://prove2.me/submissions/541b3129-e946-40a7-aadf-d0f8231df61c

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_1a.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineHeightBoundedUnitStatement
import Definitions.hex_c4.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AmpleHeightBoundsStatement
import Definitions.hex_79.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_WeightedFlagDegreeLowerBoundStatement
import Definitions.hex_f6.hex_40.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OrthogonalFlagDegreeComparisonStatement
import Definitions.hex_3b.hex_95.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalNormOutsideFiniteSet
import Definitions.hex_6f.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_FieldChange
import Definitions.hex_f0.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RefLowerOfFibreInput
import Theorems.hex_36.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_finsum_sum_mul_2b3913d2313b
import Theorems.hex_2b.hex_19.Thm_P2M_GroundTheory_Heights__Heights_support_log_iSup_place_finite_eb17bd99c37b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open GroundTheory.Heights₂.Heights
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Ht.RefLow
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.Ht.RefLow
theorem _root_.solution (A : HermLine ι) (L : Type) [Field L] [NumberField L] (w : (Σ k, ι k) → L)
    (hw : ∀ k, ∃ i, w ⟨k, i⟩ ≠ 0) :
    lineHt A L w = (Module.finrank ℚ L : ℝ)⁻¹ *
      (∑ k, (A.a k : ℝ) * ∑ᶠ v : FinitePlace L, Real.log (⨆ i, v (w ⟨k, i⟩)) +
        ∑ σ : L →+* ℂ, Real.log (A.h fun p => σ (w p))) := by
  unfold lineHt ptHt
  rw [finsum_sum_mul (fun k => (A.a k : ℝ)) (fun k (v : FinitePlace L) => Real.log (⨆ i, v (w ⟨k, i⟩)))]
  intro k
  refine support_log_iSup_place_finite (y := fun i => w ⟨k, i⟩) ?_
  obtain ⟨i, hi⟩ := hw k
  exact Function.ne_iff.mpr ⟨i, hi⟩
end GlobalTheory.CompanionTheory.Ar.Ht.RefLow
