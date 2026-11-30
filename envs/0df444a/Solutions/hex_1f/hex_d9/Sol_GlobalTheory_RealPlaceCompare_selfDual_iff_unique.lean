-- Prove2me | solution 1 for GlobalTheory.RealPlaceCompare.selfDual_iff_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:49:43.454791+00:00
-- url     : https://prove2.me/submissions/6f6a6da5-3d8c-412f-a923-46a5c8e5852c

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_de.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ActionCoordinates
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_aa.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqIsMulRightInvariant
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_1a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyCompactDualHaar
import Definitions.hex_de.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LintegralComplexEqLintegralSqrtMulExpStatement
import Definitions.hex_62.hex_87.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFibreFamilyEqAtContinuityPointStatement
import Definitions.hex_1b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBorelSectionUnitaryOrbitQuadricStatement
import Definitions.hex_3c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FourierInversionHaarSymmFormStatement
import Definitions.hex_82.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MeasurePreservingGlue
import Theorems.hex_a0.hex_71.Thm_GlobalTheory_RealPlaceCompare_exists_test
import Theorems.hex_d3.hex_b5.Thm_GlobalTheory_RealPlaceCompare_selfDual_iff_of_bilin
import Theorems.hex_d3.hex_39.Thm_Formalism_MainNotions_GlobalTheoryTheory_GenusMassVolumes_SelfDual_eq_of_test


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RealPlaceCompare
open MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke
open scoped ENNReal
variable {P Q P' Q' : ℕ}
namespace GlobalTheory.RealPlaceCompare
theorem _root_.solution {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (e : ℝ) (β : V → V → ℝ)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : ∀ x y, e * β x y = B x y) (hs : ∀ x y, B x y = B y x)
    (hn : ∀ x, (∀ y, B x y = 0) → x = 0) (μ₀ : Measure V) (hμ₀ : μ₀.IsAddHaarMeasure) :
    SelfDual μ₀ (fun x y => Complex.exp (2 * Real.pi * Complex.I * ((e * β x y : ℝ) : ℂ))) ↔
      ∀ μ : Measure V, μ.IsAddHaarMeasure → (ActionCoordinates.IsSelfDualFor e β μ ↔ μ = μ₀) := by
  constructor
  · intro h μ hμ
    have h' := (selfDual_iff_of_bilin e β B hB hs hn μ₀ hμ₀).1 h
    refine ⟨fun h2 => ?_, fun h2 => h2 ▸ h'⟩
    obtain ⟨Φ₀, h0, h1⟩ := exists_test V
    exact SelfDual.eq_of_test h ((selfDual_iff_of_bilin e β B hB hs hn μ hμ).2 h2) Φ₀
      Φ₀.continuous h0 (h' Φ₀).2.1 0 (by rw [neg_zero, h1]; exact one_ne_zero)
  · intro h
    exact (selfDual_iff_of_bilin e β B hB hs hn μ₀ hμ₀).2 ((h μ₀ hμ₀).2 rfl)
end GlobalTheory.RealPlaceCompare
