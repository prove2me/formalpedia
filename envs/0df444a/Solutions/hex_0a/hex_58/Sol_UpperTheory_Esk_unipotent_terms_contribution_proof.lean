-- Prove2me | solution 1 for UpperTheory.Esk.unipotent_terms_contribution_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:29:03.324686+00:00
-- url     : https://prove2.me/submissions/32164bab-74f9-4bd2-82de-a2f960b1546e

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_1b.hex_4b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_UnipotentTermsContributionProof
import Theorems.hex_7e.hex_0a.Thm_UpperTheory_Esk_UnipotentTermsContribution_diag
import Theorems.hex_0b.hex_b4.Thm_UpperTheory_Esk_UnipotentTermsContribution_transport

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory.Esk.UnipotentTermsContribution
namespace UpperTheory.Esk
theorem _root_.solution : UpperTheory.Esk.C1 → UpperTheory.Esk.E0a → UpperTheory.Esk.KernelTermsInvariantBounded → UpperTheory.Esk.E0d → UpperTheory.Esk.DiagonalTruncatedIntegralZero → UpperTheory.Esk.F6 := by
  intro _ hE0a hE0c hE0d hF6b F I Gf ι _ _ _ _ D k a hH T hT γ ω hγ β hβ hint
  by_cases hTe : D.Te a γ.out (D.rep ω) = 0
  · have hz : ∀ z, β z • (D.LamF T γ).indicator (D.kk k a γ) (ω, z) = 0 := by
      intro z
      simp [Dat.kk, Dat.kt, hTe]
    simp [hz]
  obtain ⟨-, -, hP, -⟩ := hE0a F I Gf D hH.ax
  obtain ⟨-, hkk, -, -, h5, h6⟩ := hE0c F I Gf ι D k a hH
  obtain ⟨-, -, -, -, -, -, -, hLamF, -, hex, -⟩ := hE0d F I Gf D hH.ax
  obtain ⟨i, hi⟩ := h5 γ ω hTe
  obtain ⟨-, hdisc⟩ := h6 γ ω i hi
  simp only [IsEll, not_forall, not_not] at hγ
  obtain ⟨s, hs0, c, hc⟩ := hγ
  obtain ⟨δ1, hδ1⟩ := hex s hs0
  obtain ⟨δ0, h01, h10⟩ := diag γ.out s c hc hdisc δ1 hδ1
  refine transport D hP k a T hkk (fun γ δ y => (hLamF T γ).2 δ y) γ ω (δ0 : PG F)
    ((δ0 * γ.out * δ0⁻¹ : GL (Fin 2) F) : PG F) ?_ ?_ β hβ hint
  · rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.out_eq']
  · intro β' hβ' hint'
    exact hF6b F I Gf ι D k a hH T hT (δ0 * γ.out * δ0⁻¹) ((δ0 : PG F) • ω) h01 h10 β' hβ' hint'
end UpperTheory.Esk
