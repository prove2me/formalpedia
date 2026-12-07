-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals.exists_box_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:17:07.012856+00:00
-- url     : https://prove2.me/submissions/521f0d73-22f5-4aca-9925-b71a214c5ac9

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_af.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergThirdOfSecondFourth
import Theorems.hex_b8.hex_ef.Thm_GlobalTheory_CompanionTheory_RankinSelbergTorusIntegrals_exists_inv_sb
import Theorems.hex_a0.hex_b4.Thm_GlobalTheory_CompanionTheory_RankinSelbergTorusIntegrals_exists_supp_sb
import Theorems.hex_da.hex_54.Thm_GlobalTheory_CompanionTheory_RankinSelbergTorusIntegrals_pf_eq_zero_of_u
import Theorems.hex_1e.hex_0d.Thm_GlobalTheory_CompanionTheory_RankinSelbergTorusIntegrals_partial_fourier_eventually_zero
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_CompanionTheory_RankinSelbergTorusIntegrals_continuous_pf
import Theorems.hex_f3.hex_df.Thm_GroundTheory_LocalField_valBall_antitone


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open GroundTheory.LocalField GroundTheory.Automorphic
open Ad3 Ad3.R
open scoped ValuativeRel ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals
theorem _root_.solution {ψ : AddChar F Circle} (hψ : Continuous ψ) (hψ1 : ψ ≠ 1) {φ : (Fin 2 → F) → ℂ} (hφ : SB φ) :
    ∃ (M : ℤ) (C : ℝ), (∀ u t, ‖pf ψ φ u t‖ ≤ C) ∧ ∀ u t, pf ψ φ u t ≠ 0 → u ∈ valBall F M ∧ t ∈ valBall F M := by
  obtain ⟨N, hN⟩ := exists_inv_sb hφ
  obtain ⟨M₁, hM₁⟩ := exists_supp_sb hφ
  obtain ⟨M₂, hM₂⟩ := partial_fourier_eventually_zero hψ1 hN
  set M := min M₁ M₂
  have hsup : ∀ u t, pf ψ φ u t ≠ 0 → u ∈ valBall F M ∧ t ∈ valBall F M := by
    intro u t h
    refine ⟨valBall_antitone (min_le_left _ _) ?_, valBall_antitone (min_le_right _ _) ?_⟩
    · by_contra hu
      exact h (pf_eq_zero_of_u hM₁ hu t)
    · by_contra ht
      exact h (hM₂ u t ht)
  have hcs : HasCompactSupport fun p : F × F => pf ψ φ p.1 p.2 := by
    refine HasCompactSupport.intro ((isCompact_valBall (K := F) M).prod (isCompact_valBall (K := F) M)) ?_
    intro p hp
    by_contra h
    exact hp ⟨(hsup _ _ h).1, (hsup _ _ h).2⟩
  obtain ⟨C, hC⟩ := (continuous_pf hψ hφ).bounded_above_of_compact_support hcs
  exact ⟨M, C, fun u t => hC (u, t), hsup⟩
end GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals
