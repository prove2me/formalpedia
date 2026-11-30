-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Equi.squeeze_of_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:25:59.594423+00:00
-- url     : https://prove2.me/submissions/27e1c403-7585-4a3b-8656-c58cc5d43389

import Mathlib
import Definitions.hex_0a.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetOff
import Definitions.hex_2b.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeCosetScaledRiemannSumStatement
import Definitions.hex_34.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantBoxApproximationStatement
import Definitions.hex_13.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetCongruenceRefinementStatement
import Definitions.hex_86.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetEmptyPlacesLatticeStatement
import Definitions.hex_c0.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetUnitIdealIntegralStatement
import Definitions.hex_fa.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Equidistribution
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Equi
namespace GlobalTheory.CompanionTheory.Equi
theorem _root_.solution {α : Type} {l : Filter α} {A : α → ℝ} {a K : ℝ} (hK : 0 ≤ K)
    (h : ∀ δ : ℝ, 0 < δ → ∃ (B E : α → ℝ) (b e : ℝ), Tendsto B l (𝓝 b) ∧ Tendsto E l (𝓝 e) ∧
      (∀ᶠ t in l, |A t - B t| ≤ δ * E t) ∧ |b - a| ≤ δ * K ∧ e ≤ K) : Tendsto A l (𝓝 a) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have hK1 : 0 < K + 1 := by linarith
  set δ := η / (4 * (K + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδK : δ * (K + 1) = η / 4 := by rw [hδ]; field_simp
  obtain ⟨B, E, b, e, hB, hE, hAB, hb, he⟩ := h δ hδ0
  have h1 := (Metric.tendsto_nhds.1 hB) (η / 4) (by linarith)
  have h2 : ∀ᶠ t in l, E t < K + 1 := hE.eventually (gt_mem_nhds (by linarith))
  filter_upwards [h1, h2, hAB] with t t1 t2 t3
  rw [Real.dist_eq] at t1 ⊢
  have t4 : δ * E t ≤ δ * (K + 1) := by gcongr
  have t5 : δ * K ≤ δ * (K + 1) := by gcongr; linarith
  have e1 : A t - a = (A t - B t) + (B t - b) + (b - a) := by ring
  rw [e1]
  calc _ ≤ |A t - B t| + |B t - b| + |b - a| := abs_add_three _ _ _
    _ < η := by linarith
end GlobalTheory.CompanionTheory.Equi
