-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_periodLattice_eq_472aae0a29de
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:42:56.871737+00:00
-- url     : https://prove2.me/submissions/e83c690a-2024-4a50-a453-9e38eea71cab

import Mathlib
import Definitions.hex_91.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_Statements
import Definitions.hex_58.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_IsOpenKappaOpenNeighbourhood
import Definitions.hex_92.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_CovolumeLeadingEqGramCovolFirstBlock
import Theorems.hex_4d.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_intVecC_zero_7536586050ef
import Theorems.hex_93.hex_be.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_intVecC_add_65bcd63d6138
import Theorems.hex_ad.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_intVecC_smul_c44289067625
import Theorems.hex_81.hex_98.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_intVecC_single_ad3547b74b0a
import Theorems.hex_ce.hex_30.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_intVecC_eq_sum_8310047e9bcc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.MatrixChart
open Matrix
noncomputable section
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.MatrixChart
theorem _root_.solution {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    GroundTheory.Heights₂.Heights.periodLattice τ = (_root_.GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.MatrixChart.periodLattice τ : Set (Fin g → ℂ)) := by
  ext w
  constructor
  · rintro ⟨a, n, rfl⟩
    rw [SetLike.mem_coe, intVecC_eq_sum, intVecC_eq_sum, Matrix.mulVec_sum]
    refine add_mem (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Or.inl ⟨j, rfl⟩))) (Submodule.sum_mem _ fun j _ => ?_)
    rw [Matrix.mulVec_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨j, rfl⟩))
  · intro hw
    rw [SetLike.mem_coe, periodLattice] at hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨Pi.single j 1, 0, by rw [intVecC_single, intVecC_zero, mulVec_zero, add_zero]⟩
      · exact ⟨0, Pi.single j 1, by rw [intVecC_single, intVecC_zero, zero_add]⟩
    | zero => exact ⟨0, 0, by rw [intVecC_zero, mulVec_zero, add_zero]⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, n, rfl⟩ := hx
      obtain ⟨a', n', rfl⟩ := hy
      exact ⟨a + a', n + n', by rw [intVecC_add, intVecC_add, mulVec_add]; abel⟩
    | smul c x _ hx =>
      obtain ⟨a, n, rfl⟩ := hx
      exact ⟨c • a, c • n, by rw [intVecC_smul, intVecC_smul, mulVec_smul, smul_add]⟩
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.MatrixChart
