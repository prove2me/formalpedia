-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_covolume_eq_gramCovol_32a58a26729f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:21:44.814002+00:00
-- url     : https://prove2.me/submissions/72aa9feb-0300-43d9-a3ed-705ff0cc6a29

import Mathlib
import Definitions.hex_91.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_Statements
import Definitions.hex_58.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_IsOpenKappaOpenNeighbourhood
import Definitions.hex_92.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_CovolumeLeadingEqGramCovolFirstBlock
import Theorems.hex_b2.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_gram_det_eq_of_span_eq_f139998770b0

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
theorem _root_.solution {g k : ℕ} (Y : Matrix (Fin g) (Fin g) ℝ) (v : Fin k → Fin g → ℂ)
    (hv : LinearIndependent ℤ v) :
    GroundTheory.Heights₂.Heights.covolume Y v = gramCovol Y (Submodule.span ℤ (Set.range v)) := by
  unfold gramCovol
  have hS : {x : ℝ | ∃ (q : ℕ) (b : Fin q → Fin g → ℂ), LinearIndependent ℤ b ∧
      Submodule.span ℤ (Set.range b) = Submodule.span ℤ (Set.range v) ∧
      x = Real.sqrt (Matrix.of (fun i j => realIP Y (b i) (b j))).det} =
      {GroundTheory.Heights₂.Heights.covolume Y v} := by
    ext x
    constructor
    · rintro ⟨q, b, hb, hs, rfl⟩
      rw [Set.mem_singleton_iff, gram_det_eq_of_span_eq Y v hv b hb hs]
      rfl
    · rintro rfl
      exact ⟨k, v, hv, rfl, rfl⟩
  rw [hS, csInf_singleton]
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.MatrixChart
