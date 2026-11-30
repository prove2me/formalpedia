-- Prove2me | solution 1 for GlobalTheory.Tube.entry_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:33:02.583114+00:00
-- url     : https://prove2.me/submissions/28c4f123-4d83-47f5-8e66-8f89a4771ce2

import Mathlib
import Definitions.hex_20.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlkExt
import Definitions.hex_f1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPos
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_KapMulLast
import Theorems.hex_bd.hex_b6.Thm_GlobalTheory_Tube_nsq_nonneg
import Theorems.hex_de.hex_11.Thm_GlobalTheory_Tube_col_id
import Theorems.hex_9f.hex_dd.Thm_GlobalTheory_Tube_row_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.Tube
variable {k : ℕ} {η : ℝ}
namespace GlobalTheory.Tube
theorem _root_.solution (hη : η = 1 ∨ η = -1) {g : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} (hg : g ∈ UH (Hd k η))
    (h : nsq (row g) ≤ 1) (i j : Fin (k + 1)) : ‖g i j‖ ≤ 2 := by
  have h0 := nsq_nonneg (row g)
  have hl : ∀ j, ‖g (Fin.last k) j‖ ^ 2 ≤ 2 := fun j => by
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [row_id hη hg]; rcases hη with h' | h' <;> rw [h'] <;> linarith
    · have : ‖row g j‖ ^ 2 ≤ nsq (row g) :=
        Finset.single_le_sum (f := fun j => ‖row g j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ j)
      exact this.trans (by linarith)
  have : ‖g i j‖ ^ 2 ≤ 2 ^ 2 := by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · linarith [hl j]
    · have h1 : ‖g i.castSucc j‖ ^ 2 ≤ ∑ i : Fin k, ‖g i.castSucc j‖ ^ 2 :=
        Finset.single_le_sum (f := fun i : Fin k => ‖g i.castSucc j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
      have h2 := col_id hg j
      have h3 := hl j
      have h4 : 0 ≤ ‖g (Fin.last k) j‖ ^ 2 := by positivity
      rcases hη with h' | h' <;> rw [h'] at h2 <;> split_ifs at h2 <;> linarith
  exact abs_le_of_sq_le_sq' this (by norm_num) |>.2
end GlobalTheory.Tube
