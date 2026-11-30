-- Prove2me | solution 1 for GlobalTheory.Tube.kap_tube
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:12:49.50402+00:00
-- url     : https://prove2.me/submissions/26324c55-54b6-4224-809b-0e186515ade2

import Mathlib
import Definitions.hex_20.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlkExt
import Definitions.hex_f1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPos
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_KapMulLast
import Theorems.hex_5b.hex_a9.Thm_GlobalTheory_Tube_kap_mem_iff
import Theorems.hex_d0.hex_e5.Thm_GlobalTheory_Tube_row_kap
import Theorems.hex_e9.hex_f5.Thm_GlobalTheory_Tube_nsq_mul
import Theorems.hex_e4.hex_7a.Thm_GlobalTheory_GramExp_isMatGroup_UH
import Theorems.hex_dd.hex_2d.Thm_GlobalTheory_Tube_Hd_sq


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
theorem _root_.solution (hη : η = 1 ∨ η = -1) {A : Matrix (Fin k) (Fin k) ℂ} (hA : A ∈ UH (1 : Matrix (Fin k) (Fin k) ℂ))
    {u : ℂ} (hu : ‖u‖ = 1) (t : ℝ) (g : PI.MtM (k + 1)) : PI.lmulQ (kap A u) g ∈ tubeO k η t ↔ g ∈ tubeO k η t := by
  have hG := GlobalTheory.GramExp.isMatGroup_UH _ (Hd_sq k hη)
  have hk := (kap_mem_iff hη A hu).2 hA
  show kap A u * Matrix.of g ∈ UH (Hd k η) ∧ nsq (row (kap A u * Matrix.of g)) < t ↔
    Matrix.of g ∈ UH (Hd k η) ∧ nsq (row (Matrix.of g)) < t
  rw [row_kap, nsq_mul hu]
  refine and_congr_left fun _ => ⟨fun h => ?_, fun h => hG.2.2.1 _ hk _ h⟩
  have := hG.2.2.1 _ (hG.2.2.2 _ hk).1 _ h
  rwa [← Matrix.mul_assoc, mul_eq_one_comm.1 (hG.2.2.2 _ hk).2, Matrix.one_mul] at this
end GlobalTheory.Tube
