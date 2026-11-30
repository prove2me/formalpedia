-- Prove2me | solution 1 for GlobalTheory.Mom.Ex.detRep_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:24:34.696149+00:00
-- url     : https://prove2.me/submissions/aa185d36-4379-4857-811a-88acaaa74dd8

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_a8.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SubsingletonIdxZero
import Theorems.hex_7f.hex_8e.Thm_GlobalTheory_Mom_Ex_contDiff_det
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Finset Formalism.QuantumDeterminants Formalism.MainNotions.S
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Mom
attribute [instance] HRep.nG HRep.iP
variable {k r : ℕ}
open GlobalTheory.Mom.Ex
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.Mom.Ex
theorem _root_.solution (μ : Fin (2 * r + k + 1) → ℝ) (v : ℂ) :
    v ∈ smoothVecs (k := k) (r := r) (detRep k r μ).σ := by
  intro g₀ _
  refine ⟨Set.univ, fun g => g.det ^ ⌊μ 0⌋₊ * v, isOpen_univ, trivial, ?_, fun g _ _ => rfl⟩
  have h : ContDiff ℝ ∞ (fun g : Mat k r => g.det ^ ⌊μ 0⌋₊ * v) := (contDiff_det.pow _).mul contDiff_const
  exact h.contDiffOn
end GlobalTheory.Mom.Ex
