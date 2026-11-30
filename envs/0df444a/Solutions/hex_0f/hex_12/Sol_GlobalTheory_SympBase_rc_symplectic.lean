-- Prove2me | solution 1 for GlobalTheory.SympBase.rc_symplectic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:03:26.614346+00:00
-- url     : https://prove2.me/submissions/c329c5d2-4914-4675-a979-b20bc4448975

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_9e.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_PluriharmonicHolomorphic
import Definitions.hex_04.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapSymplecticTransform

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SympBase
variable {g : ℕ}
namespace GlobalTheory.SympBase
theorem _root_.solution (γ : Sp g) :
    (rc γ.mat)ᵀ * J (Fin g) ℂ * rc γ.mat = J (Fin g) ℂ := by
  have h := SymplecticGroup.mem_iff'.1 γ.2
  have hJ : (J (Fin g) ℝ).map Complex.ofRealHom = J (Fin g) ℂ := by
    ext (i | i) (j | j) <;> simp [J, Matrix.one_apply] <;> split_ifs <;> simp
  have h2 := congrArg (fun M => M.map Complex.ofRealHom) h
  simp only [Matrix.map_mul, hJ] at h2
  exact h2
end GlobalTheory.SympBase
