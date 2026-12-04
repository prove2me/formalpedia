-- Prove2me | solution 1 for GlobalTheory.PositionRel.phiN_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:29:23.46287+00:00
-- url     : https://prove2.me/submissions/b0647d2a-6ff7-4123-9e4a-9e2e577e22e0

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_f5.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationStepFromSectionKernel
import Theorems.hex_d0.hex_08.Thm_GlobalTheory_PositionRel_word_cons
import Theorems.hex_22.hex_df.Thm_GlobalTheory_PositionRel_sum_cons
import Theorems.hex_d3.hex_e5.Thm_GlobalTheory_SteepMult_phiN_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
open GlobalTheory GlobalTheory.PositionRel
variable {R S : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable (act : Mat R S →ₗ[ℂ] Module.End ℂ V) (N : Submodule ℂ V)
namespace GlobalTheory.PositionRel
theorem _root_.solution (k : ℕ) (Ψ : (Fin (k + 1) → NC R S) → N) :
    phiN act N (k + 1) Ψ = ∑ x, act (eNC x) (phiN act N k (fun g' => Ψ (Fin.cons x g'))) := by
  rw [phiN_apply, sum_cons]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [phiN_apply, map_sum]
  refine Finset.sum_congr rfl fun g' _ => ?_
  rw [word_cons, Module.End.mul_apply]
end GlobalTheory.PositionRel
