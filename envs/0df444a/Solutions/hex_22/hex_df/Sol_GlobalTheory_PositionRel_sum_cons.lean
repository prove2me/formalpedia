-- Prove2me | solution 1 for GlobalTheory.PositionRel.sum_cons
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:44:29.363657+00:00
-- url     : https://prove2.me/submissions/e7559ee6-5703-4363-8eb5-32a805f22aae

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_f5.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationStepFromSectionKernel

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
theorem _root_.solution {k : ℕ} {β : Type} [AddCommMonoid β] (f : (Fin (k + 1) → NC R S) → β) :
    ∑ g, f g = ∑ x, ∑ g' : Fin k → NC R S, f (Fin.cons x g') := by
  rw [← Fintype.sum_prod_type' (fun x (g' : Fin k → NC R S) => f (Fin.cons x g'))]
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => NC R S) _ _ (fun p => rfl)).symm
end GlobalTheory.PositionRel
