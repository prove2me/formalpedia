-- Prove2me | solution 2 for GlobalTheory.SteepMult.Filt.act_eNC_mem_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T20:44:12.275478+00:00
-- url     : https://prove2.me/submissions/f48fde89-5230-4481-ba18-87d0ea0a78d1

import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_13.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationStableAndIncreasing
import Theorems.hex_03.hex_9a.Thm_GlobalTheory_SteepMult_Filt_word_cons
import Theorems.hex_65.hex_2d.Thm_GlobalTheory_SteepMult_Filt_word_mem_range
import Theorems.hex_d3.hex_e5.Thm_GlobalTheory_SteepMult_phiN_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
noncomputable section
open GlobalTheory GlobalTheory.SteepMult GlobalTheory.SteepMult.Filt
variable {R S : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.SteepMult.Filt
theorem _root_.solution (act : Mat R S →ₗ[ℂ] Module.End ℂ V) (N : Submodule ℂ V) {k : ℕ} (x : NC R S) {w : V}
    (hw : w ∈ LinearMap.range (phiN act N k)) : act (eNC x) w ∈ LinearMap.range (phiN act N (k + 1)) := by
  obtain ⟨Ψ, rfl⟩ := hw
  rw [phiN_apply, map_sum]
  refine Submodule.sum_mem _ fun g _ => ?_
  have := word_mem_range act N (Fin.cons x g : Fin (k + 1) → NC R S) (Ψ g).2
  rwa [word_cons, Module.End.mul_apply] at this
end GlobalTheory.SteepMult.Filt
