-- Prove2me | solution 1 for GlobalTheory.SteepMult.Filt.kstable_range
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:02:12.094208+00:00
-- url     : https://prove2.me/submissions/5404dfdc-d877-407c-9071-493e2ced56ad

import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_13.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationStableAndIncreasing
import Theorems.hex_24.hex_5b.Thm_GlobalTheory_SteepMult_Filt_act_comm_eNC
import Theorems.hex_16.hex_01.Thm_GlobalTheory_SteepMult_Filt_act_eNC_mem_range
import Theorems.hex_03.hex_9a.Thm_GlobalTheory_SteepMult_Filt_word_cons
import Theorems.hex_65.hex_2d.Thm_GlobalTheory_SteepMult_Filt_word_mem_range
import Theorems.hex_9e.hex_e5.Thm_GlobalTheory_SteepMult_Filt_word_zero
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
theorem solution {act : Mat R S →ₗ[ℂ] Module.End ℂ V} (hlie : IsLieAct act) (N : Submodule ℂ V)
    (hN : KStable act N) (k : ℕ) : KStable act (LinearMap.range (phiN act N k)) := by
  induction k with
  | zero =>
    intro Z hZ w hw
    obtain ⟨Ψ, rfl⟩ := hw
    rw [phiN_apply, map_sum]
    refine Submodule.sum_mem _ fun g _ => ?_
    have := word_mem_range act N g (hN Z hZ _ (Ψ g).2)
    simpa [word_zero] using this
  | succ k ih =>
    intro Z hZ w hw
    obtain ⟨Ψ, rfl⟩ := hw
    rw [phiN_apply, map_sum]
    refine Submodule.sum_mem _ fun g _ => ?_
    rw [← Fin.cons_self_tail g, word_cons, Module.End.mul_apply, act_comm_eNC hlie hZ]
    have hw' := word_mem_range act N (Fin.tail g) (Ψ (Fin.cons (g 0) (Fin.tail g))).2
    refine add_mem (act_eNC_mem_range act N _ (ih Z hZ _ hw')) (Submodule.sum_mem _ fun y _ => ?_)
    exact Submodule.smul_mem _ _ (act_eNC_mem_range act N _ hw')
