-- Prove2me | solution 1 for GlobalTheory.SteepMult.Filt.act_comm_eNC
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:24:56.447573+00:00
-- url     : https://prove2.me/submissions/c38c87fd-6faa-4ca1-a6fe-ae44afaaf4d4

import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_13.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationStableAndIncreasing
import Theorems.hex_69.hex_b7.Thm_GlobalTheory_SteepMult_Filt_bracket_eNC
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
theorem solution {act : Mat R S →ₗ[ℂ] Module.End ℂ V} (hlie : IsLieAct act) {Z : Mat R S} (hZ : IsKC Z)
    (x : NC R S) (w : V) :
    act Z (act (eNC x) w) = act (eNC x) (act Z w) + ∑ y, adP Z y x • act (eNC y) w := by
  have h := hlie Z (eNC x)
  rw [bracket_eNC hZ x] at h
  have h2 := congrArg (fun T : Module.End ℂ V => T w) h
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, Module.End.mul_apply] at h2
  rw [h2]; abel
