-- Prove2me | solution 1 for GlobalTheory.Ker.FockAlg.th_smul
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:16:21.979149+00:00
-- url     : https://prove2.me/submissions/e04290bf-161f-4236-a086-51fc3122f364

import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum

set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open GlobalTheory.Ker
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem solution {D : D7} {S T : HSp D} (C : Ctx S T)
    (a : ℂ) {f : WO S T → ℂ} (hf : C.IsTh f) : C.IsTh (a • f) := by
  refine ⟨?_, ?_, hf.cont.const_smul a, ?_⟩
  · intro γ w
    simp only [Pi.smul_apply, smul_eq_mul, hf.quasi γ w]
    ring
  · obtain ⟨U, hU, hu⟩ := hf.level
    refine ⟨U, hU, ?_⟩
    intro u huU hfin
    funext w
    have h := congrFun (hu u huU hfin) w
    change C.ψ (symplOH S T w u) * f (w + u) = f w at h
    change C.ψ (symplOH S T w u) * (a * f (w + u)) = a * f w
    calc
      C.ψ (symplOH S T w u) * (a * f (w + u)) =
          a * (C.ψ (symplOH S T w u) * f (w + u)) := by ring
      _ = a * f w := congrArg (fun b : ℂ => a * b) h
  · intro k L hL hfin w
    exact (hf.smooth k L hL hfin w).const_smul a
