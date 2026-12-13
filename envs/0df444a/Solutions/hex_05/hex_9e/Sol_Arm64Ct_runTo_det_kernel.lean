-- Prove2me | solution 1 for Arm64Ct.runTo_det_kernel
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:40:48.662997+00:00
-- url     : https://prove2.me/submissions/74ef9160-c52a-4bee-b49f-f55acff85c82

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

section
section
/-! # Part A of the Arm64Ct proof library: steps, runs, traces, low equivalence. -/

namespace Arm64Ct.PartA

open Arm64 Arm64Ct

/-! ## 1. Steps, runs and traces -/

theorem step_det_kernel (k : State → State) {s t u : State}
    (h1 : Step (kernelProgram k) s t) (h2 : Step (kernelProgram k) s u) : t = u := by
  cases h1 with
  | exec _ f1 n1 =>
    cases h2 with
    | exec _ f2 _ => rw [f1] at f2; cases f2; rfl
    | exec_svc _ f2 _ => rw [f1] at f2; cases f2; exact absurd rfl n1
    | halt_unmapped _ f2 => rw [f1] at f2; cases f2
  | exec_svc _ f1 v1 =>
    cases h2 with
    | exec _ f2 n2 => rw [f1] at f2; cases f2; exact absurd rfl n2
    | exec_svc _ _ v2 =>
      obtain ⟨r1, a1, e1⟩ := v1
      obtain ⟨r2, a2, e2⟩ := v2
      have a1' : r1 = k s := a1
      have a2' : r2 = k s := a2
      rw [e1, e2, a1', a2']
    | halt_unmapped _ f2 => rw [f1] at f2; cases f2
  | halt_unmapped _ f1 =>
    cases h2 with
    | exec _ f2 _ => rw [f1] at f2; cases f2
    | exec_svc _ f2 _ => rw [f1] at f2; cases f2
    | halt_unmapped _ _ => rfl

theorem runTo_det_kernel (k : State → State) {stop : State → Prop} {s t u : State}
    {a b : List Effect} (h1 : RunTo (kernelProgram k) stop s t a)
    (h2 : RunTo (kernelProgram k) stop s u b) : t = u ∧ a = b := by
  induction h1 generalizing u b with
  | here h =>
    cases h2 with
    | here _ => exact ⟨rfl, rfl⟩
    | step hc _ _ => exact absurd h hc
  | step hc hs _ ih =>
    cases h2 with
    | here h => exact absurd h hc
    | step _ hs' hr' =>
      cases step_det_kernel k hs hs'
      obtain ⟨e1, e2⟩ := ih hr'
      exact ⟨e1, by rw [e2]⟩

/-! ## 2. Low equivalence -/

end Arm64Ct.PartA

end
end

section
section
namespace Arm64Ct.DevA

theorem runTo_det_kernel_dev : type_of% @Arm64Ct.PartA.runTo_det_kernel := @Arm64Ct.PartA.runTo_det_kernel

end Arm64Ct.DevA

end
end

section
open Arm64Ct

open Arm64 Arm64Ct

theorem solution (k : State → State) {stop : State → Prop} {s t u : State}
    {a b : List Effect} (h1 : RunTo (kernelProgram k) stop s t a)
    (h2 : RunTo (kernelProgram k) stop s u b) : t = u ∧ a = b := by
  apply Arm64Ct.DevA.runTo_det_kernel_dev <;> assumption

end
