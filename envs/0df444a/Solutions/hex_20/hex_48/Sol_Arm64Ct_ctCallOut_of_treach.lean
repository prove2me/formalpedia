-- Prove2me | solution 1 for Arm64Ct.ctCallOut_of_treach
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:50:41.328978+00:00
-- url     : https://prove2.me/submissions/6e131c0b-d5e9-43e3-af55-398ae642c81b

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Theorems.hex_3d.hex_b3.Thm_Arm64Ct_lowEq_refl
import Theorems.hex_90.hex_10.Thm_Arm64Ct_reaches_of_runTo_kernel
import Theorems.hex_05.hex_9e.Thm_Arm64Ct_runTo_det_kernel

section
section
namespace Arm64Ct.PartC

open Arm64 Arm64Ct

/-- A run to a weaker stop that ends at a state of a stronger stop is a run to the stronger stop. -/
theorem runTo_narrow {prog : Program} {stop₁ stop₂ : State → Prop} {s v : State}
    {tr : List Effect} (h : RunTo prog stop₁ s v tr) (himp : ∀ u, stop₂ u → stop₁ u)
    (hv : stop₂ v) : RunTo prog stop₂ s v tr := by
  induction h with
  | here _ => exact .here hv
  | step hcont hstep _ ih => exact .step (fun h => hcont (himp _ h)) hstep (ih hv)

/-- `CtCallOut` from lockstep runs to the nested stop of every admissible pair. -/
theorem ctCallOut_of_treach (k : State → State) {Loaded Env : State → Prop}
    {Kept : State → State → Prop} {retSites : List (BitVec 64)} {Outer : BitVec 64 → Prop}
    {entry : BitVec 64} {P W : Type} {Pre : P → State → Prop} {secIn : P → Secrets}
    {secOut : P → W → State → State → Secrets} {Post : P → W → State → State → Prop}
    (H : ∀ p (s : Bool → State), (∀ b, (s b).pc = entry) → (∀ b, (s b).status = .Running) →
      (∀ b, Loaded (s b)) → (∀ b, ¬ CallStop (s b) (s b)) →
      (∀ b, Env (s b) ∧ (s b).dit = true ∧ (s b).sp.toNat % 16 = 0 ∧
        (s b).regs.read 30 ∈ retSites ∧ Pre p (s b)) →
      LowEq (secIn p) (s false) (s true) →
      TReach (kernelProgram k) (fun b => NStop Outer (s b)) s (fun S' =>
        (∀ b, CallStop (s b) (S' b)) ∧ Loaded (S' false) ∧ Loaded (S' true) ∧
        ∃ w, LowEq (secOut p w (s false) (S' false)) (S' false) (S' true) ∧
          ∀ b, Kept (s b) (S' b) ∧ (S' b).dit = (s b).dit ∧ Post p w (s b) (S' b))) :
    CtCallOut Loaded Env Kept retSites Outer (kernelProgram k) entry Pre secIn secOut Post := by
  have himp : ∀ t u, CallStop t u → NStop Outer t u := fun _ _ h => Or.inl h
  refine ⟨?_, ?_⟩
  · intro p s₁ s₂ hpc hrun hl1 hl2 hns1 hns2 hp1 hp2 hlow
    obtain ⟨_, _, _, _, _, _, _, _, epc, _, _, _, _, est, _⟩ := id hlow
    obtain ⟨tr, S', hr, he, hcs, hL1, hL2, w, hw, hpost⟩ := H p (fun b => cond b s₂ s₁)
      (by intro b; cases b
          · exact hpc
          · exact epc ▸ hpc)
      (by intro b; cases b
          · exact hrun
          · exact est ▸ hrun)
      (by intro b; cases b <;> assumption)
      (by intro b; cases b <;> assumption)
      (by intro b; cases b <;> assumption)
      hlow
    have hr' : ∀ b, RunTo (kernelProgram k) (CallStop (cond b s₂ s₁)) (cond b s₂ s₁) (S' b)
        (tr b) := fun b => runTo_narrow (hr b) (himp _) (hcs b)
    refine ⟨Arm64Ct.reaches_of_runTo_kernel k (hr' false) [], ?_⟩
    intro t₁ t₂ a₁ a₂ q1 q2
    obtain ⟨e1, e2⟩ := Arm64Ct.runTo_det_kernel k (hr' false) q1
    obtain ⟨e3, e4⟩ := Arm64Ct.runTo_det_kernel k (hr' true) q2
    subst e1 e2 e3 e4
    exact ⟨he, hL1, hL2, w, hw, hpost false, hpost true⟩
  · intro p s hpc hrun hl hns hpre v trv hv
    obtain ⟨tr, S', hr, _, hcs, _⟩ := H p (fun _ => s) (fun _ => hpc) (fun _ => hrun)
      (fun _ => hl) (fun _ => hns) (fun _ => hpre) (Arm64Ct.lowEq_refl _ _)
    have hr' := runTo_narrow (hr false) (himp _) (hcs false)
    obtain ⟨e1, e2⟩ := Arm64Ct.runTo_det_kernel k hr' hv
    subst e1 e2
    exact hr false

end Arm64Ct.PartC

end
end

section
section
namespace Arm64Ct.DevC

theorem ctCallOut_of_treach_dev : type_of% @Arm64Ct.PartC.ctCallOut_of_treach := @Arm64Ct.PartC.ctCallOut_of_treach

end Arm64Ct.DevC

end
end

section
open Arm64Ct

open Arm64 Arm64Ct

theorem solution (k : State → State) {Loaded Env : State → Prop}
    {Kept : State → State → Prop} {retSites : List (BitVec 64)} {Outer : BitVec 64 → Prop}
    {entry : BitVec 64} {P W : Type} {Pre : P → State → Prop} {secIn : P → Secrets}
    {secOut : P → W → State → State → Secrets} {Post : P → W → State → State → Prop}
    (H : ∀ p (s : Bool → State), (∀ b, (s b).pc = entry) → (∀ b, (s b).status = .Running) →
      (∀ b, Loaded (s b)) → (∀ b, ¬ CallStop (s b) (s b)) →
      (∀ b, Env (s b) ∧ (s b).dit = true ∧ (s b).sp.toNat % 16 = 0 ∧
        (s b).regs.read 30 ∈ retSites ∧ Pre p (s b)) →
      LowEq (secIn p) (s false) (s true) →
      TReach (kernelProgram k) (fun b => NStop Outer (s b)) s (fun S' =>
        (∀ b, CallStop (s b) (S' b)) ∧ Loaded (S' false) ∧ Loaded (S' true) ∧
        ∃ w, LowEq (secOut p w (s false) (S' false)) (S' false) (S' true) ∧
          ∀ b, Kept (s b) (S' b) ∧ (S' b).dit = (s b).dit ∧ Post p w (s b) (S' b))) :
    CtCallOut Loaded Env Kept retSites Outer (kernelProgram k) entry Pre secIn secOut Post := by
  apply Arm64Ct.DevC.ctCallOut_of_treach_dev <;> assumption

end
