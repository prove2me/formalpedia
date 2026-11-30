-- Prove2me | Definitions.hex_45.hex_ed.Def_HCLS_C4
-- name    : HCLS_C4
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T12:49:36.646031+00:00
-- url     : https://prove2.me/theorems/45ed19bc-0dff-55b4-9449-3af6f96c863c
-- title:
--   HCLS library C4: rounded unfolding on the frame stack
-- statement:
--   Library unit for the hard-core local sampler (simplified rational factory): verified machine code that computes the rounded depth-H unfolding of the deletion computation tree by an iterative depth-first search over memory frames, with cost polynomial in the stack height.
-- source:
--   Library for: Thomas Chen, Perfect Local Sampling and Subquadratic Counting below the Hard-Core Uniqueness Threshold, STOC 2027 submission #462, Theorem 1 (simplified rational-coefficient factory).

import Definitions.hex_91.hex_4e.Def_HCLS_B2

section
namespace HCLS
open HardCoreLocalSampling.Local

namespace UNF

def straight : List Instr → Stmt
  | [] => .skip
  | i :: l => .seq (.ins i) (straight l)

abbrev rJ : ℕ := 300
abbrev rHt : ℕ := 301
abbrev rOut : ℕ := 302
abbrev rT : ℕ := 303
abbrev rFn : ℕ := 304
abbrev rDd : ℕ := 305
abbrev rCur : ℕ := 306
abbrev rPh : ℕ := 307
abbrev rAcc : ℕ := 308
abbrev rPw : ℕ := 309
abbrev rX : ℕ := 310
abbrev rW : ℕ := 311
abbrev rG : ℕ := 313
abbrev rV : ℕ := 315
abbrev aP : ℕ := 300
abbrev lX : ℕ := 300
abbrev lC : ℕ := 301

def push1 (lr pr : ℕ) : List Instr :=
  [.n2a aP rFn, .lstore aP lr, .ainc aP, .ainc aP, .nstore aP pr, .adec aP, .nstore aP rZ,
    .ainc aP, .ainc aP, .nstore aP rONE, .ainc aP, .ainc aP, .ainc aP, .mul rW rA rK2,
    .nstore aP rW]

def pushZ : List Instr := [.n2a aP rFn, .nstore aP rZ]

def pushR : List Instr := [.ncopy (blk bResid 0) rT]

def push2 : List Instr := [.add rT rT rONE, .add rFn rFn rFS]

def pushCode (resid : Stmt) (lr pr : ℕ) : Stmt :=
  .seq (straight (push1 lr pr))
    (.seq (.ite (.njz pr) (straight pushZ) (.seq (straight pushR) resid)) (straight push2))

def headL : List Instr :=
  [.sub rG rFn rFS, .n2a aP rG, .nload rDd aP, .ainc aP, .nload rCur aP, .ainc aP, .nload rPh aP]

def childL : List Instr :=
  [.add rCur rCur rONE, .adec aP, .nstore aP rCur, .add rX rG rCur, .n2a aP rX, .lload lC aP,
    .nconst rW 6, .add rX rG rW, .n2a aP rX, .nload rPw aP, .mul rPw rPw rK2, .nstore aP rPw,
    .sub rPh rPh rONE]

def zeroL : List Instr := [.ncopy rV rZ]

def popValL : List Instr :=
  [.ainc aP, .nload rAcc aP, .ainc aP, .ainc aP, .ainc aP, .nload rPw aP, .mul rX rB rAcc,
    .div rV rPw rX]

def popL : List Instr := [.sub rT rT rONE, .sub rFn rFn rFS]

def parentL : List Instr :=
  [.sub rG rFn rFS, .nconst rW 3, .add rX rG rW, .n2a aP rX, .nload rAcc aP, .add rW rK2 rV,
    .mul rAcc rAcc rW, .nstore aP rAcc]

def outL : List Instr := [.ncopy rOut rV]

def popCode : Stmt :=
  .seq (.ite (.njz rPh) (straight zeroL) (straight popValL))
    (.seq (straight popL) (.ite (.njlt rJ rT) (straight parentL) (straight outL)))

def bodyCode (resid : Stmt) : Stmt :=
  .seq (straight headL)
    (.ite (.njlt rCur rDd) (.seq (straight childL) (pushCode resid lC rPh)) popCode)

def initL : List Instr := [.ncopy rT rJ, .mul rFn rFS rJ]

abbrev Cl : Cond := .njlt rJ rT

end UNF

open UNF in

def unfCode (resid : Stmt) : Stmt :=
  .seq (straight initL) (.seq (pushCode resid lX rHt) (.loop Cl (bodyCode resid)))

namespace UNF

variable {O : Oracle} {ξ : ℕ → ℕ → Bool}

def NoFlip : Instr → Prop
  | .flip _ => False
  | _ => True

theorem noFlip_ne {i : Instr} (h : NoFlip i) : ∀ d, i ≠ .flip d := by
  intro d hd; subst hd; exact h

def run (O : Oracle) (ξ : ℕ → ℕ → Bool) (c : Config) (l : List Instr) : Config :=
  l.foldl (exec O (fun _ => false) ξ) c

theorem straight_dexec (l : List Instr) (hl : ∀ i ∈ l, NoFlip i) (c : Config) :
    DExec O ξ (straight l) c (run O ξ c l) := by
  induction l generalizing c with
  | nil => exact DExec.skip c
  | cons i l ih =>
    have hi : NoFlip i := hl i (List.mem_cons_self ..)
    exact DExec.seq _ _ _ _ _ (DExec.ins i c (noFlip_ne hi))
      (ih (fun i' h' => hl i' (List.mem_cons_of_mem _ h')) _)

theorem straight_WF (l : List Instr) (hl : ∀ i ∈ l, instrPlain i = true) :
    (straight l).WF = true := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [straight, Stmt.WF, Bool.and_eq_true]
    exact ⟨hl i (List.mem_cons_self ..), ih (fun i' h' => hl i' (List.mem_cons_of_mem _ h'))⟩

inductive Steps (O : Oracle) (ξ : ℕ → ℕ → Bool) (C : Cond) (s : Stmt) : Config → Config → Prop
  | refl (c : Config) : Steps O ξ C s c c
  | step (c c₁ c₂ : Config) : C.holds c = true → DExec O ξ s (C.after c) c₁ →
      Steps O ξ C s (jmpC c₁) c₂ → Steps O ξ C s c c₂

theorem Steps.trans {C : Cond} {s : Stmt} {c₁ c₂ c₃ : Config} (h₁ : Steps O ξ C s c₁ c₂)
    (h₂ : Steps O ξ C s c₂ c₃) : Steps O ξ C s c₁ c₃ := by
  induction h₁ with
  | refl c => exact h₂
  | step c c₁ c₂ hc hd _ ih => exact Steps.step _ _ _ hc hd (ih h₂)

theorem Steps.loop {C : Cond} {s : Stmt} {c c' c'' : Config} (h : Steps O ξ C s c c')
    (h' : DExec O ξ (.loop C s) c' c'') : DExec O ξ (.loop C s) c c'' := by
  induction h with
  | refl c => exact h'
  | step c c₁ c₂ hc hd _ ih => exact DExec.loopT _ _ _ _ _ hc hd (ih h')

theorem Steps.one {C : Cond} {s : Stmt} {c c₁ : Config} (hc : C.holds c = true)
    (hd : DExec O ξ s (C.after c) c₁) : Steps O ξ C s c (jmpC c₁) :=
  Steps.step _ _ _ hc hd (Steps.refl _)

theorem sz_le_self (n : ℕ) : Nat.size n ≤ n := Nat.size_le.mpr n.lt_two_pow_self

theorem sz_le_of_le {n Z : ℕ} (h : n ≤ Z) : Nat.size n ≤ Z := (sz_le_self n).trans h

def OpsLe (Z : ℕ) (c : Config) : Instr → Prop
  | .lload _ a => c.A a ≤ Z
  | .lstore a _ => c.A a ≤ Z
  | .ainc d => c.A d ≤ Z
  | .adec d => c.A d ≤ Z
  | .n2a _ s => c.N s ≤ Z
  | .nconst _ v => v ≤ Z
  | .ncopy _ s => c.N s ≤ Z
  | .nload _ a => c.A a ≤ Z ∧ c.Nm (c.A a) ≤ Z
  | .nstore a s => c.A a ≤ Z ∧ c.N s ≤ Z
  | .add _ x y => c.N x ≤ Z ∧ c.N y ≤ Z
  | .sub _ x y => c.N x ≤ Z ∧ c.N y ≤ Z
  | .mul _ x y => c.N x ≤ Z ∧ c.N y ≤ Z
  | .div _ x y => c.N x ≤ Z ∧ c.N y ≤ Z
  | _ => False

def OpsAll (O : Oracle) (ξ : ℕ → ℕ → Bool) (Z : ℕ) : Config → List Instr → Prop
  | _, [] => True
  | c, i :: l => OpsLe Z c i ∧ OpsAll O ξ Z (exec O (fun _ => false) ξ c i) l

theorem ops_noFlip {Z : ℕ} {c : Config} {i : Instr} (h : OpsLe Z c i) : NoFlip i := by
  cases i <;> simp_all [OpsLe, NoFlip]

theorem charge_le (Z lb : ℕ) (c : Config) (i : Instr) (hi : OpsLe Z c i) (hL : LabOK lb c)
    (ω : ℕ → Bool) :
    (exec O ω ξ c i).word ≤ c.word + (Z + 2) ^ 2 ∧
      (exec O ω ξ c i).bit ≤ c.bit + (lb + 1) * (Z + 2) ^ 2 := by
  have hsq : ∀ a b : ℕ, a ≤ Z → b ≤ Z → (a + 1) * (b + 1) ≤ (Z + 1) * (Z + 1) := fun a b ha hb =>
    Nat.mul_le_mul (by omega) (by omega)
  have hZ : (Z + 1) * (Z + 1) + 1 ≤ (Z + 2) ^ 2 := by nlinarith
  have hZ1 : 4 * Z + 4 ≤ (Z + 2) ^ 2 := by nlinarith
  have hl1 : (Z + 2) ^ 2 ≤ (lb + 1) * (Z + 2) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
  have hl2 : 2 * Z + lb + 2 ≤ (lb + 1) * (Z + 2) ^ 2 := by nlinarith
  have hs : ∀ n, n ≤ Z → Nat.size n ≤ Z := fun n h => sz_le_of_le h
  have hLL := hL.1
  have hLm := hL.2
  cases i <;> simp only [OpsLe] at hi <;> simp only [exec, Config.charge, Config.next, sz]
  case lload d a =>
    have := hs _ hi; have := hLm (c.A a); constructor <;> omega
  case lstore a s' =>
    have := hs _ hi; have := hLL s'; constructor <;> omega
  case ainc d => have := hs _ hi; constructor <;> omega
  case adec d => have := hs _ hi; constructor <;> omega
  case n2a d s' => have := hs _ hi; constructor <;> omega
  case nconst d v => have := hs _ hi; constructor <;> omega
  case ncopy d s' => have := hs _ hi; constructor <;> omega
  case nload d a => have := hs _ hi.1; have := hs _ hi.2; constructor <;> omega
  case nstore a s' => have := hs _ hi.1; have := hs _ hi.2; constructor <;> omega
  case add d x y =>
    have := hs _ hi.1; have := hs _ hi.2
    have : Nat.size (c.N x + c.N y) ≤ 2 * Z := sz_le_of_le (by omega)
    constructor <;> omega
  case sub d x y =>
    have := hs _ hi.1; have := hs _ hi.2
    have : Nat.size (c.N x - c.N y) ≤ Z := sz_le_of_le (by omega)
    constructor <;> omega
  case mul d x y =>
    have := hsq _ _ (hs _ hi.1) (hs _ hi.2); constructor <;> omega
  case div d x y =>
    have := hsq _ _ (hs _ hi.1) (hs _ hi.2); constructor <;> omega

theorem labOK_exec_ops {Z lb : ℕ} {c : Config} {i : Instr} (hi : OpsLe Z c i) (hL : LabOK lb c)
    (ω : ℕ → Bool) : LabOK lb (exec O ω ξ c i) := by
  obtain ⟨hLL, hLm⟩ := hL
  cases i <;> simp only [OpsLe] at hi <;> simp only [exec, Config.charge, Config.next, LabOK] <;>
    first | exact ⟨hLL, hLm⟩ | skip
  case lload d a =>
    refine ⟨fun i => ?_, hLm⟩
    rcases eq_or_ne i d with rfl | h
    · simp [hLm]
    · simp [Function.update_of_ne h, hLL]
  case lstore a s' =>
    refine ⟨hLL, fun i => ?_⟩
    rcases eq_or_ne i (c.A a) with rfl | h
    · simp [hLL]
    · simp [Function.update_of_ne h, hLm]

theorem run_cost (Z lb : ℕ) : ∀ (l : List Instr) (c : Config), LabOK lb c → OpsAll O ξ Z c l →
    (run O ξ c l).word ≤ c.word + l.length * (Z + 2) ^ 2 ∧
      (run O ξ c l).bit ≤ c.bit + l.length * ((lb + 1) * (Z + 2) ^ 2) ∧
      LabOK lb (run O ξ c l) ∧ (∀ i ∈ l, NoFlip i)
  | [], c, hL, _ => by simp [run, hL]
  | i :: l, c, hL, ⟨hi, hl⟩ => by
    obtain ⟨hw, hb⟩ := charge_le (O := O) (ξ := ξ) Z lb c i hi hL (fun _ => false)
    obtain ⟨h1, h2, h3, h4⟩ := run_cost Z lb l _ (labOK_exec_ops hi hL _) hl
    refine ⟨?_, ?_, h3, ?_⟩
    · simp only [run, List.foldl_cons, List.length_cons] at h1 ⊢; nlinarith
    · simp only [run, List.foldl_cons, List.length_cons] at h2 ⊢; nlinarith
    · intro i' hi'
      rcases List.mem_cons.mp hi' with rfl | h
      · exact ops_noFlip hi
      · exact h4 i' h

open Function

def Eff (c c' : Config) (N A L Lm Nm : ℕ → ℕ) : Prop :=
  c'.N = N ∧ c'.A = A ∧ c'.L = L ∧ c'.Lm = Lm ∧ c'.Nm = Nm ∧ c'.Am = c.Am ∧ c'.result = c.result

open Function

theorem head_run (c : Config) :
    let G := c.N rFn - c.N rFS
    Eff c (run O ξ c headL)
      (update (update (update (update c.N rG G) rDd (c.Nm G)) rCur (c.Nm (G + 1))) rPh (c.Nm (G + 2)))
      (update c.A aP (G + 2)) c.L c.Lm c.Nm := by
  simp [Eff, run, headL, exec, Config.next, Config.charge]

theorem child_run (c : Config) (hA : c.A aP = c.N rG + 2) (h1 : c.N rONE = 1) :
    let G := c.N rG
    let i := c.N rCur
    Eff c (run O ξ c childL)
      (update (update (update (update (update (update c.N rCur (i + 1)) rX (G + (i + 1))) rW 6) rX
        (G + 6)) rPw (c.Nm (G + 6) * c.N rK2)) rPh (c.N rPh - 1))
      (update c.A aP (G + 6)) (update c.L lC (c.Lm (G + (i + 1))))
      c.Lm (update (update c.Nm (G + 1) (i + 1)) (G + 6) (c.Nm (G + 6) * c.N rK2)) := by
  simp [Eff, run, childL, exec, Config.next, Config.charge, hA, h1]

theorem push1_run (c : Config) (lr pr : ℕ) (h0 : c.N rZ = 0) (h1 : c.N rONE = 1) :
    let F := c.N rFn
    Eff c (run O ξ c (push1 lr pr)) (update c.N rW (c.N rA * c.N rK2)) (update c.A aP (F + 6)) c.L
      (update c.Lm F (c.L lr))
      (update (update (update (update c.Nm (F + 2) (c.N pr)) (F + 1) 0) (F + 3) 1) (F + 6)
        (c.N rA * c.N rK2)) := by
  simp [Eff, run, push1, exec, Config.next, Config.charge, h0, h1]

theorem pushZ_run (c : Config) (h0 : c.N rZ = 0) :
    Eff c (run O ξ c pushZ) c.N (update c.A aP (c.N rFn)) c.L c.Lm (update c.Nm (c.N rFn) 0) := by
  simp [Eff, run, pushZ, exec, Config.next, Config.charge, h0]

theorem pushR_run (c : Config) :
    Eff c (run O ξ c pushR) (update c.N (blk bResid 0) (c.N rT)) c.A c.L c.Lm c.Nm := by
  simp [Eff, run, pushR, exec, Config.next, Config.charge]

theorem push2_run (c : Config) (h1 : c.N rONE = 1) :
    Eff c (run O ξ c push2) (update (update c.N rT (c.N rT + 1)) rFn (c.N rFn + c.N rFS))
      c.A c.L c.Lm c.Nm := by
  simp [Eff, run, push2, exec, Config.next, Config.charge, h1]

theorem zero_run (c : Config) (h0 : c.N rZ = 0) :
    Eff c (run O ξ c zeroL) (update c.N rV 0) c.A c.L c.Lm c.Nm := by
  simp [Eff, run, zeroL, exec, Config.next, Config.charge, h0]

theorem popVal_run (c : Config) (hA : c.A aP = c.N rG + 2) :
    let G := c.N rG
    Eff c (run O ξ c popValL)
      (update (update (update (update c.N rAcc (c.Nm (G + 3))) rPw (c.Nm (G + 6))) rX
        (c.N rB * c.Nm (G + 3))) rV (c.Nm (G + 6) / (c.N rB * c.Nm (G + 3))))
      (update c.A aP (G + 6)) c.L c.Lm c.Nm := by
  simp [Eff, run, popValL, exec, Config.next, Config.charge, hA]

theorem pop_run (c : Config) (h1 : c.N rONE = 1) :
    Eff c (run O ξ c popL) (update (update c.N rT (c.N rT - 1)) rFn (c.N rFn - c.N rFS))
      c.A c.L c.Lm c.Nm := by
  simp [Eff, run, popL, exec, Config.next, Config.charge, h1]

theorem parent_run (c : Config) :
    let G := c.N rFn - c.N rFS
    Eff c (run O ξ c parentL)
      (update (update (update (update (update (update c.N rG G) rW 3) rX (G + 3)) rAcc
        (c.Nm (G + 3))) rW (c.N rK2 + c.N rV)) rAcc (c.Nm (G + 3) * (c.N rK2 + c.N rV)))
      (update c.A aP (G + 3)) c.L c.Lm (update c.Nm (G + 3) (c.Nm (G + 3) * (c.N rK2 + c.N rV))) := by
  simp [Eff, run, parentL, exec, Config.next, Config.charge]

theorem out_run (c : Config) :
    Eff c (run O ξ c outL) (update c.N rOut (c.N rV)) c.A c.L c.Lm c.Nm := by
  simp [Eff, run, outL, exec, Config.next, Config.charge]

theorem init_run (c : Config) :
    Eff c (run O ξ c initL) (update (update c.N rT (c.N rJ)) rFn (c.N rFS * c.N rJ))
      c.A c.L c.Lm c.Nm := by
  simp [Eff, run, initL, exec, Config.next, Config.charge]

section Ops
variable (Z : ℕ)

theorem head_ops (c : Config) (h1 : c.N rFn ≤ Z) (h2 : c.N rFS ≤ Z) (h3 : c.N rFn - c.N rFS + 2 ≤ Z)
    (h4 : c.Nm (c.N rFn - c.N rFS) ≤ Z) (h5 : c.Nm (c.N rFn - c.N rFS + 1) ≤ Z)
    (h6 : c.Nm (c.N rFn - c.N rFS + 2) ≤ Z) : OpsAll O ξ Z c headL := by
  simp [OpsAll, OpsLe, headL, exec, Config.next, Config.charge, add_assoc] <;> omega

theorem child_ops (c : Config) (hA : c.A aP = c.N rG + 2) (h1 : c.N rONE = 1)
    (hG : c.N rG + c.N rCur + 8 ≤ Z) (hK : c.N rK2 ≤ Z) (hph : c.N rPh ≤ Z)
    (hpw0 : c.Nm (c.N rG + 6) ≤ Z) (hpw : c.Nm (c.N rG + 6) * c.N rK2 ≤ Z) :
    OpsAll O ξ Z c childL := by
  simp [OpsAll, OpsLe, childL, exec, Config.next, Config.charge, hA, h1, add_assoc] <;> omega

theorem push1_ops (c : Config) (lr pr : ℕ) (h0 : c.N rZ = 0) (h1 : c.N rONE = 1)
    (hF : c.N rFn + 6 ≤ Z) (hpr : c.N pr ≤ Z) (ha : c.N rA ≤ Z) (hK : c.N rK2 ≤ Z)
    (haK : c.N rA * c.N rK2 ≤ Z) : OpsAll O ξ Z c (push1 lr pr) := by
  simp [OpsAll, OpsLe, push1, exec, Config.next, Config.charge, h0, h1, add_assoc] <;> omega

theorem pushZ_ops (c : Config) (h0 : c.N rZ = 0) (hF : c.N rFn ≤ Z) : OpsAll O ξ Z c pushZ := by
  simp [OpsAll, OpsLe, pushZ, exec, Config.next, Config.charge, h0, add_assoc] <;> omega

theorem pushR_ops (c : Config) (hT : c.N rT ≤ Z) : OpsAll O ξ Z c pushR := by
  simp [OpsAll, OpsLe, pushR, exec, Config.next, Config.charge, add_assoc] <;> omega

theorem push2_ops (c : Config) (h1 : c.N rONE = 1) (hT : c.N rT + 1 ≤ Z) (hF : c.N rFn ≤ Z)
    (hFS : c.N rFS ≤ Z) : OpsAll O ξ Z c push2 := by
  simp [OpsAll, OpsLe, push2, exec, Config.next, Config.charge, h1, add_assoc] <;> omega

theorem zero_ops (c : Config) (h0 : c.N rZ = 0) : OpsAll O ξ Z c zeroL := by
  simp [OpsAll, OpsLe, zeroL, exec, Config.next, Config.charge, h0]

theorem popVal_ops (c : Config) (hA : c.A aP = c.N rG + 2) (hG : c.N rG + 6 ≤ Z)
    (hacc : c.Nm (c.N rG + 3) ≤ Z) (hpw : c.Nm (c.N rG + 6) ≤ Z) (hb : c.N rB ≤ Z)
    (hbacc : c.N rB * c.Nm (c.N rG + 3) ≤ Z) : OpsAll O ξ Z c popValL := by
  simp [OpsAll, OpsLe, popValL, exec, Config.next, Config.charge, hA, add_assoc] <;> omega

theorem pop_ops (c : Config) (h1 : c.N rONE = 1) (hZ : 1 ≤ Z) (hT : c.N rT ≤ Z) (hF : c.N rFn ≤ Z)
    (hFS : c.N rFS ≤ Z) : OpsAll O ξ Z c popL := by
  simp [OpsAll, OpsLe, popL, exec, Config.next, Config.charge, h1, add_assoc] <;> omega

theorem parent_ops (c : Config) (hF : c.N rFn ≤ Z) (hFS : c.N rFS ≤ Z)
    (hG : c.N rFn - c.N rFS + 3 ≤ Z) (hacc : c.Nm (c.N rFn - c.N rFS + 3) ≤ Z)
    (hKV : c.N rK2 + c.N rV ≤ Z)
    (hm : c.Nm (c.N rFn - c.N rFS + 3) * (c.N rK2 + c.N rV) ≤ Z) : OpsAll O ξ Z c parentL := by
  simp [OpsAll, OpsLe, parentL, exec, Config.next, Config.charge, add_assoc] <;> omega

theorem out_ops (c : Config) (hV : c.N rV ≤ Z) : OpsAll O ξ Z c outL := by
  simp [OpsAll, OpsLe, outL, exec, Config.next, Config.charge, add_assoc] <;> omega

theorem init_ops (c : Config) (hJ : c.N rJ ≤ Z) (hFS : c.N rFS ≤ Z) : OpsAll O ξ Z c initL := by
  simp [OpsAll, OpsLe, initL, exec, Config.next, Config.charge, add_assoc] <;> omega

end Ops

theorem njlt_cost (Z : ℕ) (x y : ℕ) (c : Config) (hx : c.N x ≤ Z) (hy : c.N y ≤ Z) :
    ((Cond.njlt x y).after c).word ≤ c.word + (Z + 2) ^ 2 ∧
      ((Cond.njlt x y).after c).bit ≤ c.bit + (Z + 2) ^ 2 := by
  have := sz_le_of_le hx; have := sz_le_of_le hy
  have : 4 * Z + 4 ≤ (Z + 2) ^ 2 := by nlinarith
  simp only [Cond.after, Cond.cw, Cond.cb, Config.charge, sz]; constructor <;> omega

theorem njz_cost (Z : ℕ) (x : ℕ) (c : Config) (hx : c.N x ≤ Z) :
    ((Cond.njz x).after c).word ≤ c.word + (Z + 2) ^ 2 ∧
      ((Cond.njz x).after c).bit ≤ c.bit + (Z + 2) ^ 2 := by
  have := sz_le_of_le hx
  have : 4 * Z + 4 ≤ (Z + 2) ^ 2 := by nlinarith
  simp only [Cond.after, Cond.cw, Cond.cb, Config.charge, sz]; constructor <;> omega

theorem prod_ge (k : ℕ) : ∀ rs : List ℕ, (2 ^ k) ^ rs.length ≤ (rs.map (2 ^ k + ·)).prod
  | [] => by simp
  | r :: rs => by
    simp only [List.length_cons, List.map_cons, List.prod_cons, pow_succ]
    have := prod_ge k rs
    rw [mul_comm ((2 ^ k) ^ rs.length)]
    exact Nat.mul_le_mul (by omega) this

theorem roundNode_le' (lam : ℚ) (k : ℕ) (rs : List ℕ) :
    roundNode lam k rs ≤ lam.num.toNat * 2 ^ k := by
  unfold roundNode
  apply Nat.div_le_of_le_mul
  have h1 := prod_ge k rs
  have hb : 1 ≤ lam.den := lam.den_pos
  have e : 2 ^ (k * (rs.length + 1)) = 2 ^ k * (2 ^ k) ^ rs.length := by
    rw [← pow_mul, ← pow_add]; ring_nf
  rw [e]
  calc lam.num.toNat * (2 ^ k * (2 ^ k) ^ rs.length)
      = (2 ^ k) ^ rs.length * (lam.num.toNat * 2 ^ k) := by ring
    _ ≤ (lam.den * (rs.map (2 ^ k + ·)).prod) * (lam.num.toNat * 2 ^ k) := by
      apply Nat.mul_le_mul_right
      calc (2 ^ k) ^ rs.length ≤ (rs.map (2 ^ k + ·)).prod := h1
        _ ≤ _ := Nat.le_mul_of_pos_left _ hb

theorem unfoldO_le' (O : Oracle) (Δ : ℕ) (lam : ℚ) (k : ℕ) :
    ∀ H L x, unfoldO O Δ lam k H L x ≤ lam.num.toNat * 2 ^ k
  | 0, _, _ => by simp [unfoldO]
  | H + 1, L, x => by rw [unfoldO]; exact roundNode_le' _ _ _

section Consts
variable (Δ : ℕ) (lam : ℚ)

def Ka : ℕ := 2 ^ kP Δ lam
def BA : ℕ := (Ka Δ lam + lam.num.toNat * Ka Δ lam) ^ Δ
def BP : ℕ := lam.num.toNat * Ka Δ lam ^ (Δ + 1)
def Zc : ℕ := lam.den * BA Δ lam + BP Δ lam + lam.num.toNat * Ka Δ lam + Ka Δ lam + hP Δ lam + Δ + 10
def Zb (j : ℕ) : ℕ := fb Δ (j + hP Δ lam + 3) + Zc Δ lam

def Qi (Kr j : ℕ) : ℕ := 64 * (Zb Δ lam j + 2) ^ 2 + Kr * (j + hP Δ lam + 2) ^ 2

theorem fb_succ (s : ℕ) : fb Δ (s + 1) = fb Δ s + fsz Δ := by unfold fb; ring

theorem fb_mono {s t : ℕ} (h : s ≤ t) : fb Δ s ≤ fb Δ t := Nat.mul_le_mul_left _ h

theorem fsz_ge : 8 ≤ fsz Δ := by unfold fsz; omega

theorem zc_facts (hs : Standing Δ lam) :
    BA Δ lam ≤ Zc Δ lam ∧ lam.den * BA Δ lam ≤ Zc Δ lam ∧ BP Δ lam ≤ Zc Δ lam ∧
      lam.num.toNat * Ka Δ lam ≤ Zc Δ lam ∧ Ka Δ lam ≤ Zc Δ lam ∧ hP Δ lam ≤ Zc Δ lam ∧
      Δ + 10 ≤ Zc Δ lam ∧ 1 ≤ Ka Δ lam := by
  have hb : 1 ≤ lam.den := lam.den_pos
  have h1 : BA Δ lam ≤ lam.den * BA Δ lam := Nat.le_mul_of_pos_left _ hb
  have h2 : 1 ≤ Ka Δ lam := Nat.one_le_two_pow
  unfold Zc; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, h2⟩

end Consts

def Inv (Δ : ℕ) (lam : ℚ) (lb j : ℕ) (c : Config) : Prop :=
  ParamsOK Δ lam c ∧ LabOK lb c ∧ c.N rJ = j ∧ c.N rFn = fb Δ (c.N rT)

theorem jmpC_data (c : Config) : (jmpC c).N = c.N ∧ (jmpC c).A = c.A ∧ (jmpC c).L = c.L ∧
    (jmpC c).Lm = c.Lm ∧ (jmpC c).Nm = c.Nm ∧ (jmpC c).Am = c.Am ∧ (jmpC c).result = c.result ∧
    (jmpC c).word = c.word + 1 ∧ (jmpC c).bit = c.bit + 1 := by
  simp [jmpC, Config.charge]

theorem after_data (C : Cond) (c : Config) : (C.after c).N = c.N ∧ (C.after c).A = c.A ∧
    (C.after c).L = c.L ∧ (C.after c).Lm = c.Lm ∧ (C.after c).Nm = c.Nm ∧ (C.after c).Am = c.Am ∧
    (C.after c).result = c.result := by
  simp [Cond.after, Config.charge]

theorem labOK_congr {lb : ℕ} {c c' : Config} (h : LabOK lb c) (hL : c'.L = c.L)
    (hLm : c'.Lm = c.Lm) : LabOK lb c' := by
  rw [LabOK, hL, hLm]; exact h

theorem paramsOK_congr {Δ : ℕ} {lam : ℚ} {c c' : Config} (h : ParamsOK Δ lam c)
    (hN : ∀ i, i < 100 → c'.N i = c.N i) : ParamsOK Δ lam c' := by
  unfold ParamsOK at *
  simp only [hN _ (by norm_num : (0:ℕ) < 100), hN _ (by norm_num : (14:ℕ) < 100),
    hN _ (by norm_num : (1:ℕ) < 100), hN _ (by norm_num : (2:ℕ) < 100),
    hN _ (by norm_num : (3:ℕ) < 100), hN _ (by norm_num : (4:ℕ) < 100),
    hN _ (by norm_num : (5:ℕ) < 100), hN _ (by norm_num : (6:ℕ) < 100),
    hN _ (by norm_num : (15:ℕ) < 100), hN _ (by norm_num : (7:ℕ) < 100),
    hN _ (by norm_num : (8:ℕ) < 100), hN _ (by norm_num : (9:ℕ) < 100)]
  exact h

theorem regFrame_trans {bs g : List ℕ} {c₁ c₂ c₃ : Config} (h₁ : RegFrame bs g c₁ c₂)
    (h₂ : RegFrame bs g c₂ c₃) : RegFrame bs g c₁ c₃ :=
  ⟨fun i hi hg => (h₂.1 i hi hg).trans (h₁.1 i hi hg),
    fun i hi => ⟨(h₂.2.1 i hi).1.trans (h₁.2.1 i hi).1, (h₂.2.1 i hi).2.trans (h₁.2.1 i hi).2⟩,
    h₂.2.2.trans h₁.2.2⟩

theorem regFrame_mono {bs bs' g g' : List ℕ} {c c' : Config} (h : RegFrame bs g c c')
    (hb : ∀ b ∈ bs, b ∈ bs') (hg : ∀ i ∈ g, i ∈ g') : RegFrame bs' g' c c' :=
  ⟨fun i hi hgi => h.1 i (fun hm => hi (hb _ hm)) (fun hm => hgi (hg _ hm)),
    fun i hi => h.2.1 i (fun hm => hi (hb _ hm)), h.2.2⟩

theorem regFrame_refl (bs g : List ℕ) (c : Config) : RegFrame bs g c c :=
  ⟨fun _ _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, rfl⟩

@[simp] theorem jmpC_N (c : Config) : (jmpC c).N = c.N := rfl
@[simp] theorem jmpC_A (c : Config) : (jmpC c).A = c.A := rfl
@[simp] theorem jmpC_L (c : Config) : (jmpC c).L = c.L := rfl
@[simp] theorem jmpC_Lm (c : Config) : (jmpC c).Lm = c.Lm := rfl
@[simp] theorem jmpC_Nm (c : Config) : (jmpC c).Nm = c.Nm := rfl
@[simp] theorem jmpC_Am (c : Config) : (jmpC c).Am = c.Am := rfl
@[simp] theorem jmpC_result (c : Config) : (jmpC c).result = c.result := rfl
@[simp] theorem jmpC_word (c : Config) : (jmpC c).word = c.word + 1 := rfl
@[simp] theorem jmpC_bit (c : Config) : (jmpC c).bit = c.bit + 1 := rfl
@[simp] theorem after_N (C : Cond) (c : Config) : (C.after c).N = c.N := rfl
@[simp] theorem after_A (C : Cond) (c : Config) : (C.after c).A = c.A := rfl
@[simp] theorem after_L (C : Cond) (c : Config) : (C.after c).L = c.L := rfl
@[simp] theorem after_Lm (C : Cond) (c : Config) : (C.after c).Lm = c.Lm := rfl
@[simp] theorem after_Nm (C : Cond) (c : Config) : (C.after c).Nm = c.Nm := rfl
@[simp] theorem after_Am (C : Cond) (c : Config) : (C.after c).Am = c.Am := rfl
@[simp] theorem after_result (C : Cond) (c : Config) : (C.after c).result = c.result := rfl

theorem seg {Z lb : ℕ} {l : List Instr} {c : Config} (hops : OpsAll O ξ Z c l) (hL : LabOK lb c) :
    DExec O ξ (straight l) c (run O ξ c l) ∧
      (run O ξ c l).word ≤ c.word + l.length * (Z + 2) ^ 2 ∧
      (run O ξ c l).bit ≤ c.bit + l.length * ((lb + 1) * (Z + 2) ^ 2) ∧ LabOK lb (run O ξ c l) := by
  obtain ⟨h1, h2, h3, h4⟩ := run_cost Z lb l c hL hops
  exact ⟨straight_dexec l h4 c, h1, h2, h3⟩

section Pop
variable {Δ : ℕ} {lam : ℚ} {lb j : ℕ}

theorem zb_facts (hs : Standing Δ lam) {s : ℕ} (hsh : s ≤ j + hP Δ lam) :
    fb Δ s + 2 * fsz Δ + 8 ≤ Zb Δ lam j ∧ s + 3 ≤ Zb Δ lam j ∧ fsz Δ ≤ Zb Δ lam j ∧
      Zc Δ lam ≤ Zb Δ lam j ∧ j ≤ Zb Δ lam j ∧ 8 ≤ fsz Δ := by
  have h8 := fsz_ge Δ
  have e1 : fb Δ (j + hP Δ lam + 3) = fb Δ (j + hP Δ lam) + 3 * fsz Δ := by unfold fb; ring
  have e2 : fb Δ s ≤ fb Δ (j + hP Δ lam) := fb_mono Δ hsh
  have e3 : j + hP Δ lam + 3 ≤ fb Δ (j + hP Δ lam + 3) := Nat.le_mul_of_pos_left _ (by omega)
  unfold Zb; omega

theorem pop_first (hs : Standing Δ lam) (d : Config) (s v : ℕ) (hPo : ParamsOK Δ lam d)
    (hL : LabOK lb d) (hG : d.N rG = fb Δ s) (hA : d.A aP = fb Δ s + 2)
    (hPh : d.N rPh = d.Nm (fb Δ s + 2)) (hsh : s ≤ j + hP Δ lam)
    (hph : d.Nm (fb Δ s + 2) ≤ hP Δ lam)
    (hacc : d.Nm (fb Δ s + 3) ≤ BA Δ lam) (hpw : d.Nm (fb Δ s + 6) ≤ BP Δ lam)
    (hv : v = if d.Nm (fb Δ s + 2) = 0 then 0 else
      d.Nm (fb Δ s + 6) / (lam.den * d.Nm (fb Δ s + 3))) :
    ∃ e, DExec O noExt (.ite (.njz rPh) (straight zeroL) (straight popValL)) d e ∧ e.N rV = v ∧
      (∀ i, i ≠ rAcc → i ≠ rPw → i ≠ rX → i ≠ rV → e.N i = d.N i) ∧
      (∀ i, i ≠ aP → e.A i = d.A i) ∧ e.L = d.L ∧ e.Lm = d.Lm ∧ e.Nm = d.Nm ∧ e.Am = d.Am ∧
      e.result = d.result ∧ LabOK lb e ∧
      e.word ≤ d.word + 10 * (Zb Δ lam j + 2) ^ 2 ∧
      e.bit ≤ d.bit + 10 * ((lb + 1) * (Zb Δ lam j + 2) ^ 2) := by
  obtain ⟨h0, h1, -, -, hB, -, -, -, -, -, -, -⟩ := hPo
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := zb_facts (j := j) hs hsh
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := zc_facts Δ lam hs
  set Z := Zb Δ lam j
  have hU : 1 ≤ (lb + 1) * (Z + 2) ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hU' : (Z + 2) ^ 2 ≤ (lb + 1) * (Z + 2) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
  have hU1 : 1 ≤ (Z + 2) ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hcz := njz_cost Z rPh d (by rw [hPh]; omega)
  by_cases hp0 : d.Nm (fb Δ s + 2) = 0
  · have hh : (Cond.njz rPh).holds d = true := by simp [Cond.holds, hPh, hp0]
    set e0 := (Cond.njz rPh).after d
    have hops : OpsAll O noExt Z e0 zeroL := zero_ops Z e0 (by simp [e0, h0])
    obtain ⟨hd, hw, hb, hl⟩ := seg (lb := lb) hops (labOK_congr hL rfl rfl)
    obtain ⟨eN, eA, eL, eLm, eNm, eAm, er⟩ := zero_run (O := O) (ξ := noExt) e0 (by simp [e0, h0])
    refine ⟨_, DExec.iteT _ _ _ _ _ hh hd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hl, ?_, ?_⟩
    · rw [eN, hv]; simp [hp0]
    · intro i _ _ _ h4; rw [eN]; simp [Function.update_of_ne h4, e0]
    · intro i _; rw [eA]; rfl
    · rw [eL]; rfl
    · rw [eLm]; rfl
    · rw [eNm]; rfl
    · rw [eAm]; rfl
    · rw [er]; rfl
    · have hlen : zeroL.length = 1 := rfl
      rw [hlen] at hw; have := hcz.1; omega
    · have hlen : zeroL.length = 1 := rfl
      rw [hlen] at hb; have := hcz.2; omega
  · have hh : (Cond.njz rPh).holds d = false := by simp [Cond.holds, hPh, hp0]
    set e0 := (Cond.njz rPh).after d
    have hacc' : lam.den * d.Nm (fb Δ s + 3) ≤ lam.den * BA Δ lam := Nat.mul_le_mul_left _ hacc
    have hBA1 : 1 ≤ BA Δ lam := Nat.one_le_iff_ne_zero.mpr (by unfold BA; positivity)
    have hden : lam.den ≤ lam.den * BA Δ lam := Nat.le_mul_of_pos_right _ hBA1
    have hops : OpsAll O noExt Z e0 popValL :=
      popVal_ops Z e0 (by simp [e0, hA, hG]) (by simp [e0, hG]; omega)
        (by simp [e0, hG]; omega) (by simp [e0, hG]; omega) (by simp [e0, hB]; omega)
        (by simp [e0, hB, hG]; omega)
    obtain ⟨hd, hw, hb, hl⟩ := seg (lb := lb) hops (labOK_congr hL rfl rfl)
    obtain ⟨eN, eA, eL, eLm, eNm, eAm, er⟩ :=
      popVal_run (O := O) (ξ := noExt) e0 (by simp [e0, hA, hG])
    refine ⟨_, DExec.iteF _ _ _ _ _ hh hd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      labOK_congr hl rfl rfl, ?_, ?_⟩
    · rw [jmpC_N, eN, hv]; simp [hp0, e0, hG, hB]
    · intro i h1 h2 h3 h4; rw [jmpC_N, eN]
      simp [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3,
        Function.update_of_ne h4, e0]
    · intro i h; rw [jmpC_A, eA]; simp [Function.update_of_ne h, e0]
    · rw [jmpC_L, eL]; rfl
    · rw [jmpC_Lm, eLm]; rfl
    · rw [jmpC_Nm, eNm]; rfl
    · rw [jmpC_Am, eAm]; rfl
    · rw [jmpC_result, er]; rfl
    · have hlen : popValL.length = 8 := rfl
      rw [hlen] at hw; have := hcz.1; simp only [jmpC_word]; omega
    · have hlen : popValL.length = 8 := rfl
      rw [hlen] at hb; have := hcz.2; simp only [jmpC_bit]; omega

theorem nb3 {i : ℕ} (hi : i / 100 ∉ [bUnf]) : i ≠ 300 ∧ i ≠ 301 ∧ i ≠ 302 ∧ i ≠ 303 ∧ i ≠ 304 ∧
    i ≠ 305 ∧ i ≠ 306 ∧ i ≠ 307 ∧ i ≠ 308 ∧ i ≠ 309 ∧ i ≠ 310 ∧ i ≠ 311 ∧ i ≠ 313 ∧ i ≠ 315 := by
  simp only [List.mem_singleton, bUnf] at hi; omega

theorem lt100 {i : ℕ} (hi : i < 100) : i ≠ 300 ∧ i ≠ 301 ∧ i ≠ 302 ∧ i ≠ 303 ∧ i ≠ 304 ∧
    i ≠ 305 ∧ i ≠ 306 ∧ i ≠ 307 ∧ i ≠ 308 ∧ i ≠ 309 ∧ i ≠ 310 ∧ i ≠ 311 ∧ i ≠ 313 ∧ i ≠ 315 := by
  omega

theorem ka_eq : Ka Δ lam = 2 ^ kP Δ lam := rfl

theorem pop_second (hs : Standing Δ lam) (e : Config) (s v : ℕ) (hPo : ParamsOK Δ lam e)
    (hL : LabOK lb e) (hT : e.N rT = s + 1) (hFn : e.N rFn = fb Δ (s + 1)) (hJ : e.N rJ = j)
    (hV : e.N rV = v) (hjs : j ≤ s) (hsh : s ≤ j + hP Δ lam)
    (hv : v ≤ lam.num.toNat * Ka Δ lam)
    (hpar : ∀ p, s = p + 1 → j < s → e.Nm (fb Δ p + 3) * (Ka Δ lam + v) ≤ BA Δ lam) :
    ∃ e', DExec O noExt (.seq (straight popL) (.ite (.njlt rJ rT) (straight parentL)
        (straight outL))) e e' ∧ RegFrame [bUnf] [] e e' ∧ e'.N rT = s ∧ e'.N rFn = fb Δ s ∧
      e'.N rJ = j ∧ e'.Lm = e.Lm ∧ e'.Am = e.Am ∧ LabOK lb e' ∧
      (∀ p, s = p + 1 → j < s →
        e'.Nm = update e.Nm (fb Δ p + 3) (e.Nm (fb Δ p + 3) * (Ka Δ lam + v))) ∧
      (s = j → e'.Nm = e.Nm ∧ e'.N rOut = v) ∧
      e'.word ≤ e.word + 12 * (Zb Δ lam j + 2) ^ 2 ∧
      e'.bit ≤ e.bit + 12 * ((lb + 1) * (Zb Δ lam j + 2) ^ 2) := by
  obtain ⟨h0, h1, -, -, -, -, hK2, -, -, -, -, hFS⟩ := hPo
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := zb_facts (j := j) hs hsh
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := zc_facts Δ lam hs
  set Z := Zb Δ lam j
  have hU' : (Z + 2) ^ 2 ≤ (lb + 1) * (Z + 2) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
  have hU1 : 1 ≤ (Z + 2) ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hfs := fb_succ Δ s
  have hops : OpsAll O noExt Z e popL :=
    pop_ops Z e h1 (by omega) (by omega) (by omega) (by omega)
  obtain ⟨hd1, hw1, hb1, hl1⟩ := seg (lb := lb) hops hL
  obtain ⟨eN, eA, eL, eLm, eNm, eAm, er⟩ := pop_run (O := O) (ξ := noExt) e h1
  set e1 := run O noExt e popL
  have hlen1 : popL.length = 2 := rfl
  rw [hlen1] at hw1 hb1
  have n1T : e1.N rT = s := by rw [eN]; simp [hT]
  have n1F : e1.N rFn = fb Δ s := by rw [eN, Function.update_self, hFn, hFS, hfs]; omega
  have n1 : ∀ i, i ≠ rT → i ≠ rFn → e1.N i = e.N i := by
    intro i a b; rw [eN]; simp [Function.update_of_ne a, Function.update_of_ne b]
  have hcz := njlt_cost Z rJ rT e1 (by rw [n1 _ (by decide) (by decide)]; omega) (by omega)
  by_cases hjs' : j < s
  · obtain ⟨p, rfl⟩ : ∃ p, s = p + 1 := ⟨s - 1, by omega⟩
    have hh : (Cond.njlt rJ rT).holds e1 = true := by
      simp [Cond.holds, n1T, n1 rJ (by decide) (by decide), hJ, hjs']
    set e0 := (Cond.njlt rJ rT).after e1
    have hpp := hpar p rfl hjs'
    have hfp := fb_succ Δ p
    have hG : e0.N rFn - e0.N rFS = fb Δ p := by
      simp [e0, n1F, n1 rFS (by decide) (by decide), hFS]; omega
    have hK2' : e0.N rK2 = Ka Δ lam := by simp [e0, n1 rK2 (by decide) (by decide), hK2, ka_eq]
    have hV' : e0.N rV = v := by simp [e0, n1 rV (by decide) (by decide), hV]
    have hNm0 : e0.Nm = e.Nm := by simp [e0, eNm]
    have hacc : e.Nm (fb Δ p + 3) ≤ e.Nm (fb Δ p + 3) * (Ka Δ lam + v) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have hops2 : OpsAll O noExt Z e0 parentL :=
      parent_ops Z e0 (by simp [e0, n1F]; omega) (by simp [e0, n1 rFS (by decide) (by decide), hFS]; omega)
        (by rw [hG]; omega) (by rw [hG, hNm0]; omega)
        (by rw [hK2', hV']; have : lam.num.toNat * Ka Δ lam + Ka Δ lam ≤ Zc Δ lam := by
              unfold Zc; omega
            omega)
        (by rw [hG, hNm0, hK2', hV']; omega)
    obtain ⟨hd2, hw2, hb2, hl2⟩ := seg (lb := lb) hops2 (labOK_congr hl1 rfl rfl)
    obtain ⟨fN, fA, fL, fLm, fNm, fAm, fr⟩ := parent_run (O := O) (ξ := noExt) e0
    have hlen2 : parentL.length = 8 := rfl
    rw [hlen2] at hw2 hb2
    refine ⟨_, DExec.seq _ _ _ _ _ hd1 (DExec.iteT _ _ _ _ _ hh hd2), ⟨?_, ?_, ?_⟩, ?_, ?_, ?_,
      ?_, ?_, hl2, ?_, ?_, ?_, ?_⟩
    · intro i hi _; obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := nb3 hi
      rw [fN]; simp [Function.update_apply, *, e0]; try (rw [eN]; simp [Function.update_apply, *])
    · intro i hi; obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := nb3 hi
      rw [fL, fA]; simp [Function.update_apply, *, e0]; try (rw [eA, eL]; simp)
    · rw [fr]; simp [e0, er]
    · rw [fN]; simp [e0, n1T]
    · rw [fN]; simp [e0, n1F]
    · rw [fN]; simp [e0, n1 rJ (by decide) (by decide), hJ]
    · rw [fLm]; simp [e0, eLm]
    · rw [fAm]; simp [e0, eAm]
    · intro p' hp' _; obtain rfl : p' = p := by omega
      rw [fNm, hG, hNm0, hK2', hV']
    · intro h; omega
    · have := hcz.1; omega
    · have := hcz.2; omega
  · have hsj : s = j := by omega
    have hh : (Cond.njlt rJ rT).holds e1 = false := by
      simp [Cond.holds, n1T, n1 rJ (by decide) (by decide), hJ]; omega
    set e0 := (Cond.njlt rJ rT).after e1
    have hops2 : OpsAll O noExt Z e0 outL :=
      out_ops Z e0 (by simp [e0, n1 rV (by decide) (by decide), hV]; omega)
    obtain ⟨hd2, hw2, hb2, hl2⟩ := seg (lb := lb) hops2 (labOK_congr hl1 rfl rfl)
    obtain ⟨fN, fA, fL, fLm, fNm, fAm, fr⟩ := out_run (O := O) (ξ := noExt) e0
    have hlen2 : outL.length = 1 := rfl
    rw [hlen2] at hw2 hb2
    refine ⟨_, DExec.seq _ _ _ _ _ hd1 (DExec.iteF _ _ _ _ _ hh hd2), ⟨?_, ?_, ?_⟩, ?_, ?_, ?_,
      ?_, ?_, labOK_congr hl2 rfl rfl, ?_, ?_, ?_, ?_⟩
    · intro i hi _; obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := nb3 hi
      simp only [jmpC_N]; rw [fN]; simp [Function.update_apply, *, e0]
      try (rw [eN]; simp [Function.update_apply, *])
    · intro i hi
      simp only [jmpC_L, jmpC_A]; rw [fL, fA]; simp [e0]; try (rw [eA, eL]; simp)
    · simp only [jmpC_result]; rw [fr]; simp [e0, er]
    · simp only [jmpC_N]; rw [fN]; simp [e0, n1T]
    · simp only [jmpC_N]; rw [fN]; simp [e0, n1F]
    · simp only [jmpC_N]; rw [fN]; simp [e0, n1 rJ (by decide) (by decide), hJ]
    · simp only [jmpC_Lm]; rw [fLm]; simp [e0, eLm]
    · simp only [jmpC_Am]; rw [fAm]; simp [e0, eAm]
    · intro p hp h; omega
    · intro _; refine ⟨?_, ?_⟩
      · simp only [jmpC_Nm]; rw [fNm]; simp [e0, eNm]
      · simp only [jmpC_N]; rw [fN]; simp [e0, n1 rV (by decide) (by decide), hV]
    · simp only [jmpC_word]; have := hcz.1; omega
    · simp only [jmpC_bit]; have := hcz.2; omega

theorem rf_jmpC {bs g : List ℕ} {c c' : Config} (h : RegFrame bs g c c') :
    RegFrame bs g c (jmpC c') := h
theorem rf_after {bs g : List ℕ} (C : Cond) {c c' : Config} (h : RegFrame bs g c c') :
    RegFrame bs g c (C.after c') := h

theorem pop_iter (hs : Standing Δ lam) (resid : Stmt) (c : Config) (s : ℕ)
    (hI : Inv Δ lam lb j c) (hT : c.N rT = s + 1) (hjs : j ≤ s) (hsh : s ≤ j + hP Δ lam)
    (hcd : c.Nm (fb Δ s + 1) = c.Nm (fb Δ s)) (hdD : c.Nm (fb Δ s) ≤ Δ)
    (hph : c.Nm (fb Δ s + 2) ≤ hP Δ lam)
    (hacc : c.Nm (fb Δ s + 3) ≤ BA Δ lam) (hpw : c.Nm (fb Δ s + 6) ≤ BP Δ lam) (v : ℕ)
    (hvd : v = if c.Nm (fb Δ s + 2) = 0 then 0 else
      c.Nm (fb Δ s + 6) / (lam.den * c.Nm (fb Δ s + 3)))
    (hv : v ≤ lam.num.toNat * Ka Δ lam)
    (hpar : ∀ p, s = p + 1 → j < s → c.Nm (fb Δ p + 3) * (Ka Δ lam + v) ≤ BA Δ lam) :
    ∃ c', Steps O noExt Cl (bodyCode resid) c c' ∧ Inv Δ lam lb j c' ∧ c'.N rT = s ∧
      RegFrame [bUnf] [] c c' ∧ c'.Lm = c.Lm ∧ c'.Am = c.Am ∧
      (∀ p, s = p + 1 → j < s →
        c'.Nm = update c.Nm (fb Δ p + 3) (c.Nm (fb Δ p + 3) * (Ka Δ lam + v))) ∧
      (s = j → c'.Nm = c.Nm ∧ c'.N rOut = v) ∧
      c'.word ≤ c.word + 64 * (Zb Δ lam j + 2) ^ 2 ∧
      c'.bit ≤ c.bit + 64 * ((lb + 1) * (Zb Δ lam j + 2) ^ 2) := by
  obtain ⟨hPo, hL, hJ, hFn⟩ := hI
  have hPo' := hPo
  obtain ⟨h0, h1, hDn, -, -, -, hK2, -, -, -, -, hFS⟩ := hPo'
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := zb_facts (j := j) hs hsh
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := zc_facts Δ lam hs
  set Z := Zb Δ lam j with hZ
  have hU' : (Z + 2) ^ 2 ≤ (lb + 1) * (Z + 2) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
  have hU1 : 1 ≤ (Z + 2) ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hfs := fb_succ Δ s
  rw [hT] at hFn
  have hh : Cl.holds c = true := by simp [Cl, Cond.holds, hJ, hT]; omega
  have hcl := njlt_cost Z rJ rT c (by omega) (by omega)
  obtain ⟨c0, hc0⟩ : ∃ x, x = Cl.after c := ⟨_, rfl⟩
  rw [← hc0] at hcl
  have c0N : c0.N = c.N := by rw [hc0]; rfl
  have c0Nm : c0.Nm = c.Nm := by rw [hc0]; rfl
  have hG0 : c0.N rFn - c0.N rFS = fb Δ s := by rw [c0N, hFn, hFS]; omega
  have hops : OpsAll O noExt Z c0 headL :=
    head_ops Z c0 (by rw [c0N]; omega) (by rw [c0N]; omega) (by rw [hG0]; omega)
      (by rw [hG0, c0Nm]; omega) (by rw [hG0, c0Nm]; omega)
      (by rw [hG0, c0Nm]; omega)
  obtain ⟨hd1, hw1, hb1, hl1⟩ := seg (lb := lb) hops (labOK_congr hL (by rw [hc0]; rfl) (by rw [hc0]; rfl))
  obtain ⟨eN, eA, eL, eLm, eNm, eAm, er⟩ := head_run (O := O) (ξ := noExt) c0
  obtain ⟨c1, hc1⟩ : ∃ x, x = run O noExt c0 headL := ⟨_, rfl⟩
  rw [← hc1] at eN eA eL eLm eNm eAm er hw1 hb1 hl1 hd1
  have hlen1 : headL.length = 7 := rfl
  rw [hlen1] at hw1 hb1
  have n1 : ∀ i, i ≠ rG → i ≠ rDd → i ≠ rCur → i ≠ rPh → c1.N i = c.N i := by
    intro i a b d e; rw [eN, ← c0N]
    simp [Function.update_of_ne a, Function.update_of_ne b, Function.update_of_ne d,
      Function.update_of_ne e]
  have n1G : c1.N rG = fb Δ s := by rw [eN]; simp [hG0]
  have n1D : c1.N rDd = c.Nm (fb Δ s) := by rw [eN]; simp [hG0, c0Nm]
  have n1C : c1.N rCur = c.Nm (fb Δ s + 1) := by rw [eN]; simp [hG0, c0Nm]
  have n1P : c1.N rPh = c.Nm (fb Δ s + 2) := by rw [eN]; simp [hG0, c0Nm]
  have a1 : c1.A aP = fb Δ s + 2 := by rw [eA]; simp [hG0]
  have hcj := njlt_cost Z rCur rDd c1 (by rw [n1C]; omega) (by rw [n1D]; omega)
  have hh2 : (Cond.njlt rCur rDd).holds c1 = false := by simp [Cond.holds, n1C, n1D, hcd]
  obtain ⟨c2, hc2⟩ : ∃ x, x = (Cond.njlt rCur rDd).after c1 := ⟨_, rfl⟩
  rw [← hc2] at hcj
  have c2N : c2.N = c1.N := by rw [hc2]; rfl
  have hNm2 : c2.Nm = c.Nm := by rw [hc2, ← c0Nm, ← eNm]; rfl
  have hp2 : ParamsOK Δ lam c2 := paramsOK_congr hPo (fun i hi => by
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := lt100 hi
    rw [c2N]; exact n1 i a12 a5 a6 a7)
  obtain ⟨e, hde, eV, eNo, eAo, eLe, eLme, eNme, eAme, ere, hLe, hwe, hbe⟩ :=
    pop_first (O := O) (lb := lb) (j := j) hs c2 s v hp2
      (labOK_congr hl1 (by rw [hc2]; rfl) (by rw [hc2]; rfl))
      (by rw [c2N, n1G]) (by rw [hc2]; exact a1) (by rw [c2N, n1P, hNm2]) hsh
      (by rw [hNm2]; exact hph) (by rw [hNm2]; exact hacc) (by rw [hNm2]; exact hpw)
      (by rw [hNm2]; exact hvd)
  have nE' : ∀ i, i ≠ rAcc → i ≠ rPw → i ≠ rX → i ≠ rV → i ≠ rG → i ≠ rDd → i ≠ rCur →
      i ≠ rPh → e.N i = c.N i := by
    intro i a b d f g k l m; rw [eNo i a b d f, c2N]; exact n1 i g k l m
  have nE : ∀ i, i < 100 → e.N i = c.N i := by
    intro i hi
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := lt100 hi
    exact nE' i a8 a9 a10 a13 a12 a5 a6 a7
  obtain ⟨e', hde', rf', eT', eF', eJ', eLm', eAm', hLe', eNmP, eNmJ, hwe', hbe'⟩ :=
    pop_second (O := O) (lb := lb) hs e s v (paramsOK_congr hPo nE) hLe
      (by rw [nE' rT (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), hT])
      (by rw [nE' rFn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), hFn])
      (by rw [nE' rJ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), hJ]) eV hjs hsh hv
      (by intro p hp hj; rw [eNme, hNm2]; exact hpar p hp hj)
  have hbody : DExec O noExt (bodyCode resid) c0 (jmpC e') := by
    rw [hc2] at hde
    exact DExec.seq _ _ _ _ _ hd1 (DExec.iteF _ _ _ _ _ hh2 (DExec.seq _ _ _ _ _ hde hde'))
  have rfA : RegFrame [bUnf] [] c (jmpC (jmpC e')) := by
    refine regFrame_trans ?_ (rf_jmpC (rf_jmpC rf'))
    refine ⟨?_, ?_, ?_⟩
    · intro i hi _
      obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := nb3 hi
      exact nE' i a8 a9 a10 a13 a12 a5 a6 a7
    · intro i hi
      obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := nb3 hi
      refine ⟨by rw [eLe, hc2, after_L, eL, hc0]; rfl, ?_⟩
      rw [eAo i a0, hc2, after_A, eA, Function.update_of_ne a0, hc0]; rfl
    · rw [ere, hc2, after_result, er, hc0]; rfl
  rw [hc0] at hbody
  refine ⟨jmpC (jmpC e'), Steps.one hh hbody, ⟨paramsOK_congr hPo ?_, labOK_congr hLe' rfl rfl,
    by simp [eJ'], by simp [eF', eT']⟩, by simp [eT'], rfA, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; exact rfA.1 i (by simp only [List.mem_singleton, bUnf]; omega) (by simp)
  · simp only [jmpC_Lm]; rw [eLm', eLme, hc2, after_Lm, eLm, hc0]; rfl
  · simp only [jmpC_Am]; rw [eAm', eAme, hc2, after_Am, eAm, hc0]; rfl
  · intro p hp hj; simp only [jmpC_Nm]; rw [eNmP p hp hj, eNme, hNm2]
  · intro hsj; obtain ⟨a, b⟩ := eNmJ hsj; exact ⟨by simp [a, eNme, hNm2], by simp [b]⟩
  · simp only [jmpC_word]; rw [← hZ] at hwe hwe'
    have := hcl.1; have := hcj.1; omega
  · simp only [jmpC_bit]; rw [← hZ] at hbe hbe'
    have := hcl.2; have := hcj.2; omega

end Pop

section Ctx
variable {Δ : ℕ}

theorem ctxOf_succ (c : Config) (t : ℕ) : ctxOf Δ c (t + 1) = ctxOf Δ c t ++ frCtx Δ c t := by
  simp [ctxOf, List.range_succ, List.flatMap_append]

theorem frCtx_congr {c c' : Config} {t : ℕ} (hcur : frCur Δ c t ≤ Δ + 1)
    (hLm : ∀ a, a < fb Δ (t + 1) → c'.Lm a = c.Lm a)
    (hNm : c'.Nm (fb Δ t + 1) = c.Nm (fb Δ t + 1)) : frCtx Δ c' t = frCtx Δ c t := by
  have h8 := fsz_ge Δ
  have hfs := fb_succ Δ t
  have hf : fsz Δ = 4 * Δ + 8 := rfl
  unfold frCtx frV
  have hc : frCur Δ c' t = frCur Δ c t := by unfold frCur; simpa using hNm
  rw [hc]
  split_ifs with h0
  · rfl
  · rw [hLm _ (by omega)]
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    simp only [frCur, oCur] at hcur hi
    exact hLm _ (by omega)

theorem ctxOf_congr {c c' : Config} (t : ℕ) (hcur : ∀ j' < t, frCur Δ c j' ≤ Δ + 1)
    (hLm : ∀ a, a < fb Δ t → c'.Lm a = c.Lm a) (hNm : ∀ a, a < fb Δ t → c'.Nm a = c.Nm a) :
    ctxOf Δ c' t = ctxOf Δ c t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h8 := fsz_ge Δ
    have hfs := fb_succ Δ t
    rw [ctxOf_succ, ctxOf_succ,
      ih (fun j' hj' => hcur j' (by omega)) (fun a ha => hLm a (by omega))
        (fun a ha => hNm a (by omega)),
      frCtx_congr (hcur t (by omega)) hLm (hNm _ (by omega))]

theorem frCtx_stage {c : Config} {t x i : ℕ} {us : List ℕ} (hx : c.Lm (fb Δ t) = x)
    (hcur : c.Nm (fb Δ t + 1) = i + 1) (hi : i < us.length)
    (hus : ∀ l, l < us.length → c.Lm (fb Δ t + 1 + l) = us.getD l 0) :
    frCtx Δ c t = x :: us.take i := by
  unfold frCtx frCur frV
  simp only [oCur, hcur, Nat.add_one_ne_zero, if_false, hx, Nat.add_sub_cancel]
  congr 1
  apply List.ext_getElem
  · simp; omega
  · intro n h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_take]
    simp only [List.length_map, List.length_range] at h1
    rw [hus n (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : n < us.length)]

theorem adjO_length_le {O : Oracle} {lb : ℕ} (hO : OracleOK O Δ lb) (x : ℕ) :
    (adjO O (Δ + 1) x).length ≤ Δ := by
  unfold adjO
  refine (List.length_filterMap_le _ _).trans ?_
  by_contra hc
  push Not at hc
  set l := (List.range (Δ + 1)).map (O.neighbor x)
  have hle : (l.takeWhile Option.isSome).length ≤ l.length := (List.takeWhile_prefix _).length_le
  have hl : l.length = Δ + 1 := by simp [l]
  have heq : l.takeWhile Option.isSome = l :=
    (List.takeWhile_prefix _).eq_of_length (by omega)
  have hmem : O.neighbor x Δ ∈ l.takeWhile Option.isSome := by
    rw [heq]; simp only [l, List.mem_map, List.mem_range]; exact ⟨Δ, by omega, rfl⟩
  have := List.mem_takeWhile_imp hmem
  rw [hO.2.1 x] at this
  simp at this

theorem residO_length_le {O : Oracle} {lb : ℕ} (hO : OracleOK O Δ lb) (labs : List ℕ) (x : ℕ) :
    (residO O Δ labs x).length ≤ Δ := by
  unfold residO
  rw [List.length_mergeSort]
  exact (List.length_filter_le _ _).trans (adjO_length_le hO x)

end Ctx

def RS (O : Oracle) (Δ : ℕ) (lam : ℚ) (lb Kr : ℕ) (resid : Stmt) : Prop :=
  ∀ c : Config, LabOK lb c → ParamsOK Δ lam c →
    (∀ j' < c.N (blk bResid 0), frCur Δ c j' ≤ Δ + 1) →
    ∃ c', DExec O noExt resid c c' ∧ RegFrame [bResid, bMemb] [] c c' ∧
      c'.Nm = Function.update c.Nm (fb Δ (c.N (blk bResid 0)))
        (residO O Δ (ctxOf Δ c (c.N (blk bResid 0))) (frV Δ c (c.N (blk bResid 0)))).length ∧
      c'.Am = c.Am ∧
      (∀ a, (a ≤ fb Δ (c.N (blk bResid 0)) ∨ fb Δ (c.N (blk bResid 0)) + 1 + Δ ≤ a) →
        c'.Lm a = c.Lm a) ∧
      frUs Δ c' (c.N (blk bResid 0)) =
        residO O Δ (ctxOf Δ c (c.N (blk bResid 0))) (frV Δ c (c.N (blk bResid 0))) ∧
      DCost c c' (Kr * (c.N (blk bResid 0) + 1) ^ 2) (Kr * (lb + 1) * (c.N (blk bResid 0) + 1) ^ 2)

theorem rs_of {resid : Stmt} (hr : ResidSpec resid) {Δ : ℕ} {lam : ℚ} (hs : Standing Δ lam) :
    ∃ Kr, ∀ O lb, OracleOK O Δ lb → RS O Δ lam lb Kr resid := by
  obtain ⟨Kr, hK⟩ := hr.2 Δ lam hs
  exact ⟨Kr, fun O lb hO c hL hP hc => hK O lb c hO hL hP hc⟩

theorem nbU {i : ℕ} (hi : i / 100 ∉ [bUnf, bResid, bMemb]) : i ≠ 300 ∧ i ≠ 301 ∧ i ≠ 302 ∧
    i ≠ 303 ∧ i ≠ 304 ∧ i ≠ 305 ∧ i ≠ 306 ∧ i ≠ 307 ∧ i ≠ 308 ∧ i ≠ 309 ∧ i ≠ 310 ∧ i ≠ 311 ∧
    i ≠ 313 ∧ i ≠ 315 ∧ i ≠ 200 := by
  simp only [List.mem_cons, List.not_mem_nil, bUnf, bResid, bMemb] at hi; omega

theorem frUs_getD {Δ : ℕ} (c : Config) (t l : ℕ) (hl : l < c.Nm (fb Δ t)) :
    (frUs Δ c t).getD l 0 = c.Lm (fb Δ t + 1 + l) := by
  simp [frUs, frD, List.getD_eq_getElem?_getD, List.getElem?_map, hl]

section Push
variable {Δ : ℕ} {lam : ℚ} {lb j Kr : ℕ}

theorem push_mid (hs : Standing Δ lam) (hO : OracleOK O Δ lb) (resid : Stmt) (hR : RS O Δ lam lb Kr resid)
    (c1 : Config) (pr t H : ℕ) (hPo : ParamsOK Δ lam c1) (hL : LabOK lb c1)
    (hT : c1.N rT = t) (hFn : c1.N rFn = fb Δ t) (hH : c1.N pr = H)
    (htj : t ≤ j + hP Δ lam) (hHh : H ≤ hP Δ lam)
    (hcur : ∀ j' < t, frCur Δ c1 j' ≤ Δ + 1) :
    ∃ c3, DExec O noExt (.ite (.njz pr) (straight pushZ) (.seq (straight pushR) resid)) c1 c3 ∧
      (∀ i, i / 100 ∉ [bResid, bMemb] → c3.N i = c1.N i) ∧
      (∀ i, i / 100 ∉ [bUnf, bResid, bMemb] → c3.L i = c1.L i ∧ c3.A i = c1.A i) ∧
      c3.result = c1.result ∧ LabOK lb c3 ∧ c3.Am = c1.Am ∧
      c3.Nm = update c1.Nm (fb Δ t)
        (if H = 0 then 0 else (residO O Δ (ctxOf Δ c1 t) (c1.Lm (fb Δ t))).length) ∧
      (∀ a, (a ≤ fb Δ t ∨ fb Δ t + 1 + Δ ≤ a) → c3.Lm a = c1.Lm a) ∧
      (H ≠ 0 → frUs Δ c3 t = residO O Δ (ctxOf Δ c1 t) (c1.Lm (fb Δ t))) ∧
      c3.word ≤ c1.word + 3 * (Zb Δ lam j + 2) ^ 2 + Kr * (t + 1) ^ 2 ∧
      c3.bit ≤ c1.bit + 3 * ((lb + 1) * (Zb Δ lam j + 2) ^ 2) + Kr * (lb + 1) * (t + 1) ^ 2 := by
  have hPo' := hPo
  obtain ⟨h0, h1, -, -, -, -, -, -, -, -, -, hFS⟩ := hPo'
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := zb_facts (j := j) hs htj
  obtain ⟨c1', c2', c3', c4', c5', c6', c7', c8'⟩ := zc_facts Δ lam hs
  set Z := Zb Δ lam j with hZ
  have hU' : (Z + 2) ^ 2 ≤ (lb + 1) * (Z + 2) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
  have hU1 : 1 ≤ (Z + 2) ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hcz := njz_cost Z pr c1 (by rw [hH]; omega)
  obtain ⟨c2, hc2⟩ : ∃ x, x = (Cond.njz pr).after c1 := ⟨_, rfl⟩
  rw [← hc2] at hcz
  have c2N : c2.N = c1.N := by rw [hc2]; rfl
  have c2A : c2.A = c1.A := by rw [hc2]; rfl
  have c2L : c2.L = c1.L := by rw [hc2]; rfl
  have c2Lm : c2.Lm = c1.Lm := by rw [hc2]; rfl
  have c2Nm : c2.Nm = c1.Nm := by rw [hc2]; rfl
  have c2Am : c2.Am = c1.Am := by rw [hc2]; rfl
  have c2r : c2.result = c1.result := by rw [hc2]; rfl
  have hL2 : LabOK lb c2 := labOK_congr hL c2L c2Lm
  by_cases hH0 : H = 0
  · have hh : (Cond.njz pr).holds c1 = true := by simp [Cond.holds, hH, hH0]
    have hops : OpsAll O noExt Z c2 pushZ := pushZ_ops Z c2 (by rw [c2N, h0]) (by rw [c2N, hFn]; omega)
    obtain ⟨hd, hw, hb, hl⟩ := seg (lb := lb) hops hL2
    obtain ⟨eN, eA, eL, eLm, eNm, eAm, er⟩ := pushZ_run (O := O) (ξ := noExt) c2 (by rw [c2N, h0])
    have hlen : pushZ.length = 2 := rfl
    rw [hlen] at hw hb
    have hd' : DExec O noExt (straight pushZ) ((Cond.njz pr).after c1) (run O noExt c2 pushZ) := by
      rw [← hc2]; exact hd
    refine ⟨_, DExec.iteT _ _ _ _ _ hh hd', ?_, ?_, ?_, hl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i _; rw [eN, hc2]; rfl
    · intro i hi
      have := nbU hi
      refine ⟨by rw [eL, hc2]; rfl, ?_⟩
      rw [eA, Function.update_of_ne this.1, hc2]; rfl
    · rw [er, hc2]; rfl
    · rw [eAm, hc2]; rfl
    · rw [eNm, if_pos hH0, c2Nm, c2N, hFn]
    · intro a _; rw [eLm, hc2]; rfl
    · intro h; exact absurd hH0 h
    · have := hcz.1; omega
    · have := hcz.2; omega
  · have hh : (Cond.njz pr).holds c1 = false := by simp [Cond.holds, hH, hH0]
    have hops : OpsAll O noExt Z c2 pushR := pushR_ops Z c2 (by rw [c2N, hT]; omega)
    obtain ⟨hd, hw, hb, hl⟩ := seg (lb := lb) hops hL2
    obtain ⟨eN, eA, eL, eLm, eNm, eAm, er⟩ := pushR_run (O := O) (ξ := noExt) c2
    obtain ⟨c2', hc2'⟩ : ∃ x, x = run O noExt c2 pushR := ⟨_, rfl⟩
    rw [← hc2'] at eN eA eL eLm eNm eAm er hd hw hb hl
    have hlen : pushR.length = 1 := rfl
    rw [hlen] at hw hb
    have n200 : c2'.N (blk bResid 0) = t := by rw [eN, Function.update_self, c2N, hT]
    have nlt : ∀ i, i < 100 → c2'.N i = c1.N i := by
      intro i hi; rw [eN, Function.update_of_ne (by simp only [blk, bResid]; omega), c2N]
    have hfr : ∀ j' < c2'.N (blk bResid 0), frCur Δ c2' j' ≤ Δ + 1 := by
      intro j' hj'; rw [n200] at hj'
      have := hcur j' hj'
      simp only [frCur] at this ⊢; rw [eNm, c2Nm]; exact this
    obtain ⟨c4, hd4, rf4, eNm4, eAm4, eLm4, hus4, hw4, hb4⟩ :=
      hR c2' hl (paramsOK_congr hPo nlt) hfr
    rw [n200] at eNm4 eLm4 hus4 hw4 hb4
    have hctx : ctxOf Δ c2' t = ctxOf Δ c1 t :=
      ctxOf_congr t hcur (fun a _ => by rw [eLm, c2Lm]) (fun a _ => by rw [eNm, c2Nm])
    have hfv : frV Δ c2' t = c1.Lm (fb Δ t) := by simp only [frV]; rw [eLm, c2Lm]
    rw [hctx, hfv] at eNm4 hus4
    rw [hc2] at hd
    refine ⟨_, DExec.iteF _ _ _ _ _ hh (DExec.seq _ _ _ _ _ hd hd4), ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      simp only [jmpC_N]
      rw [rf4.1 i hi (by simp)]
      have : i ≠ blk bResid 0 := by
        intro h; subst h; simp at hi
      rw [eN, Function.update_of_ne this, c2N]
    · intro i hi
      have hi' : i / 100 ∉ [bResid, bMemb] := by
        intro hm; apply hi; simp only [List.mem_cons] at hm ⊢; tauto
      have := nbU hi
      simp only [jmpC_L, jmpC_A]
      rw [(rf4.2.1 i hi').1, (rf4.2.1 i hi').2, eL, eA, c2L, c2A]; exact ⟨rfl, rfl⟩
    · simp only [jmpC_result]; rw [rf4.2.2, er, c2r]
    · have := LabOK_DExec hO hd4 hl; exact this
    · simp only [jmpC_Am]; rw [eAm4, eAm, c2Am]
    · simp only [jmpC_Nm]; rw [eNm4, if_neg hH0, eNm, c2Nm]
    · intro a ha; simp only [jmpC_Lm]; rw [eLm4 a ha, eLm, c2Lm]
    · intro _; exact hus4
    · simp only [jmpC_word]; have := hcz.1; have := hw4; omega
    · simp only [jmpC_bit]; have := hcz.2; have := hb4; omega

theorem push_code (hs : Standing Δ lam) (hO : OracleOK O Δ lb) (resid : Stmt)
    (hR : RS O Δ lam lb Kr resid) (c : Config) (lr pr t H : ℕ)
    (hpr : pr = rHt ∨ pr = rPh)
    (hPo : ParamsOK Δ lam c) (hL : LabOK lb c) (hT : c.N rT = t) (hFn : c.N rFn = fb Δ t)
    (hH : c.N pr = H) (htj : t ≤ j + hP Δ lam) (hHh : H ≤ hP Δ lam)
    (hcur : ∀ j' < t, frCur Δ c j' ≤ Δ + 1) :
    ∃ c', DExec O noExt (pushCode resid lr pr) c c' ∧ RegFrame [bUnf, bResid, bMemb] [] c c' ∧
      ParamsOK Δ lam c' ∧ LabOK lb c' ∧ c'.N rT = t + 1 ∧ c'.N rFn = fb Δ (t + 1) ∧
      c'.N rJ = c.N rJ ∧ c'.Am = c.Am ∧
      (∀ a, a < fb Δ t → c'.Lm a = c.Lm a ∧ c'.Nm a = c.Nm a) ∧
      c'.Lm (fb Δ t) = c.L lr ∧
      c'.Nm (fb Δ t) = (if H = 0 then 0 else (residO O Δ (ctxOf Δ c t) (c.L lr)).length) ∧
      (∀ l, l < c'.Nm (fb Δ t) →
        c'.Lm (fb Δ t + 1 + l) = (residO O Δ (ctxOf Δ c t) (c.L lr)).getD l 0) ∧
      c'.Nm (fb Δ t + 1) = 0 ∧ c'.Nm (fb Δ t + 2) = H ∧ c'.Nm (fb Δ t + 3) = 1 ∧
      c'.Nm (fb Δ t + 6) = lam.num.toNat * Ka Δ lam ∧
      c'.word ≤ c.word + 21 * (Zb Δ lam j + 2) ^ 2 + Kr * (t + 1) ^ 2 ∧
      c'.bit ≤ c.bit + 21 * ((lb + 1) * (Zb Δ lam j + 2) ^ 2) + Kr * (lb + 1) * (t + 1) ^ 2 := by
  have hPo' := hPo
  obtain ⟨h0, h1, -, hA, -, -, hK2, -, -, -, -, hFS⟩ := hPo'
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := zb_facts (j := j) hs htj
  obtain ⟨c1', c2', c3', c4', c5', c6', c7', c8'⟩ := zc_facts Δ lam hs
  set Z := Zb Δ lam j with hZ
  have hU' : (Z + 2) ^ 2 ≤ (lb + 1) * (Z + 2) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
  have hU1 : 1 ≤ (Z + 2) ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hfs := fb_succ Δ t
  have hprW : pr ≠ rW := by rcases hpr with rfl | rfl <;> decide
  have haK : lam.num.toNat ≤ lam.num.toNat * Ka Δ lam := Nat.le_mul_of_pos_right _ (by omega)
  have hops1 : OpsAll O noExt Z c (push1 lr pr) :=
    push1_ops Z c lr pr h0 h1 (by omega) (by omega) (by rw [hA]; omega)
      (by rw [hK2, ← ka_eq]; omega) (by rw [hA, hK2, ← ka_eq]; omega)
  obtain ⟨hd1, hw1, hb1, hl1⟩ := seg (lb := lb) hops1 hL
  obtain ⟨eN, eA, eL, eLm, eNm, eAm, er⟩ := push1_run (O := O) (ξ := noExt) c lr pr h0 h1
  obtain ⟨c1, hc1⟩ : ∃ x, x = run O noExt c (push1 lr pr) := ⟨_, rfl⟩
  rw [← hc1] at eN eA eL eLm eNm eAm er hd1 hw1 hb1 hl1
  have hlen1 : (push1 lr pr).length = 15 := rfl
  rw [hlen1] at hw1 hb1
  rw [hFn] at eA eLm eNm
  rw [hH, hA, hK2, ← ka_eq] at eNm
  have n1 : ∀ i, i ≠ rW → c1.N i = c.N i := fun i h => by rw [eN, Function.update_of_ne h]
  have m1 : ∀ a, a < fb Δ t → c1.Nm a = c.Nm a := by
    intro a ha; rw [eNm]
    simp [Function.update_of_ne (show a ≠ fb Δ t + 6 by omega),
      Function.update_of_ne (show a ≠ fb Δ t + 3 by omega),
      Function.update_of_ne (show a ≠ fb Δ t + 1 by omega),
      Function.update_of_ne (show a ≠ fb Δ t + 2 by omega)]
  have l1 : ∀ a, a ≠ fb Δ t → c1.Lm a = c.Lm a := fun a h => by
    rw [eLm, Function.update_of_ne h]
  have hcur1 : ∀ j' < t, frCur Δ c1 j' ≤ Δ + 1 := by
    intro j' hj'
    have hm := fb_mono Δ (show j' + 1 ≤ t by omega)
    have := fb_succ Δ j'
    have := hcur j' hj'
    simp only [frCur] at this ⊢; rw [m1 _ (by simp only [oCur]; omega)]; exact this
  have hctx : ctxOf Δ c1 t = ctxOf Δ c t :=
    ctxOf_congr t hcur (fun a ha => l1 a (by omega)) m1
  have hx1 : c1.Lm (fb Δ t) = c.L lr := by rw [eLm, Function.update_self]
  obtain ⟨c3, hd3, n3, la3, r3, hL3, am3, nm3, lm3, us3, hw3, hb3⟩ :=
    push_mid (O := O) (j := j) hs hO resid hR c1 pr t H
      (paramsOK_congr hPo (fun i hi => n1 i (by simp only [rW]; omega))) hl1
      (by rw [n1 _ (by decide), hT]) (by rw [n1 _ (by decide), hFn])
      (by rw [n1 _ hprW, hH]) htj hHh hcur1
  rw [hctx, hx1] at nm3 us3
  have n3' : ∀ i, i / 100 ∉ [bResid, bMemb] → i ≠ rW → c3.N i = c.N i := by
    intro i hi hw
    rw [n3 i hi]
    exact n1 i hw
  have hops2 : OpsAll O noExt Z c3 push2 :=
    push2_ops Z c3 (by rw [n3' _ (by decide) (by decide)]; exact h1) (by rw [n3' _ (by decide) (by decide), hT]; omega)
      (by rw [n3' _ (by decide) (by decide), hFn]; omega) (by rw [n3' _ (by decide) (by decide), hFS]; omega)
  obtain ⟨hd2, hw2, hb2, hl2⟩ := seg (lb := lb) hops2 hL3
  obtain ⟨fN, fA, fL, fLm, fNm, fAm, fr⟩ :=
    push2_run (O := O) (ξ := noExt) c3 (by rw [n3' _ (by decide) (by decide)]; exact h1)
  have hlen2 : push2.length = 2 := rfl
  rw [hlen2] at hw2 hb2
  have hrf : RegFrame [bUnf, bResid, bMemb] [] c (run O noExt c3 push2) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i hi _
      have := nbU hi
      rw [fN, Function.update_of_ne this.2.2.2.2.1, Function.update_of_ne this.2.2.2.1]
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hW, -⟩ := this
      exact n3' i (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, bUnf, bResid, bMemb] at hi ⊢; omega) hW
    · intro i hi
      have := nbU hi
      refine ⟨?_, ?_⟩
      · rw [fL, (la3 i hi).1, eL]
      · rw [fA, (la3 i hi).2, eA, Function.update_of_ne this.1]
    · rw [fr, r3, er]
  have hpf : ParamsOK Δ lam (run O noExt c3 push2) := by
    refine paramsOK_congr hPo (fun i hi => hrf.1 i ?_ (by simp))
    simp only [List.mem_cons, List.not_mem_nil, or_false, bUnf, bResid, bMemb]; omega
  have hd1' : DExec O noExt (straight (push1 lr pr)) c c1 := by rw [hc1] at hd1 ⊢; exact hd1
  refine ⟨_, DExec.seq _ _ _ _ _ hd1' (DExec.seq _ _ _ _ _ hd3 hd2), hrf, hpf, hl2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [fN]; simp [n3' rT (by decide) (by decide), hT]
  · rw [fN]; simp [n3' rFn (by decide) (by decide), n3' rFS (by decide) (by decide), hFn, hFS, hfs]
  · rw [fN]; simp [n3' rJ (by decide) (by decide)]
  · rw [fAm, am3, eAm]
  · intro a ha
    refine ⟨by rw [fLm, lm3 a (by omega), l1 a (by omega)], ?_⟩
    rw [fNm, nm3, Function.update_of_ne (by omega), m1 a ha]
  · rw [fLm, lm3 _ (by omega), hx1]
  · rw [fNm, nm3, Function.update_self]
  · intro l hl
    rw [fNm, nm3, Function.update_self] at hl
    split_ifs at hl with hH0
    · omega
    · have hl' : l < c3.Nm (fb Δ t) := by rw [nm3, Function.update_self, if_neg hH0]; exact hl
      rw [fLm, ← frUs_getD c3 t l hl', us3 hH0]
  · rw [fNm, nm3, Function.update_of_ne (by omega), eNm]; simp
  · rw [fNm, nm3, Function.update_of_ne (by omega), eNm]; simp
  · rw [fNm, nm3, Function.update_of_ne (by omega), eNm]; simp
  · rw [fNm, nm3, Function.update_of_ne (by omega), eNm]; simp
  · rw [← hZ] at hw3; omega
  · rw [← hZ] at hb3; omega

def Fresh (O : Oracle) (Δ : ℕ) (lam : ℚ) (c : Config) (t : ℕ) (labs : List ℕ) (y H : ℕ) : Prop :=
  c.Lm (fb Δ t) = y ∧ c.Nm (fb Δ t) = (if H = 0 then 0 else (residO O Δ labs y).length) ∧
  (∀ l, l < c.Nm (fb Δ t) → c.Lm (fb Δ t + 1 + l) = (residO O Δ labs y).getD l 0) ∧
  c.Nm (fb Δ t + 1) = 0 ∧ c.Nm (fb Δ t + 2) = H ∧ c.Nm (fb Δ t + 3) = 1 ∧
  c.Nm (fb Δ t + 6) = lam.num.toNat * Ka Δ lam

theorem child_iter (hs : Standing Δ lam) (hO : OracleOK O Δ lb) (resid : Stmt)
    (hR : RS O Δ lam lb Kr resid) (c : Config) (s i H' : ℕ) (us : List ℕ)
    (hI : Inv Δ lam lb j c) (hT : c.N rT = s + 1) (hjs : j ≤ s)
    (hsh : s + H' + 1 ≤ j + hP Δ lam)
    (hd : c.Nm (fb Δ s) = us.length)
    (hus : ∀ l, l < us.length → c.Lm (fb Δ s + 1 + l) = us.getD l 0)
    (hi : c.Nm (fb Δ s + 1) = i) (hilt : i < us.length) (hdD : us.length ≤ Δ)
    (hph : c.Nm (fb Δ s + 2) = H' + 1)
    (hpw : c.Nm (fb Δ s + 6) ≤ BP Δ lam) (hpwK : c.Nm (fb Δ s + 6) * Ka Δ lam ≤ BP Δ lam)
    (hcur : ∀ j' < s, frCur Δ c j' ≤ Δ + 1) :
    ∃ c', Steps O noExt Cl (bodyCode resid) c c' ∧ Inv Δ lam lb j c' ∧ c'.N rT = s + 2 ∧
      RegFrame [bUnf, bResid, bMemb] [] c c' ∧ c'.Am = c.Am ∧
      (∀ a, a < fb Δ (s + 1) → c'.Lm a = c.Lm a) ∧
      (∀ a, a < fb Δ (s + 1) → a ≠ fb Δ s + 1 → a ≠ fb Δ s + 6 → c'.Nm a = c.Nm a) ∧
      c'.Nm (fb Δ s + 1) = i + 1 ∧ c'.Nm (fb Δ s + 6) = c.Nm (fb Δ s + 6) * Ka Δ lam ∧
      ctxOf Δ c' (s + 1) = ctxOf Δ c s ++ c.Lm (fb Δ s) :: us.take i ∧
      (∀ j' < s + 1, frCur Δ c' j' ≤ Δ + 1) ∧
      Fresh O Δ lam c' (s + 1) (ctxOf Δ c s ++ c.Lm (fb Δ s) :: us.take i) (us.getD i 0) H' ∧
      c'.word ≤ c.word + 64 * (Zb Δ lam j + 2) ^ 2 + Kr * (s + 2) ^ 2 ∧
      c'.bit ≤ c.bit + 64 * ((lb + 1) * (Zb Δ lam j + 2) ^ 2) + Kr * (lb + 1) * (s + 2) ^ 2 := by
  obtain ⟨hPo, hL, hJ, hFn⟩ := hI
  have hPo' := hPo
  obtain ⟨h0, h1, hDn, -, -, -, hK2, -, -, -, -, hFS⟩ := hPo'
  have hsh0 : s ≤ j + hP Δ lam := by omega
  have hHh : H' + 1 ≤ hP Δ lam := by omega
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := zb_facts (j := j) hs hsh0
  obtain ⟨c1', c2', c3', c4', c5', c6', c7', c8'⟩ := zc_facts Δ lam hs
  set Z := Zb Δ lam j with hZ
  have hU' : (Z + 2) ^ 2 ≤ (lb + 1) * (Z + 2) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
  have hU1 : 1 ≤ (Z + 2) ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hfs := fb_succ Δ s
  have hf : fsz Δ = 4 * Δ + 8 := rfl
  rw [hT] at hFn
  have hh : Cl.holds c = true := by simp [Cl, Cond.holds, hJ, hT]; omega
  have hcl := njlt_cost Z rJ rT c (by omega) (by omega)
  obtain ⟨c0, hc0⟩ : ∃ x, x = Cl.after c := ⟨_, rfl⟩
  rw [← hc0] at hcl
  have c0N : c0.N = c.N := by rw [hc0]; rfl
  have c0Nm : c0.Nm = c.Nm := by rw [hc0]; rfl
  have hG0 : c0.N rFn - c0.N rFS = fb Δ s := by rw [c0N, hFn, hFS]; omega
  have hops : OpsAll O noExt Z c0 headL :=
    head_ops Z c0 (by rw [c0N]; omega) (by rw [c0N]; omega) (by rw [hG0]; omega)
      (by rw [hG0, c0Nm]; omega) (by rw [hG0, c0Nm]; omega)
      (by rw [hG0, c0Nm]; omega)
  obtain ⟨hd1, hw1, hb1, hl1⟩ :=
    seg (lb := lb) hops (labOK_congr hL (by rw [hc0]; rfl) (by rw [hc0]; rfl))
  obtain ⟨eN, eA, eL, eLm, eNm, eAm, er⟩ := head_run (O := O) (ξ := noExt) c0
  obtain ⟨c1, hc1⟩ : ∃ x, x = run O noExt c0 headL := ⟨_, rfl⟩
  rw [← hc1] at eN eA eL eLm eNm eAm er hw1 hb1 hl1 hd1
  have hlen1 : headL.length = 7 := rfl
  rw [hlen1] at hw1 hb1
  have n1 : ∀ i, i ≠ rG → i ≠ rDd → i ≠ rCur → i ≠ rPh → c1.N i = c.N i := by
    intro i a b d e; rw [eN, ← c0N]
    simp [Function.update_of_ne a, Function.update_of_ne b, Function.update_of_ne d,
      Function.update_of_ne e]
  have n1G : c1.N rG = fb Δ s := by rw [eN]; simp [hG0]
  have n1D : c1.N rDd = c.Nm (fb Δ s) := by rw [eN]; simp [hG0, c0Nm]
  have n1C : c1.N rCur = c.Nm (fb Δ s + 1) := by rw [eN]; simp [hG0, c0Nm]
  have n1P : c1.N rPh = c.Nm (fb Δ s + 2) := by rw [eN]; simp [hG0, c0Nm]
  have a1 : c1.A aP = fb Δ s + 2 := by rw [eA]; simp [hG0]
  have hcj := njlt_cost Z rCur rDd c1 (by rw [n1C]; omega) (by rw [n1D]; omega)
  have hh2 : (Cond.njlt rCur rDd).holds c1 = true := by
    simp [Cond.holds, n1C, n1D, hi, hd, hilt]
  obtain ⟨c2, hc2⟩ : ∃ x, x = (Cond.njlt rCur rDd).after c1 := ⟨_, rfl⟩
  rw [← hc2] at hcj
  have c2N : c2.N = c1.N := by rw [hc2]; rfl
  have c2A : c2.A = c1.A := by rw [hc2]; rfl
  have c2L : c2.L = c1.L := by rw [hc2]; rfl
  have c2Lm : c2.Lm = c.Lm := by rw [hc2]; simp only [after_Lm]; rw [eLm, hc0]; rfl
  have c2Nm : c2.Nm = c.Nm := by rw [hc2, ← c0Nm, ← eNm]; rfl
  have c2Am : c2.Am = c.Am := by rw [hc2]; simp only [after_Am]; rw [eAm, hc0]; rfl
  have hl2 : LabOK lb c2 := labOK_congr hl1 (by rw [c2L]) (by rw [hc2]; rfl)
  have hK2' : c2.N rK2 = Ka Δ lam := by
    rw [c2N, n1 _ (by decide) (by decide) (by decide) (by decide), hK2, ka_eq]
  have hops2 : OpsAll O noExt Z c2 childL :=
    child_ops Z c2 (by rw [c2A, c2N, a1, n1G]) (by rw [c2N, n1 _ (by decide) (by decide)
      (by decide) (by decide), h1]) (by rw [c2N, n1G, n1C]; omega) (by rw [hK2']; omega)
      (by rw [c2N, n1P]; omega) (by rw [c2N, n1G, c2Nm]; omega)
      (by rw [hK2', c2N, n1G, c2Nm]; omega)
  obtain ⟨hd2, hw2, hb2, hl3⟩ := seg (lb := lb) hops2 hl2
  obtain ⟨fN, fA, fL, fLm, fNm, fAm, fr⟩ :=
    child_run (O := O) (ξ := noExt) c2 (by rw [c2A, c2N, a1, n1G])
      (by rw [c2N, n1 _ (by decide) (by decide) (by decide) (by decide), h1])
  obtain ⟨c3, hc3⟩ : ∃ x, x = run O noExt c2 childL := ⟨_, rfl⟩
  rw [← hc3] at fN fA fL fLm fNm fAm fr hd2 hw2 hb2 hl3
  have hlen2 : childL.length = 13 := rfl
  rw [hlen2] at hw2 hb2
  rw [hK2', c2N, n1G, n1C, hi, c2Nm] at fNm
  rw [c2N, n1G, n1C, hi, c2Lm] at fL
  have hGi : fb Δ s + (i + 1) = fb Δ s + 1 + i := by omega
  rw [hGi] at fL
  have n3 : ∀ r, r ≠ rCur → r ≠ rX → r ≠ rW → r ≠ rPw → r ≠ rPh → r ≠ rG → r ≠ rDd →
      c3.N r = c.N r := by
    intro r a b d e f g k
    rw [fN]; simp [Function.update_of_ne a, Function.update_of_ne b, Function.update_of_ne d,
      Function.update_of_ne e, Function.update_of_ne f]
    rw [c2N]; exact n1 r g k a f
  have n3P : c3.N rPh = H' := by rw [fN]; simp [c2N, n1P, hph]
  have hlC : c3.L lC = us.getD i 0 := by rw [fL, Function.update_self, hus i hilt]
  have m3 : ∀ a, a ≠ fb Δ s + 1 → a ≠ fb Δ s + 6 → c3.Nm a = c.Nm a := by
    intro a h1 h2; rw [fNm, Function.update_of_ne h2, Function.update_of_ne h1]
  have m3C : c3.Nm (fb Δ s + 1) = i + 1 := by rw [fNm]; simp
  have m3P : c3.Nm (fb Δ s + 6) = c.Nm (fb Δ s + 6) * Ka Δ lam := by rw [fNm]; simp
  have lm3 : c3.Lm = c.Lm := by rw [fLm, c2Lm]
  have hcur3 : ∀ j' < s + 1, frCur Δ c3 j' ≤ Δ + 1 := by
    intro j' hj'
    simp only [frCur, oCur]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with h | h
    · have hm := fb_mono Δ (show j' + 1 ≤ s by omega)
      have := fb_succ Δ j'
      rw [m3 _ (by omega) (by omega)]
      have := hcur j' h; simpa [frCur] using this
    · subst h; rw [m3C]; omega
  have hpf3 : ParamsOK Δ lam c3 := paramsOK_congr hPo (fun r hr => by
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := lt100 hr
    exact n3 r a6 a10 a11 a9 a7 a12 a5)
  obtain ⟨c4, hd4, rf4, hp4, hL4, eT4, eF4, eJ4, eAm4, below4, eLx4, eNd4, eus4, e14, e24, e34,
      e64, hw4, hb4⟩ :=
    push_code (j := j) hs hO resid hR c3 lC rPh (s + 1) H' (Or.inr rfl) hpf3 hl3
      (by rw [n3 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), hT])
      (by rw [n3 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), hFn]) n3P (by omega) (by omega) hcur3

  have hctx3 : ctxOf Δ c3 (s + 1) = ctxOf Δ c s ++ c.Lm (fb Δ s) :: us.take i := by
    rw [ctxOf_succ, ctxOf_congr s hcur (fun a _ => by rw [lm3])
      (fun a ha => m3 a (by omega) (by omega))]
    congr 1
    exact frCtx_stage (by rw [lm3]) m3C hilt (fun l hl => by rw [lm3]; exact hus l hl)
  have hctx4 : ctxOf Δ c4 (s + 1) = ctxOf Δ c3 (s + 1) :=
    ctxOf_congr (s + 1) hcur3 (fun a ha => (below4 a ha).1) (fun a ha => (below4 a ha).2)
  rw [hctx3, hlC] at eNd4 eus4
  rw [hlC] at eLx4
  have hbody : DExec O noExt (bodyCode resid) c0 c4 := by
    rw [hc2] at hd2
    exact DExec.seq _ _ _ _ _ hd1 (DExec.iteT _ _ _ _ _ hh2 (DExec.seq _ _ _ _ _ hd2 hd4))
  rw [hc0] at hbody
  have rf3 : RegFrame [bUnf, bResid, bMemb] [] c c3 := by
    refine ⟨?_, ?_, ?_⟩
    · intro r hr _
      obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, -⟩ := nbU hr
      exact n3 r a6 a10 a11 a9 a7 a12 a5
    · intro r hr
      obtain ⟨a0, a1, -⟩ := nbU hr
      refine ⟨?_, ?_⟩
      · rw [fL, Function.update_of_ne a1, c2L, eL, hc0]; rfl
      · rw [fA, Function.update_of_ne a0, c2A, eA, Function.update_of_ne a0, hc0]; rfl
    · rw [fr, hc2]; simp only [after_result]; rw [er, hc0]; rfl
  have rfA : RegFrame [bUnf, bResid, bMemb] [] c (jmpC c4) :=
    regFrame_trans rf3 (rf_jmpC rf4)
  refine ⟨jmpC c4, Steps.one hh hbody, ⟨hp4, hL4, ?_, ?_⟩, by simp [eT4], rfA, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [jmpC_N]; rw [eJ4, n3 _ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), hJ]
  · simp only [jmpC_N]; rw [eF4, eT4]
  · simp only [jmpC_Am]; rw [eAm4, fAm, c2Am]
  · intro a ha; simp only [jmpC_Lm]; rw [(below4 a ha).1, lm3]
  · intro a ha h1 h2; simp only [jmpC_Nm]; rw [(below4 a ha).2, m3 a h1 h2]
  · simp only [jmpC_Nm]; rw [(below4 _ (by omega)).2, m3C]
  · simp only [jmpC_Nm]; rw [(below4 _ (by omega)).2, m3P]
  · show ctxOf Δ c4 (s + 1) = _; rw [hctx4, hctx3]
  · intro j' hj'
    have h3 := hcur3 j' hj'
    have hm := fb_mono Δ (show j' + 1 ≤ s + 1 by omega)
    have := fb_succ Δ j'
    simp only [frCur, oCur, jmpC_Nm] at h3 ⊢; rw [(below4 _ (by omega)).2]; exact h3
  · exact eLx4
  · exact eNd4
  · exact eus4
  · exact e14
  · exact e24
  · exact e34
  · exact e64
  · simp only [jmpC_word]; rw [← hZ, show s + 1 + 1 = s + 2 from rfl] at hw4
    have := hcl.1; have := hcj.1; omega
  · simp only [jmpC_bit]; rw [← hZ, show s + 1 + 1 = s + 2 from rfl] at hb4
    have := hcl.2; have := hcj.2; omega

end Push

section Exc
variable {Δ : ℕ} {lam : ℚ} {lb j Kr : ℕ}

def It (Δ H : ℕ) : ℕ := (Δ + 2) ^ (H + 1)

theorem it_rec (Δ H : ℕ) : Δ * (1 + It Δ H) + 1 ≤ It Δ (H + 1) := by
  unfold It
  have hP : Δ + 2 ≤ (Δ + 2) ^ (H + 1) := by
    calc Δ + 2 = (Δ + 2) ^ 1 := (pow_one _).symm
      _ ≤ (Δ + 2) ^ (H + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [show (Δ + 2) ^ (H + 1 + 1) = (Δ + 2) ^ (H + 1) * (Δ + 2) from pow_succ _ _]
  generalize (Δ + 2) ^ (H + 1) = P at hP ⊢
  nlinarith

theorem it_pos (Δ H : ℕ) : 1 ≤ It Δ H := Nat.one_le_iff_ne_zero.mpr (by unfold It; positivity)

theorem it_mono (Δ : ℕ) {H H' : ℕ} (h : H ≤ H') : It Δ H ≤ It Δ H' :=
  Nat.pow_le_pow_right (by omega) (by omega)

theorem prod_le_pow (n K B : ℕ) (vs : ℕ → ℕ) (hv : ∀ l, vs l ≤ B) :
    ((List.range n).map (fun l => K + vs l)).prod ≤ (K + B) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, pow_succ]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact Nat.mul_le_mul ih (by have := hv n; omega)

theorem prod_pos' (n K : ℕ) (hK : 1 ≤ K) (vs : ℕ → ℕ) :
    1 ≤ ((List.range n).map (fun l => K + vs l)).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))

theorem ba_bound (hs : Standing Δ lam) (n : ℕ) (hn : n ≤ Δ) (vs : ℕ → ℕ)
    (hv : ∀ l, vs l ≤ lam.num.toNat * Ka Δ lam) :
    ((List.range n).map (fun l => Ka Δ lam + vs l)).prod ≤ BA Δ lam := by
  refine (prod_le_pow n _ _ vs hv).trans ?_
  have := (zc_facts Δ lam hs).2.2.2.2.2.2.2
  exact Nat.pow_le_pow_right (by omega) hn

theorem bp_bound (hs : Standing Δ lam) (i : ℕ) (hi : i ≤ Δ) :
    lam.num.toNat * Ka Δ lam ^ (i + 1) ≤ BP Δ lam := by
  have := (zc_facts Δ lam hs).2.2.2.2.2.2.2
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

def vsF (O : Oracle) (Δ : ℕ) (lam : ℚ) (H' : ℕ) (labs : List ℕ) (x l : ℕ) : ℕ :=
  unfoldO O Δ lam (kP Δ lam) H' (labs ++ x :: (residO O Δ labs x).take l)
    ((residO O Δ labs x).getD l 0)

theorem vsF_le (O : Oracle) (H' : ℕ) (labs : List ℕ) (x l : ℕ) :
    vsF O Δ lam H' labs x l ≤ lam.num.toNat * Ka Δ lam := unfoldO_le' _ _ _ _ _ _ _

theorem unfoldO_succ_eq (O : Oracle) (H' : ℕ) (labs : List ℕ) (x : ℕ) :
    unfoldO O Δ lam (kP Δ lam) (H' + 1) labs x =
      lam.num.toNat * Ka Δ lam ^ ((residO O Δ labs x).length + 1) /
        (lam.den * ((List.range (residO O Δ labs x).length).map
          (fun l => Ka Δ lam + vsF O Δ lam H' labs x l)).prod) := by
  rw [unfoldO, roundNode, childrenO]
  simp only [List.map_map, List.length_map, List.length_range]
  rw [ka_eq, ← pow_mul]
  rfl

def Stage (O : Oracle) (Δ : ℕ) (lam : ℚ) (c : Config) (s : ℕ) (labs : List ℕ)
    (x H' i : ℕ) : Prop :=
  c.Lm (fb Δ s) = x ∧ c.Nm (fb Δ s) = (residO O Δ labs x).length ∧
  (∀ l, l < (residO O Δ labs x).length →
    c.Lm (fb Δ s + 1 + l) = (residO O Δ labs x).getD l 0) ∧
  c.Nm (fb Δ s + 1) = i ∧ c.Nm (fb Δ s + 2) = H' + 1 ∧
  c.Nm (fb Δ s + 3) = ((List.range i).map (fun l => Ka Δ lam + vsF O Δ lam H' labs x l)).prod ∧
  c.Nm (fb Δ s + 6) = lam.num.toNat * Ka Δ lam ^ (i + 1)

def ExcP (O : Oracle) (Δ : ℕ) (lam : ℚ) (lb j Kr : ℕ) (resid : Stmt) (H : ℕ) : Prop :=
  ∀ (c : Config) (s x : ℕ) (labs : List ℕ), Inv Δ lam lb j c → c.N rT = s + 1 → j ≤ s →
    s + H ≤ j + hP Δ lam → ctxOf Δ c s = labs → (∀ j' < s, frCur Δ c j' ≤ Δ + 1) →
    Fresh O Δ lam c s labs x H →
    (∀ p, s = p + 1 → j < s →
      c.Nm (fb Δ p + 3) * (Ka Δ lam + unfoldO O Δ lam (kP Δ lam) H labs x) ≤ BA Δ lam) →
    ∃ c', Steps O noExt Cl (bodyCode resid) c c' ∧ Inv Δ lam lb j c' ∧ c'.N rT = s ∧
      RegFrame [bUnf, bResid, bMemb] [] c c' ∧ c'.Am = c.Am ∧
      (∀ a, a < fb Δ s → c'.Lm a = c.Lm a) ∧
      (∀ a, a < fb Δ s → (∀ p, s = p + 1 → j < s → a ≠ fb Δ p + 3) → c'.Nm a = c.Nm a) ∧
      (∀ p, s = p + 1 → j < s → c'.Nm (fb Δ p + 3) =
        c.Nm (fb Δ p + 3) * (Ka Δ lam + unfoldO O Δ lam (kP Δ lam) H labs x)) ∧
      (s = j → c'.N rOut = unfoldO O Δ lam (kP Δ lam) H labs x) ∧
      c'.word ≤ c.word + It Δ H * Qi Δ lam Kr j ∧
      c'.bit ≤ c.bit + It Δ H * ((lb + 1) * Qi Δ lam Kr j)

theorem qi_ge (j : ℕ) : 64 * (Zb Δ lam j + 2) ^ 2 ≤ Qi Δ lam Kr j := by unfold Qi; omega

theorem qi_ge_bit (j : ℕ) :
    64 * ((lb + 1) * (Zb Δ lam j + 2) ^ 2) ≤ (lb + 1) * Qi Δ lam Kr j := by
  unfold Qi; rw [Nat.mul_add]; nlinarith [Nat.zero_le ((lb + 1) * (Kr * (j + hP Δ lam + 2) ^ 2))]

theorem qi_child (j s : ℕ) (hs : s ≤ j + hP Δ lam) :
    64 * (Zb Δ lam j + 2) ^ 2 + Kr * (s + 2) ^ 2 ≤ Qi Δ lam Kr j ∧
    64 * ((lb + 1) * (Zb Δ lam j + 2) ^ 2) + Kr * (lb + 1) * (s + 2) ^ 2 ≤
      (lb + 1) * Qi Δ lam Kr j := by
  have h1 : (s + 2) ^ 2 ≤ (j + hP Δ lam + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : Kr * (s + 2) ^ 2 ≤ Kr * (j + hP Δ lam + 2) ^ 2 := Nat.mul_le_mul_left _ h1
  unfold Qi
  refine ⟨by omega, ?_⟩
  have h3 : Kr * (lb + 1) * (s + 2) ^ 2 ≤ (lb + 1) * (Kr * (j + hP Δ lam + 2) ^ 2) := by
    calc Kr * (lb + 1) * (s + 2) ^ 2 = (lb + 1) * (Kr * (s + 2) ^ 2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h2
  have h4 : (lb + 1) * (64 * (Zb Δ lam j + 2) ^ 2 + Kr * (j + hP Δ lam + 2) ^ 2) =
      64 * ((lb + 1) * (Zb Δ lam j + 2) ^ 2) + (lb + 1) * (Kr * (j + hP Δ lam + 2) ^ 2) := by
    ring
  omega

theorem ba_one (hs : Standing Δ lam) : 1 ≤ BA Δ lam := by
  have := ba_bound hs 0 (Nat.zero_le _) (fun _ => 0) (fun _ => Nat.zero_le _)
  simpa using this

theorem exc_zero (hs : Standing Δ lam) (resid : Stmt) : ExcP O Δ lam lb j Kr resid 0 := by
  intro c s x labs hI hT hjs hsh hctx hcur hF hpar
  obtain ⟨hx, hd, -, h1, h2, h3, h6⟩ := hF
  rw [if_pos rfl] at hd
  have hBP := bp_bound hs 0 (Nat.zero_le _)
  rw [zero_add, pow_one] at hBP
  obtain ⟨c', hst, hI', hT', rf, hLm, hAm, hNmP, hNmJ, hw, hb⟩ :=
    pop_iter (O := O) hs resid c s hI hT hjs (by omega) (by rw [h1, hd]) (by rw [hd]; omega)
      (by rw [h2]; omega) (by rw [h3]; exact ba_one hs) (by rw [h6]; exact hBP) 0
      (by rw [h2]; rfl) (Nat.zero_le _) (fun p hp hj => hpar p hp hj)
  have hq := qi_ge (Δ := Δ) (lam := lam) (Kr := Kr) j
  have hqb := qi_ge_bit (Δ := Δ) (lam := lam) (Kr := Kr) (lb := lb) j
  have hI1 := Nat.le_mul_of_pos_left (Qi Δ lam Kr j) (it_pos Δ 0)
  have hI2 := Nat.le_mul_of_pos_left ((lb + 1) * Qi Δ lam Kr j) (it_pos Δ 0)
  refine ⟨c', hst, hI', hT', regFrame_mono rf (by simp) (by simp), hAm,
    fun a _ => by rw [hLm], ?_, ?_, ?_, by omega, by omega⟩
  · intro a ha hne
    by_cases hjs' : j < s
    · obtain ⟨p, rfl⟩ : ∃ p, s = p + 1 := ⟨s - 1, by omega⟩
      rw [hNmP p rfl hjs', Function.update_of_ne (hne p rfl hjs')]
    · rw [(hNmJ (by omega)).1]
  · intro p hp hj; rw [hNmP p hp hj, Function.update_self]; rfl
  · intro h; exact (hNmJ h).2

def Inner (O : Oracle) (Δ : ℕ) (lam : ℚ) (lb j Kr : ℕ) (resid : Stmt) (c : Config) (s : ℕ)
    (labs : List ℕ) (x H' i : ℕ) (ci : Config) : Prop :=
  Steps O noExt Cl (bodyCode resid) c ci ∧ Inv Δ lam lb j ci ∧ ci.N rT = s + 1 ∧
  RegFrame [bUnf, bResid, bMemb] [] c ci ∧ ci.Am = c.Am ∧
  (∀ a, a < fb Δ s → ci.Lm a = c.Lm a ∧ ci.Nm a = c.Nm a) ∧
  Stage O Δ lam ci s labs x H' i ∧
  ci.word ≤ c.word + i * ((1 + It Δ H') * Qi Δ lam Kr j) ∧
  ci.bit ≤ c.bit + i * ((1 + It Δ H') * ((lb + 1) * Qi Δ lam Kr j))

theorem exc_step (hs : Standing Δ lam) (hO : OracleOK O Δ lb) (resid : Stmt)
    (hR : RS O Δ lam lb Kr resid) (H' : ℕ) (IH : ExcP O Δ lam lb j Kr resid H')
    (c : Config) (s x : ℕ) (labs : List ℕ) (hjs : j ≤ s) (hsh : s + (H' + 1) ≤ j + hP Δ lam)
    (hctx : ctxOf Δ c s = labs) (hcur : ∀ j' < s, frCur Δ c j' ≤ Δ + 1)
    (ci : Config) (i : ℕ) (hi : i < (residO O Δ labs x).length)
    (hin : Inner O Δ lam lb j Kr resid c s labs x H' i ci) :
    ∃ ci', Inner O Δ lam lb j Kr resid c s labs x H' (i + 1) ci' := by
  obtain ⟨hst, hI, hT, rf, hAm, hbel, hSt, hw, hb⟩ := hin
  obtain ⟨hx, hd, hus, hcu, hph, hacc, hpw⟩ := hSt
  have hdD : (residO O Δ labs x).length ≤ Δ := residO_length_le hO labs x
  have h8 := fsz_ge Δ
  have hfs := fb_succ Δ s
  have hf : fsz Δ = 4 * Δ + 8 := rfl
  have hcuri : ∀ j' < s, frCur Δ ci j' ≤ Δ + 1 := by
    intro j' hj'
    have hm := fb_mono Δ (show j' + 1 ≤ s by omega)
    have := fb_succ Δ j'
    have h := hcur j' hj'
    simp only [frCur, oCur] at h ⊢; rw [(hbel _ (by omega)).2]; exact h
  have hctxi : ctxOf Δ ci s = labs := by
    rw [← hctx]; exact ctxOf_congr s hcur (fun a ha => (hbel a ha).1) (fun a ha => (hbel a ha).2)
  have hpwB : ci.Nm (fb Δ s + 6) ≤ BP Δ lam := by rw [hpw]; exact bp_bound hs i (by omega)
  have hpwK : ci.Nm (fb Δ s + 6) * Ka Δ lam ≤ BP Δ lam := by
    rw [hpw, mul_assoc, ← pow_succ]; exact bp_bound hs (i + 1) (by omega)
  obtain ⟨c2, hst2, hI2, hT2, rf2, hAm2, hLm2, hNm2, hC2, hP2, hctx2, hcur2, hF2, hw2, hb2⟩ :=
    child_iter (j := j) hs hO resid hR ci s i H' (residO O Δ labs x) hI hT hjs (by omega) hd hus hcu hi hdD hph
      hpwB hpwK hcuri
  rw [hctxi, hx] at hctx2 hF2
  obtain ⟨c3, hst3, hI3, hT3, rf3, hAm3, hLm3, hNm3, hpar3, -, hw3, hb3⟩ :=
    IH c2 (s + 1) ((residO O Δ labs x).getD i 0) (labs ++ x :: (residO O Δ labs x).take i) hI2 hT2 (by omega) (by omega) hctx2
      hcur2 hF2 (by
        intro p hp _
        obtain rfl : p = s := by omega
        rw [hNm2 _ (by omega) (by omega) (by omega), hacc]
        have := ba_bound hs (i + 1) (by omega) (vsF O Δ lam H' labs x) (vsF_le O H' labs x)
        rw [List.range_succ, List.map_append, List.prod_append] at this
        simpa [vsF] using this)
  have hv3 := hpar3 s rfl (by omega)
  rw [hNm2 _ (by omega) (by omega) (by omega)] at hv3
  have hq := qi_child (Δ := Δ) (lam := lam) (Kr := Kr) (lb := lb) j s (by omega)
  have hne : ∀ a, a < fb Δ (s + 1) → a ≠ fb Δ s + 3 → c3.Nm a = c2.Nm a := by
    intro a ha hne; exact hNm3 a ha (fun p hp _ => by obtain rfl : p = s := (by omega); exact hne)
  refine ⟨c3, Steps.trans hst (Steps.trans hst2 hst3), hI3, hT3,
    regFrame_trans rf (regFrame_trans rf2 rf3), by rw [hAm3, hAm2, hAm], ?_,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro a ha
    refine ⟨by rw [hLm3 a (by omega), hLm2 a (by omega), (hbel a ha).1], ?_⟩
    rw [hne a (by omega) (by omega), hNm2 a (by omega) (by omega) (by omega), (hbel a ha).2]
  · rw [hLm3 _ (by omega), hLm2 _ (by omega), hx]
  · rw [hne _ (by omega) (by omega), hNm2 _ (by omega) (by omega) (by omega), hd]
  · intro l hl
    rw [hLm3 _ (by omega), hLm2 _ (by omega), hus l hl]
  · rw [hne _ (by omega) (by omega), hC2]
  · rw [hne _ (by omega) (by omega), hNm2 _ (by omega) (by omega) (by omega), hph]
  · rw [hv3, hacc, List.range_succ, List.map_append, List.prod_append]
    simp [vsF]
  · rw [hne _ (by omega) (by omega), hP2, hpw, mul_assoc, ← pow_succ]
  · have e1 : (i + 1) * ((1 + It Δ H') * Qi Δ lam Kr j) =
        i * ((1 + It Δ H') * Qi Δ lam Kr j) + Qi Δ lam Kr j + It Δ H' * Qi Δ lam Kr j := by ring
    rw [e1]; omega
  · have e1 : (i + 1) * ((1 + It Δ H') * ((lb + 1) * Qi Δ lam Kr j)) =
        i * ((1 + It Δ H') * ((lb + 1) * Qi Δ lam Kr j)) + (lb + 1) * Qi Δ lam Kr j +
          It Δ H' * ((lb + 1) * Qi Δ lam Kr j) := by ring
    rw [e1]; omega

theorem exc_succ (hs : Standing Δ lam) (hO : OracleOK O Δ lb) (resid : Stmt)
    (hR : RS O Δ lam lb Kr resid) (H' : ℕ) (IH : ExcP O Δ lam lb j Kr resid H') :
    ExcP O Δ lam lb j Kr resid (H' + 1) := by
  intro c s x labs hI hT hjs hsh hctx hcur hF hpar
  obtain ⟨hx, hd, hus, h1, h2, h3, h6⟩ := hF
  rw [if_neg (Nat.add_one_ne_zero H')] at hd
  have hdD : (residO O Δ labs x).length ≤ Δ := residO_length_le hO labs x
  have h8 := fsz_ge Δ
  have hfs := fb_succ Δ s
  have hinner : ∀ i, i ≤ (residO O Δ labs x).length →
      ∃ ci, Inner O Δ lam lb j Kr resid c s labs x H' i ci := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨c, Steps.refl _, hI, hT, regFrame_refl _ _ _, rfl, fun a _ => ⟨rfl, rfl⟩,
        ⟨hx, hd, fun l hl => hus l (by rw [hd]; exact hl), h1, h2, by rw [h3]; simp, by
          rw [h6, zero_add, pow_one]⟩, by simp, by simp⟩
    | succ i ih =>
      intro hi
      obtain ⟨ci, hci⟩ := ih (by omega)
      exact exc_step hs hO resid hR H' IH c s x labs hjs hsh hctx hcur ci i (by omega) hci
  obtain ⟨cd, hst, hId, hTd, rfd, hAmd, hbel, hSt, hwd, hbd⟩ := hinner _ le_rfl
  obtain ⟨-, hdd, -, hcu, hph, hacc, hpw⟩ := hSt
  obtain ⟨c', hst', hI', hT', rf', hLm', hAm', hNmP, hNmJ, hw', hb'⟩ :=
    pop_iter (O := O) hs resid cd s hId hTd hjs (by omega) (by rw [hcu, hdd])
      (by rw [hdd]; exact hdD) (by rw [hph]; omega)
      (by rw [hacc]; exact ba_bound hs _ hdD _ (vsF_le O H' labs x))
      (by rw [hpw]; exact bp_bound hs _ hdD)
      (unfoldO O Δ lam (kP Δ lam) (H' + 1) labs x)
      (by rw [hph, if_neg (Nat.add_one_ne_zero H'), hpw, hacc, unfoldO_succ_eq])
      (unfoldO_le' _ _ _ _ _ _ _)
      (by
        intro p hp hj
        subst hp
        have := fb_succ Δ p
        rw [(hbel _ (by omega)).2]; exact hpar p rfl hj)
  have hq := qi_ge (Δ := Δ) (lam := lam) (Kr := Kr) j
  have hqb := qi_ge_bit (Δ := Δ) (lam := lam) (Kr := Kr) (lb := lb) j
  have hr := it_rec Δ H'
  have k1 : (residO O Δ labs x).length * ((1 + It Δ H') * Qi Δ lam Kr j) ≤
      Δ * ((1 + It Δ H') * Qi Δ lam Kr j) := Nat.mul_le_mul_right _ hdD
  have k2 : (residO O Δ labs x).length * ((1 + It Δ H') * ((lb + 1) * Qi Δ lam Kr j)) ≤
      Δ * ((1 + It Δ H') * ((lb + 1) * Qi Δ lam Kr j)) := Nat.mul_le_mul_right _ hdD
  have k3 : (Δ * (1 + It Δ H') + 1) * Qi Δ lam Kr j ≤ It Δ (H' + 1) * Qi Δ lam Kr j :=
    Nat.mul_le_mul_right _ hr
  have k4 : (Δ * (1 + It Δ H') + 1) * ((lb + 1) * Qi Δ lam Kr j) ≤
      It Δ (H' + 1) * ((lb + 1) * Qi Δ lam Kr j) := Nat.mul_le_mul_right _ hr
  have e3 : (Δ * (1 + It Δ H') + 1) * Qi Δ lam Kr j =
      Δ * ((1 + It Δ H') * Qi Δ lam Kr j) + Qi Δ lam Kr j := by ring
  have e4 : (Δ * (1 + It Δ H') + 1) * ((lb + 1) * Qi Δ lam Kr j) =
      Δ * ((1 + It Δ H') * ((lb + 1) * Qi Δ lam Kr j)) + (lb + 1) * Qi Δ lam Kr j := by ring
  refine ⟨c', Steps.trans hst hst', hI', hT',
    regFrame_trans rfd (regFrame_mono rf' (by simp) (by simp)), by rw [hAm', hAmd],
    fun a ha => by rw [hLm', (hbel a ha).1], ?_, ?_, ?_, by omega, by omega⟩
  · intro a ha hne
    by_cases hjs' : j < s
    · obtain ⟨p, rfl⟩ : ∃ p, s = p + 1 := ⟨s - 1, by omega⟩
      rw [hNmP p rfl hjs', Function.update_of_ne (hne p rfl hjs'), (hbel a ha).2]
    · rw [(hNmJ (by omega)).1, (hbel a ha).2]
  · intro p hp hj
    subst hp
    have := fb_succ Δ p
    rw [hNmP p rfl hj, Function.update_self, (hbel _ (by omega)).2]
  · intro h; exact (hNmJ h).2

theorem exc (hs : Standing Δ lam) (hO : OracleOK O Δ lb) (resid : Stmt)
    (hR : RS O Δ lam lb Kr resid) (H : ℕ) : ExcP O Δ lam lb j Kr resid H := by
  induction H with
  | zero => exact exc_zero hs resid
  | succ H ih => exact exc_succ hs hO resid hR H ih

end Exc

section Final
variable {Δ : ℕ} {lam : ℚ}

def C3 (Δ : ℕ) (lam : ℚ) : ℕ := fsz Δ * (hP Δ lam + 3) + Zc Δ lam + 2

def Kfin (Δ : ℕ) (lam : ℚ) (Kr : ℕ) : ℕ :=
  24 * C3 Δ lam ^ 2 + 1 + Kr + It Δ (hP Δ lam) * (64 * C3 Δ lam ^ 2 + Kr * (hP Δ lam + 2) ^ 2)

theorem final_bound (Kr j H : ℕ) (hH : H ≤ hP Δ lam) :
    24 * (Zb Δ lam j + 2) ^ 2 + 1 + Kr * (j + 1) ^ 2 + It Δ H * Qi Δ lam Kr j ≤
      Kfin Δ lam Kr * (j + 1) ^ 2 := by
  have hZb : Zb Δ lam j + 2 ≤ C3 Δ lam * (j + 1) := by
    unfold Zb C3 fb
    have : fsz Δ * (j + hP Δ lam + 3) ≤ fsz Δ * (hP Δ lam + 3) * (j + 1) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by nlinarith)
    nlinarith
  have hU : (Zb Δ lam j + 2) ^ 2 ≤ C3 Δ lam ^ 2 * (j + 1) ^ 2 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hZb 2
  have hV : (j + hP Δ lam + 2) ^ 2 ≤ (hP Δ lam + 2) ^ 2 * (j + 1) ^ 2 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by nlinarith) 2
  have hKV := Nat.mul_le_mul_left Kr hV
  have hQ : Qi Δ lam Kr j ≤ (64 * C3 Δ lam ^ 2 + Kr * (hP Δ lam + 2) ^ 2) * (j + 1) ^ 2 := by
    unfold Qi
    calc 64 * (Zb Δ lam j + 2) ^ 2 + Kr * (j + hP Δ lam + 2) ^ 2
        ≤ 64 * (C3 Δ lam ^ 2 * (j + 1) ^ 2) + Kr * ((hP Δ lam + 2) ^ 2 * (j + 1) ^ 2) := by
          omega
      _ = _ := by ring
  have hI := Nat.mul_le_mul (it_mono Δ hH) hQ
  have hJ : 1 ≤ (j + 1) ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc 24 * (Zb Δ lam j + 2) ^ 2 + 1 + Kr * (j + 1) ^ 2 + It Δ H * Qi Δ lam Kr j
      ≤ 24 * (C3 Δ lam ^ 2 * (j + 1) ^ 2) + (j + 1) ^ 2 + Kr * (j + 1) ^ 2 +
        It Δ (hP Δ lam) * ((64 * C3 Δ lam ^ 2 + Kr * (hP Δ lam + 2) ^ 2) * (j + 1) ^ 2) := by
        omega
    _ = Kfin Δ lam Kr * (j + 1) ^ 2 := by unfold Kfin; ring

end Final

end UNF

open UNF in
theorem unfCode_spec (resid : Stmt) (hr : ResidSpec resid) : UnfSpec (unfCode resid) := by
  refine ⟨?_, ?_⟩
  · simp only [unfCode, pushCode, bodyCode, popCode, Stmt.WF, hr.1, Bool.and_true,
      Bool.true_and, Bool.and_eq_true]
    repeat' constructor
    all_goals (apply straight_WF; decide)
  intro Δ lam hs
  obtain ⟨Kr, hRK⟩ := rs_of hr hs
  refine ⟨Kfin Δ lam Kr, ?_⟩
  intro O lb c hO hL hPo
  intro j hH hcur
  have hj : j = c.N (blk bUnf 0) := rfl
  clear_value j
  have hjJ : c.N rJ = j := hj.symm
  have hR := hRK O lb hO
  set H0 := c.N (blk bUnf 1) with hH0
  have hPo' := hPo
  obtain ⟨h0, h1, -, -, -, -, -, -, -, -, -, hFS⟩ := hPo'
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := zb_facts (j := j) hs (s := j) (by omega)
  obtain ⟨c1', c2', c3', c4', c5', c6', c7', c8'⟩ := zc_facts Δ lam hs
  set Z := Zb Δ lam j with hZ
  have hU' : (Z + 2) ^ 2 ≤ (lb + 1) * (Z + 2) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
  have hU1 : 1 ≤ (Z + 2) ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)

  have hops : OpsAll O noExt Z c initL := init_ops Z c (by rw [hjJ]; omega) (by rw [hFS]; omega)
  obtain ⟨hd1, hw1, hb1, hl1⟩ := seg (lb := lb) hops hL
  obtain ⟨eN, eA, eL, eLm, eNm, eAm, er⟩ := init_run (O := O) (ξ := noExt) c
  obtain ⟨c1, hc1⟩ : ∃ x, x = run O noExt c initL := ⟨_, rfl⟩
  rw [← hc1] at eN eA eL eLm eNm eAm er hd1 hw1 hb1 hl1
  have hlen1 : initL.length = 2 := rfl
  rw [hlen1] at hw1 hb1
  have n1 : ∀ i, i ≠ rT → i ≠ rFn → c1.N i = c.N i := fun i a b => by
    rw [eN, Function.update_of_ne b, Function.update_of_ne a]
  have n1T : c1.N rT = j := by rw [eN]; simp [hjJ]
  have n1F : c1.N rFn = fb Δ j := by rw [eN]; simp [hFS, hjJ, fb]
  have hctx1 : ctxOf Δ c1 j = ctxOf Δ c j := by
    unfold ctxOf frCtx frCur frV; rw [eLm, eNm]
  have hcur1 : ∀ j' < j, frCur Δ c1 j' ≤ Δ + 1 := by
    intro j' hj'; have := hcur j' hj'; unfold frCur at this ⊢; rw [eNm]; exact this

  obtain ⟨c2, hd2, rf2, hp2, hL2, eT2, eF2, eJ2, eAm2, below2, eLx2, eNd2, eus2, e12, e22, e32,
      e62, hw2, hb2⟩ :=
    push_code (j := j) hs hO resid hR c1 lX rHt j H0 (Or.inl rfl)
      (paramsOK_congr hPo (fun i hi => n1 i (by simp only [rT]; omega) (by simp only [rFn]; omega)))
      hl1 n1T n1F (by rw [n1 _ (by decide) (by decide)]; rfl) (by omega) hH hcur1
  rw [hctx1, eL] at eNd2 eus2
  rw [eL] at eLx2
  have hctx2 : ctxOf Δ c2 j = ctxOf Δ c j := by
    rw [← hctx1]
    exact ctxOf_congr j hcur1 (fun a ha => (below2 a ha).1) (fun a ha => (below2 a ha).2)
  have hcur2 : ∀ j' < j, frCur Δ c2 j' ≤ Δ + 1 := by
    intro j' hj'
    have hm := fb_mono Δ (show j' + 1 ≤ j by omega)
    have := fb_succ Δ j'
    have h := hcur1 j' hj'
    have h8 := fsz_ge Δ
    simp only [frCur, oCur] at h ⊢; rw [(below2 _ (by omega)).2]; exact h

  obtain ⟨c3, hst3, hI3, hT3, rf3, hAm3, hLm3, hNm3, -, hOut3, hw3, hb3⟩ :=
    exc (j := j) hs hO resid hR H0 c2 j (c.L lX) (ctxOf Δ c j)
      ⟨hp2, hL2, by rw [eJ2, n1 _ (by decide) (by decide), hjJ], by rw [eF2, eT2]⟩ eT2 le_rfl
      (by omega) hctx2 hcur2 ⟨eLx2, eNd2, eus2, e12, e22, e32, e62⟩
      (fun p _ hj' => absurd hj' (lt_irrefl _))

  obtain ⟨hPo3, hL3, hJ3, hF3⟩ := hI3
  have hh : Cl.holds c3 = false := by simp [Cl, Cond.holds, hJ3, hT3]
  have hcl := njlt_cost Z rJ rT c3 (by omega) (by omega)
  have hloop : DExec O noExt (.loop Cl (bodyCode resid)) c2 (jmpC (Cl.after c3)) :=
    Steps.loop hst3 (DExec.loopF _ _ _ hh)
  have hd1' : DExec O noExt (straight initL) c c1 := hd1
  have rf1 : RegFrame [bUnf, bResid, bMemb] [] c c1 := by
    refine ⟨fun i hi _ => ?_, fun i hi => ⟨by rw [eL], by rw [eA]⟩, by rw [er]⟩
    obtain ⟨-, -, -, a3, a4, -⟩ := nbU hi
    exact n1 i a3 a4
  refine ⟨jmpC (Cl.after c3), DExec.seq _ _ _ _ _ hd1' (DExec.seq _ _ _ _ _ hd2 hloop),
    regFrame_trans rf1 (regFrame_trans rf2 rf3), ?_, ?_, ?_⟩
  · intro a ha
    refine ⟨?_, ?_, ?_⟩
    · simp only [jmpC_Lm, after_Lm]; rw [hLm3 a ha, (below2 a ha).1, eLm]
    · simp only [jmpC_Nm, after_Nm]
      rw [hNm3 a ha (fun p _ hj' => absurd hj' (lt_irrefl _)), (below2 a ha).2, eNm]
    · simp only [jmpC_Am, after_Am]; rw [hAm3, eAm2, eAm]
  · simp only [jmpC_N, after_N]; exact hOut3 rfl
  · have hfin := final_bound (Δ := Δ) (lam := lam) Kr j H0 hH
    rw [← hZ] at hw2 hb2 hfin
    have ew : (Cl.after c3).word = ((Cond.njlt rJ rT).after c3).word := rfl
    have eb : (Cl.after c3).bit = ((Cond.njlt rJ rT).after c3).bit := rfl
    have e1 : (lb + 1) * (24 * (Z + 2) ^ 2 + 1 + Kr * (j + 1) ^ 2 + It Δ H0 * Qi Δ lam Kr j) =
        24 * ((lb + 1) * (Z + 2) ^ 2) + (lb + 1) + Kr * (lb + 1) * (j + 1) ^ 2 +
          It Δ H0 * ((lb + 1) * Qi Δ lam Kr j) := by ring
    have e2 : Kfin Δ lam Kr * (lb + 1) * (j + 1) ^ 2 = (lb + 1) * (Kfin Δ lam Kr * (j + 1) ^ 2) := by
      ring
    have fbb := Nat.mul_le_mul_left (lb + 1) hfin
    constructor
    · simp only [jmpC_word]; have := hcl.1; omega
    · simp only [jmpC_bit]; have := hcl.2; rw [e2]; omega

end HCLS

end


