-- Prove2me | Definitions.hex_31.hex_c7.Def_OPS716_CoreR
-- name    : OPS716_CoreR
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T06:10:31.067642+00:00
-- url     : https://prove2.me/theorems/31c76ee5-7d1e-5402-b8ac-0428a9fbd2d3
-- title:
--   Algebraic machine verification core: Hoare-style run rules, loops, matrix macros, multiplier calls, rectangular multiplication
-- statement:
--   Library unit for the proof of Theorem 1.1 of *Fast Odd Permutation Sums in Characteristic Two*. It develops a verification layer for the mission's algebraic machine model: a terminating-run relation with sequencing, branching and loop rules, a memory layout of matrices and index arrays with frame (effect) summaries, verified matrix macros (fill, copy, transpose, row/column selection, entrywise operations, accumulation, naive product, input and output), a verified call of an arbitrary supplied multiplier program $ inside a fresh memory region, and a verified rectangular product routine of cost (abc\cdot\min(a,b,c)^{\omega-3})$ built from padded square blocks.
-- source:
--   Fast Odd Permutation Sums in Characteristic Two (mission 716 paper), Sections 3-4 and Theorem 1.1

import Definitions.hex_f6.hex_27.Def_OddPermSum_Evaluation_achievedExponent

section
set_option autoImplicit false

namespace OPS
open OddPermSum.Evaluation

section
variable {F : Type*} [Field F] [DecidableEq F] {n : ℕ} {inp : List F}

theorem exec_zero (p : AlgebraicProgram F) (s : MachineState F) :
    execute n inp 0 p s = none := rfl

theorem exec_seq (f : ℕ) (a b : AlgebraicProgram F) (s : MachineState F) :
    execute n inp (f+1) (.sequence a b) s = (execute n inp f a s).bind (execute n inp f b) := rfl

theorem exec_branch (f : ℕ) (c : IndexExpr) (a b : AlgebraicProgram F) (s : MachineState F) :
    execute n inp (f+1) (.branch c a b) s =
      execute n inp f (if c.eval n s.indices = 0 then b else a) s := rfl

theorem exec_loop (f : ℕ) (c : IndexExpr) (a : AlgebraicProgram F) (s : MachineState F) :
    execute n inp (f+1) (.loop c a) s =
      if c.eval n s.indices = 0 then some s
      else (execute n inp f a s).bind (execute n inp f (.loop c a)) := rfl

theorem execute_mono_succ (f : ℕ) :
    ∀ (p : AlgebraicProgram F) (s t : MachineState F),
    execute n inp f p s = some t → execute n inp (f+1) p s = some t := by
  induction f with
  | zero => intro p s t h; simp [exec_zero] at h
  | succ f ih =>
    intro p s t h
    cases p with
    | sequence a b =>
      rw [exec_seq] at h ⊢
      cases ha : execute n inp f a s with
      | none => simp [ha] at h
      | some u =>
        rw [ha] at h
        rw [ih a s u ha]; exact ih b u t h
    | branch c a b =>
      rw [exec_branch] at h ⊢
      exact ih _ s t h
    | loop c a =>
      rw [exec_loop] at h ⊢
      split_ifs at h ⊢ with hc
      · exact h
      · cases ha : execute n inp f a s with
        | none => simp [ha] at h
        | some u =>
          rw [ha] at h
          rw [ih a s u ha]; exact ih _ u t h
    | _ => exact h

theorem execute_mono {f f' : ℕ} (hf : f ≤ f') {p : AlgebraicProgram F} {s t : MachineState F}
    (h : execute n inp f p s = some t) : execute n inp f' p s = some t := by
  induction hf with
  | refl => exact h
  | step _ ih => exact execute_mono_succ _ _ _ _ ih

variable (n inp) in

def Runs (p : AlgebraicProgram F) (s t : MachineState F) : Prop :=
  ∃ f, execute n inp f p s = some t

theorem Runs.det {p : AlgebraicProgram F} {s t t' : MachineState F}
    (h : Runs n inp p s t) (h' : Runs n inp p s t') : t = t' := by
  obtain ⟨f, hf⟩ := h; obtain ⟨f', hf'⟩ := h'
  have h1 := execute_mono (le_max_left f f') hf
  have h2 := execute_mono (le_max_right f f') hf'
  rw [h1] at h2; exact Option.some.inj h2

theorem Runs.seq {a b : AlgebraicProgram F} {s t u : MachineState F}
    (h1 : Runs n inp a s t) (h2 : Runs n inp b t u) : Runs n inp (.sequence a b) s u := by
  obtain ⟨f, hf⟩ := h1; obtain ⟨g, hg⟩ := h2
  refine ⟨max f g + 1, ?_⟩
  rw [exec_seq, execute_mono (le_max_left f g) hf]
  exact execute_mono (le_max_right f g) hg

theorem Runs.branch_pos {c : IndexExpr} {a b : AlgebraicProgram F} {s t : MachineState F}
    (hc : c.eval n s.indices ≠ 0) (h : Runs n inp a s t) : Runs n inp (.branch c a b) s t := by
  obtain ⟨f, hf⟩ := h; exact ⟨f+1, by rw [exec_branch, if_neg hc]; exact hf⟩

theorem Runs.branch_neg {c : IndexExpr} {a b : AlgebraicProgram F} {s t : MachineState F}
    (hc : c.eval n s.indices = 0) (h : Runs n inp b s t) : Runs n inp (.branch c a b) s t := by
  obtain ⟨f, hf⟩ := h; exact ⟨f+1, by rw [exec_branch, if_pos hc]; exact hf⟩

theorem Runs.loop_stop {c : IndexExpr} {a : AlgebraicProgram F} {s : MachineState F}
    (hc : c.eval n s.indices = 0) : Runs n inp (.loop c a) s s :=
  ⟨1, by rw [exec_loop, if_pos hc]⟩

theorem Runs.loop_step {c : IndexExpr} {a : AlgebraicProgram F} {s t u : MachineState F}
    (hc : c.eval n s.indices ≠ 0) (h1 : Runs n inp a s t) (h2 : Runs n inp (.loop c a) t u) :
    Runs n inp (.loop c a) s u := by
  obtain ⟨f, hf⟩ := h1; obtain ⟨g, hg⟩ := h2
  refine ⟨max f g + 1, ?_⟩
  rw [exec_loop, if_neg hc, execute_mono (le_max_left f g) hf]
  exact execute_mono (le_max_right f g) hg

theorem Runs.skip (s : MachineState F) : Runs n inp .skip s s := ⟨1, rfl⟩

theorem Runs.setIndex (d a : IndexExpr) (s : MachineState F) :
    Runs n inp (.setIndex d a) s
      { s with indices := Function.update s.indices (d.eval n s.indices) (a.eval n s.indices) } :=
  ⟨1, rfl⟩

theorem Runs.constant (d : IndexExpr) (v : F) (s : MachineState F) :
    Runs n inp (.constant d v) s
      { s with registers := Function.update s.registers (d.eval n s.indices) v } := ⟨1, rfl⟩

theorem Runs.input (d a : IndexExpr) (s : MachineState F) :
    Runs n inp (.input d a) s
      { s with registers := Function.update s.registers (d.eval n s.indices) (inp.getD (a.eval n s.indices) 0) } := ⟨1, rfl⟩

theorem Runs.copy (d a : IndexExpr) (s : MachineState F) :
    Runs n inp (.copy d a) s
      { s with registers := Function.update s.registers (d.eval n s.indices) (s.registers (a.eval n s.indices)) } := ⟨1, rfl⟩

theorem Runs.add (d a b : IndexExpr) (s : MachineState F) :
    Runs n inp (.add d a b) s
      { s with registers := Function.update s.registers (d.eval n s.indices) (s.registers (a.eval n s.indices) + s.registers (b.eval n s.indices)), arithmetic := s.arithmetic + 1 } := ⟨1, rfl⟩

theorem Runs.sub (d a b : IndexExpr) (s : MachineState F) :
    Runs n inp (.sub d a b) s
      { s with registers := Function.update s.registers (d.eval n s.indices) (s.registers (a.eval n s.indices) - s.registers (b.eval n s.indices)), arithmetic := s.arithmetic + 1 } := ⟨1, rfl⟩

theorem Runs.mul (d a b : IndexExpr) (s : MachineState F) :
    Runs n inp (.mul d a b) s
      { s with registers := Function.update s.registers (d.eval n s.indices) (s.registers (a.eval n s.indices) * s.registers (b.eval n s.indices)), arithmetic := s.arithmetic + 1 } := ⟨1, rfl⟩

theorem Runs.inverse (d a : IndexExpr) (s : MachineState F)
    (h : s.registers (a.eval n s.indices) ≠ 0) :
    Runs n inp (.inverse d a) s
      { s with registers := Function.update s.registers (d.eval n s.indices) (s.registers (a.eval n s.indices))⁻¹, arithmetic := s.arithmetic + 1, tests := s.tests + 1 } :=
  ⟨1, by simp only [execute]; rw [if_neg h]⟩

theorem Runs.zeroTest (d a : IndexExpr) (s : MachineState F) :
    Runs n inp (.zeroTest d a) s
      { s with indices := Function.update s.indices (d.eval n s.indices) (if s.registers (a.eval n s.indices) = 0 then 1 else 0), tests := s.tests + 1 } := ⟨1, rfl⟩

theorem Runs.output (a : IndexExpr) (s : MachineState F) :
    Runs n inp (.output a) s
      { s with outputs := s.outputs ++ [s.registers (a.eval n s.indices)] } := ⟨1, rfl⟩

theorem Runs.loop_of {c : IndexExpr} {a : AlgebraicProgram F} (P : MachineState F → Prop)
    (μ : MachineState F → ℕ)
    (hstep : ∀ s, P s → c.eval n s.indices ≠ 0 → ∃ t, Runs n inp a s t ∧ P t ∧ μ t < μ s) :
    ∀ s, P s → ∃ t, Runs n inp (.loop c a) s t ∧ P t ∧ c.eval n t.indices = 0 := by
  intro s hs
  induction hμ : μ s using Nat.strong_induction_on generalizing s with
  | _ m ih =>
    by_cases hc : c.eval n s.indices = 0
    · exact ⟨s, Runs.loop_stop hc, hs, hc⟩
    · obtain ⟨t, ht, hPt, hlt⟩ := hstep s hs hc
      obtain ⟨u, hu, hPu, hcu⟩ := ih (μ t) (hμ ▸ hlt) t hPt rfl
      exact ⟨u, Runs.loop_step hc ht hu, hPu, hcu⟩

end

namespace IE

def pair (a b : IndexExpr) : IndexExpr :=
  .add (.mul (.less a b) (.add (.mul b b) a))
    (.mul (.sub (.literal 1) (.less a b)) (.add (.add (.mul a a) a) b))

@[simp] theorem eval_pair (n : ℕ) (r : ℕ → ℕ) (a b : IndexExpr) :
    (pair a b).eval n r = Nat.pair (a.eval n r) (b.eval n r) := by
  simp only [pair, IndexExpr.eval, Nat.pair]
  split_ifs <;> simp

def fa (κ i j : IndexExpr) : IndexExpr := .mul (.literal 2) (pair κ (pair i j))

def ia (κ i : IndexExpr) : IndexExpr := .mul (.literal 2) (pair κ i)

def ri (κ i : IndexExpr) : IndexExpr := .read (ia κ i)
end IE

def faddr (κ i j : ℕ) : ℕ := 2 * Nat.pair κ (Nat.pair i j)
def iaddr (κ i : ℕ) : ℕ := 2 * Nat.pair κ i

@[simp] theorem IE.eval_fa (n : ℕ) (r : ℕ → ℕ) (κ i j : IndexExpr) :
    (IE.fa κ i j).eval n r = faddr (κ.eval n r) (i.eval n r) (j.eval n r) := by
  simp [IE.fa, faddr, IndexExpr.eval]
@[simp] theorem IE.eval_ia (n : ℕ) (r : ℕ → ℕ) (κ i : IndexExpr) :
    (IE.ia κ i).eval n r = iaddr (κ.eval n r) (i.eval n r) := by
  simp [IE.ia, iaddr, IndexExpr.eval]
@[simp] theorem IE.eval_ri (n : ℕ) (r : ℕ → ℕ) (κ i : IndexExpr) :
    (IE.ri κ i).eval n r = r (iaddr (κ.eval n r) (i.eval n r)) := by
  simp [IE.ri, IndexExpr.eval]

theorem faddr_inj {κ i j κ' i' j' : ℕ} :
    faddr κ i j = faddr κ' i' j' ↔ κ = κ' ∧ i = i' ∧ j = j' := by
  constructor
  · intro h
    have h1 : Nat.pair κ (Nat.pair i j) = Nat.pair κ' (Nat.pair i' j') := by
      unfold faddr at h; omega
    rw [Nat.pair_eq_pair] at h1
    obtain ⟨rfl, h2⟩ := h1
    rw [Nat.pair_eq_pair] at h2
    exact ⟨rfl, h2⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

theorem iaddr_inj {κ i κ' i' : ℕ} : iaddr κ i = iaddr κ' i' ↔ κ = κ' ∧ i = i' := by
  constructor
  · intro h
    have h1 : Nat.pair κ i = Nat.pair κ' i' := by unfold iaddr at h; omega
    exact Nat.pair_eq_pair.mp h1
  · rintro ⟨rfl, rfl⟩; rfl

theorem faddr_ne_odd (κ i j m : ℕ) : faddr κ i j ≠ 2 * m + 1 := by unfold faddr; omega
theorem iaddr_ne_odd (κ i m : ℕ) : iaddr κ i ≠ 2 * m + 1 := by unfold iaddr; omega

section
variable {F : Type*}

def mat (s : MachineState F) (κ i j : ℕ) : F := s.registers (faddr κ i j)
def arr (s : MachineState F) (κ i : ℕ) : ℕ := s.indices (iaddr κ i)

def KCTR : ℕ := 1
def KDIM : ℕ := 2
def KOCT : ℕ := 3

def KBUF : ℕ := 1
def KOBUF : ℕ := 2

def Fresh (s : MachineState F) [Zero F] : Prop :=
  ∀ c, arr s KCTR 0 ≤ c → ∀ a, s.registers (2 * Nat.pair c a + 1) = 0 ∧
    s.indices (2 * Nat.pair c a + 1) = 0

structure Eff [Zero F] (KF KI : ℕ → Prop) (s t : MachineState F) : Prop where
  frF : ∀ κ, ¬ KF κ → ∀ i j, mat t κ i j = mat s κ i j
  frI : ∀ κ, ¬ KI κ → ∀ i, arr t κ i = arr s κ i
  out : t.outputs = s.outputs
  fresh : Fresh s → Fresh t
  ctr : arr s KCTR 0 ≤ arr t KCTR 0

theorem Eff.refl [Zero F] (s : MachineState F) : Eff (fun _ => False) (fun _ => False) s s :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl, rfl, id, le_rfl⟩

theorem Eff.trans [Zero F] {KF KI KF' KI' : ℕ → Prop} {s t u : MachineState F}
    (h1 : Eff KF KI s t) (h2 : Eff KF' KI' t u) :
    Eff (fun κ => KF κ ∨ KF' κ) (fun κ => KI κ ∨ KI' κ) s u where
  frF κ hκ i j := by
    push Not at hκ; rw [h2.frF κ hκ.2, h1.frF κ hκ.1]
  frI κ hκ i := by
    push Not at hκ; rw [h2.frI κ hκ.2, h1.frI κ hκ.1]
  out := by rw [h2.out, h1.out]
  fresh h := h2.fresh (h1.fresh h)
  ctr := le_trans h1.ctr h2.ctr

theorem Eff.mono [Zero F] {KF KI KF' KI' : ℕ → Prop} {s t : MachineState F}
    (h : Eff KF KI s t) (hF : ∀ κ, KF κ → KF' κ) (hI : ∀ κ, KI κ → KI' κ) : Eff KF' KI' s t where
  frF κ hκ := h.frF κ (fun h' => hκ (hF κ h'))
  frI κ hκ := h.frI κ (fun h' => hκ (hI κ h'))
  out := h.out
  fresh := h.fresh
  ctr := h.ctr

theorem fresh_of_host [Zero F] {s t : MachineState F}
    (hr : ∀ m, t.registers (2 * m + 1) = s.registers (2 * m + 1))
    (hi : ∀ m, t.indices (2 * m + 1) = s.indices (2 * m + 1))
    (hc : arr t KCTR 0 = arr s KCTR 0) : Fresh s → Fresh t := by
  intro h c hc' a
  rw [hc] at hc'
  rw [hr, hi]; exact h c hc' a

def setArr (s : MachineState F) (κ i v : ℕ) : MachineState F :=
  { s with indices := Function.update s.indices (iaddr κ i) v }
def setMat (s : MachineState F) (κ i j : ℕ) (v : F) : MachineState F :=
  { s with registers := Function.update s.registers (faddr κ i j) v }

@[simp] theorem arr_setArr (s : MachineState F) (κ i v κ' i' : ℕ) :
    arr (setArr s κ i v) κ' i' = if κ' = κ ∧ i' = i then v else arr s κ' i' := by
  unfold arr setArr; simp only [Function.update_apply, iaddr_inj]
@[simp] theorem mat_setArr (s : MachineState F) (κ i v κ' i' j' : ℕ) :
    mat (setArr s κ i v) κ' i' j' = mat s κ' i' j' := rfl
@[simp] theorem mat_setMat (s : MachineState F) (κ i j : ℕ) (v : F) (κ' i' j' : ℕ) :
    mat (setMat s κ i j v) κ' i' j' = if κ' = κ ∧ i' = i ∧ j' = j then v else mat s κ' i' j' := by
  unfold mat setMat; simp only [Function.update_apply, faddr_inj]
@[simp] theorem arr_setMat (s : MachineState F) (κ i j : ℕ) (v : F) (κ' i' : ℕ) :
    arr (setMat s κ i j v) κ' i' = arr s κ' i' := rfl
@[simp] theorem setArr_outputs (s : MachineState F) (κ i v : ℕ) : (setArr s κ i v).outputs = s.outputs := rfl
@[simp] theorem setMat_outputs (s : MachineState F) (κ i j : ℕ) (v : F) : (setMat s κ i j v).outputs = s.outputs := rfl
@[simp] theorem setArr_cost (s : MachineState F) (κ i v : ℕ) : (setArr s κ i v).cost = s.cost := rfl
@[simp] theorem setMat_cost (s : MachineState F) (κ i j : ℕ) (v : F) : (setMat s κ i j v).cost = s.cost := rfl

theorem Eff.setArr [Zero F] (s : MachineState F) (κ i v : ℕ) (hκ : κ ≠ KCTR) :
    Eff (fun _ => False) (· = κ) s (setArr s κ i v) where
  frF _ _ _ _ := rfl
  frI κ' h i' := by simp only [arr_setArr]; rw [if_neg (by tauto)]
  out := rfl
  fresh := fresh_of_host (fun _ => rfl)
    (fun m => Function.update_of_ne (iaddr_ne_odd _ _ _).symm _ _)
    (by simp only [arr_setArr]; rw [if_neg (by tauto)])
  ctr := by simp only [arr_setArr]; rw [if_neg (by tauto)]

theorem Eff.setMat [Zero F] (s : MachineState F) (κ i j : ℕ) (v : F) :
    Eff (· = κ) (fun _ => False) s (setMat s κ i j v) where
  frF κ' h i' j' := by simp only [mat_setMat]; rw [if_neg (by tauto)]
  frI _ _ _ := rfl
  out := rfl
  fresh := fresh_of_host
    (fun m => Function.update_of_ne (faddr_ne_odd _ _ _ _).symm _ _)
    (fun _ => rfl) rfl
  ctr := le_rfl
end

section
variable {F : Type*}
def charge (s : MachineState F) (a t : ℕ) : MachineState F :=
  { s with arithmetic := s.arithmetic + a, tests := s.tests + t }
@[simp] theorem mat_charge (s : MachineState F) (a t κ i j : ℕ) : mat (charge s a t) κ i j = mat s κ i j := rfl
@[simp] theorem arr_charge (s : MachineState F) (a t κ i : ℕ) : arr (charge s a t) κ i = arr s κ i := rfl
@[simp] theorem charge_outputs (s : MachineState F) (a t : ℕ) : (charge s a t).outputs = s.outputs := rfl
@[simp] theorem charge_cost (s : MachineState F) (a t : ℕ) : (charge s a t).cost = s.cost + a + t := by
  simp only [charge, MachineState.cost]; omega
@[simp] theorem charge_indices (s : MachineState F) (a t : ℕ) : (charge s a t).indices = s.indices := rfl
@[simp] theorem setArr_indices_eval (s : MachineState F) (κ i v : ℕ) :
    (setArr s κ i v).indices = Function.update s.indices (iaddr κ i) v := rfl
@[simp] theorem setMat_indices (s : MachineState F) (κ i j : ℕ) (v : F) :
    (setMat s κ i j v).indices = s.indices := rfl
theorem Eff.charge [Zero F] (s : MachineState F) (a t : ℕ) :
    Eff (fun _ => False) (fun _ => False) s (charge s a t) :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl, rfl, id, le_rfl⟩
end

section
variable {F : Type*} [Field F] [DecidableEq F] {n : ℕ} {inp : List F}

theorem runs_setI (κ i a : IndexExpr) (s : MachineState F) :
    Runs n inp (.setIndex (IE.ia κ i) a) s
      (setArr s (κ.eval n s.indices) (i.eval n s.indices) (a.eval n s.indices)) := by
  have := Runs.setIndex (n := n) (inp := inp) (IE.ia κ i) a s
  simp only [IE.eval_ia] at this; exact this

theorem runs_const (κ i j : IndexExpr) (v : F) (s : MachineState F) :
    Runs n inp (.constant (IE.fa κ i j) v) s
      (setMat s (κ.eval n s.indices) (i.eval n s.indices) (j.eval n s.indices) v) := by
  have := Runs.constant (n := n) (inp := inp) (IE.fa κ i j) v s
  simp only [IE.eval_fa] at this; exact this

theorem runs_input (κ i j a : IndexExpr) (s : MachineState F) :
    Runs n inp (.input (IE.fa κ i j) a) s
      (setMat s (κ.eval n s.indices) (i.eval n s.indices) (j.eval n s.indices)
        (inp.getD (a.eval n s.indices) 0)) := by
  have := Runs.input (n := n) (inp := inp) (IE.fa κ i j) a s
  simp only [IE.eval_fa] at this; exact this

theorem runs_copy (κ i j κ' i' j' : IndexExpr) (s : MachineState F) :
    Runs n inp (.copy (IE.fa κ i j) (IE.fa κ' i' j')) s
      (setMat s (κ.eval n s.indices) (i.eval n s.indices) (j.eval n s.indices)
        (mat s (κ'.eval n s.indices) (i'.eval n s.indices) (j'.eval n s.indices))) := by
  have := Runs.copy (n := n) (inp := inp) (IE.fa κ i j) (IE.fa κ' i' j') s
  simp only [IE.eval_fa] at this; exact this

theorem runs_add (κ i j κa ia ja κb ib jb : IndexExpr) (s : MachineState F) :
    Runs n inp (.add (IE.fa κ i j) (IE.fa κa ia ja) (IE.fa κb ib jb)) s
      (charge (setMat s (κ.eval n s.indices) (i.eval n s.indices) (j.eval n s.indices)
        (mat s (κa.eval n s.indices) (ia.eval n s.indices) (ja.eval n s.indices) +
         mat s (κb.eval n s.indices) (ib.eval n s.indices) (jb.eval n s.indices))) 1 0) := by
  have := Runs.add (n := n) (inp := inp) (IE.fa κ i j) (IE.fa κa ia ja) (IE.fa κb ib jb) s
  simp only [IE.eval_fa] at this; exact this

theorem runs_sub (κ i j κa ia ja κb ib jb : IndexExpr) (s : MachineState F) :
    Runs n inp (.sub (IE.fa κ i j) (IE.fa κa ia ja) (IE.fa κb ib jb)) s
      (charge (setMat s (κ.eval n s.indices) (i.eval n s.indices) (j.eval n s.indices)
        (mat s (κa.eval n s.indices) (ia.eval n s.indices) (ja.eval n s.indices) -
         mat s (κb.eval n s.indices) (ib.eval n s.indices) (jb.eval n s.indices))) 1 0) := by
  have := Runs.sub (n := n) (inp := inp) (IE.fa κ i j) (IE.fa κa ia ja) (IE.fa κb ib jb) s
  simp only [IE.eval_fa] at this; exact this

theorem runs_mul (κ i j κa ia ja κb ib jb : IndexExpr) (s : MachineState F) :
    Runs n inp (.mul (IE.fa κ i j) (IE.fa κa ia ja) (IE.fa κb ib jb)) s
      (charge (setMat s (κ.eval n s.indices) (i.eval n s.indices) (j.eval n s.indices)
        (mat s (κa.eval n s.indices) (ia.eval n s.indices) (ja.eval n s.indices) *
         mat s (κb.eval n s.indices) (ib.eval n s.indices) (jb.eval n s.indices))) 1 0) := by
  have := Runs.mul (n := n) (inp := inp) (IE.fa κ i j) (IE.fa κa ia ja) (IE.fa κb ib jb) s
  simp only [IE.eval_fa] at this; exact this

theorem runs_inverse (κ i j κa ia ja : IndexExpr) (s : MachineState F)
    (h : mat s (κa.eval n s.indices) (ia.eval n s.indices) (ja.eval n s.indices) ≠ 0) :
    Runs n inp (.inverse (IE.fa κ i j) (IE.fa κa ia ja)) s
      (charge (setMat s (κ.eval n s.indices) (i.eval n s.indices) (j.eval n s.indices)
        (mat s (κa.eval n s.indices) (ia.eval n s.indices) (ja.eval n s.indices))⁻¹) 1 1) := by
  have := Runs.inverse (n := n) (inp := inp) (IE.fa κ i j) (IE.fa κa ia ja) s
    (by simp only [IE.eval_fa]; exact h)
  simp only [IE.eval_fa] at this; exact this

theorem runs_zeroTest (κ i κa ia ja : IndexExpr) (s : MachineState F) :
    Runs n inp (.zeroTest (IE.ia κ i) (IE.fa κa ia ja)) s
      (charge (setArr s (κ.eval n s.indices) (i.eval n s.indices)
        (if mat s (κa.eval n s.indices) (ia.eval n s.indices) (ja.eval n s.indices) = 0 then 1 else 0)) 0 1) := by
  have := Runs.zeroTest (n := n) (inp := inp) (IE.ia κ i) (IE.fa κa ia ja) s
  simp only [IE.eval_fa, IE.eval_ia] at this; exact this

theorem runs_output (κ i j : IndexExpr) (s : MachineState F) :
    Runs n inp (.output (IE.fa κ i j)) s
      { s with outputs := s.outputs ++ [mat s (κ.eval n s.indices) (i.eval n s.indices) (j.eval n s.indices)] } := by
  have := Runs.output (n := n) (inp := inp) (IE.fa κ i j) s
  simp only [IE.eval_fa] at this; exact this

def forLoop (w : ℕ) (len : IndexExpr) (body : AlgebraicProgram F) : AlgebraicProgram F :=
  .sequence (.setIndex (IE.ia (.literal w) (.literal 1)) len)
   (.sequence (.setIndex (IE.ia (.literal w) (.literal 0)) (.literal 0))
    (.loop (.less (IE.ri (.literal w) (.literal 0)) (IE.ri (.literal w) (.literal 1)))
      (.sequence body (.setIndex (IE.ia (.literal w) (.literal 0))
        (.add (IE.ri (.literal w) (.literal 0)) (.literal 1))))))

theorem forLoop_spec (w : ℕ) (len : IndexExpr) (body : AlgebraicProgram F) (s : MachineState F)
    (Inv : ℕ → MachineState F → Prop)
    (h0 : Inv 0 (setArr (setArr s w 1 (len.eval n s.indices)) w 0 0))
    (hstep : ∀ k < len.eval n s.indices, ∀ u, Inv k u → arr u w 0 = k →
      arr u w 1 = len.eval n s.indices →
      ∃ v, Runs n inp body u v ∧ arr v w 0 = k ∧ arr v w 1 = len.eval n s.indices ∧
        Inv (k+1) (setArr v w 0 (k+1))) :
    ∃ t, Runs n inp (forLoop w len body) s t ∧ Inv (len.eval n s.indices) t := by
  set L := len.eval n s.indices with hL
  have hr1 := runs_setI (n := n) (inp := inp) (.literal w) (.literal 1) len s
  set s1 := setArr s w 1 L
  have hr2 := runs_setI (n := n) (inp := inp) (.literal w) (.literal 0) (.literal 0) s1
  set s2 := setArr s1 w 0 0
  have key := Runs.loop_of (n := n) (inp := inp)
    (c := .less (IE.ri (.literal w) (.literal 0)) (IE.ri (.literal w) (.literal 1)))
    (a := .sequence body (.setIndex (IE.ia (.literal w) (.literal 0))
        (.add (IE.ri (.literal w) (.literal 0)) (.literal 1))))
    (fun u => ∃ k ≤ L, Inv k u ∧ arr u w 0 = k ∧ arr u w 1 = L) (fun u => L - arr u w 0)
    (by
      rintro u ⟨k, hk, hI, hk0, hk1⟩ hc
      have hkL : k < L := by
        simp only [IndexExpr.eval, IE.eval_ri] at hc
        unfold arr at hk0 hk1
        rw [hk0, hk1] at hc; by_contra h; simp [h] at hc
      obtain ⟨v, hv, hv0, hv1, hI'⟩ := hstep k hkL u hI hk0 hk1
      refine ⟨setArr v w 0 (k+1), Runs.seq hv ?_, ⟨k+1, hkL, hI', by simp, by simp [hv1]⟩, ?_⟩
      · have := runs_setI (n := n) (inp := inp) (.literal w) (.literal 0)
          (.add (IE.ri (.literal w) (.literal 0)) (.literal 1)) v
        simp only [IndexExpr.eval, IE.eval_ri] at this
        unfold arr at hv0; rw [hv0] at this; exact this
      · simp; omega)
    s2 ⟨0, Nat.zero_le _, h0, by simp [s2], by simp [s2, s1]⟩
  obtain ⟨t, ht, ⟨k, hk, hI, hk0, hk1⟩, hc⟩ := key
  have hkL : k = L := by
    simp only [IndexExpr.eval, IE.eval_ri] at hc
    unfold arr at hk0 hk1
    rw [hk0, hk1] at hc; by_contra h; have : k < L := by omega
    simp [this] at hc
  subst hkL
  exact ⟨t, Runs.seq hr1 (Runs.seq hr2 ht), hI⟩

end

end OPS
end

section
set_option autoImplicit false
open Finset
namespace OPS
open OddPermSum.Evaluation

section
variable {F : Type*}

def AgreeI (K : ℕ → Prop) (r r' : ℕ → ℕ) : Prop :=
  ∀ a, (∀ κ i, K κ → a ≠ iaddr κ i) → r a = r' a
def AgreeR (K : ℕ → Prop) (r r' : ℕ → F) : Prop :=
  ∀ a, (∀ κ i j, K κ → a ≠ faddr κ i j) → r a = r' a

theorem AgreeI.refl (K : ℕ → Prop) (r : ℕ → ℕ) : AgreeI K r r := fun _ _ => rfl
theorem AgreeR.refl (K : ℕ → Prop) (r : ℕ → F) : AgreeR K r r := fun _ _ => rfl

theorem AgreeI.trans {K K' : ℕ → Prop} {r r' r'' : ℕ → ℕ} (h : AgreeI K r r') (h' : AgreeI K' r' r'')
    (hK : ∀ κ, K κ → K' κ) : AgreeI K' r r'' :=
  fun a ha => (h a (fun κ i hκ => ha κ i (hK κ hκ))).trans (h' a ha)

theorem AgreeI.trans' {K K' : ℕ → Prop} {r r' r'' : ℕ → ℕ} (h : AgreeI K r r') (h' : AgreeI K' r' r'')
    (hK : ∀ κ, K' κ → K κ) : AgreeI K r r'' :=
  fun a ha => (h a ha).trans (h' a (fun κ i hκ => ha κ i (hK κ hκ)))

theorem AgreeR.trans {K K' : ℕ → Prop} {r r' r'' : ℕ → F} (h : AgreeR K r r') (h' : AgreeR K' r' r'')
    (hK : ∀ κ, K κ → K' κ) : AgreeR K' r r'' :=
  fun a ha => (h a (fun κ i j hκ => ha κ i j (hK κ hκ))).trans (h' a ha)

theorem AgreeI.symm {K : ℕ → Prop} {r r' : ℕ → ℕ} (h : AgreeI K r r') : AgreeI K r' r :=
  fun a ha => (h a ha).symm
theorem AgreeR.symm {K : ℕ → Prop} {r r' : ℕ → F} (h : AgreeR K r r') : AgreeR K r' r :=
  fun a ha => (h a ha).symm

theorem AgreeI.mono {K K' : ℕ → Prop} {r r' : ℕ → ℕ} (h : AgreeI K r r') (hK : ∀ κ, K κ → K' κ) :
    AgreeI K' r r' := fun a ha => h a (fun κ i hκ => ha κ i (hK κ hκ))
theorem AgreeR.mono {K K' : ℕ → Prop} {r r' : ℕ → F} (h : AgreeR K r r') (hK : ∀ κ, K κ → K' κ) :
    AgreeR K' r r' := fun a ha => h a (fun κ i j hκ => ha κ i j (hK κ hκ))

theorem AgreeI.arr {K : ℕ → Prop} {s t : MachineState F} (h : AgreeI K t.indices s.indices)
    (κ : ℕ) (hκ : ¬ K κ) (i : ℕ) : arr t κ i = arr s κ i :=
  h _ (fun κ' i' hκ' heq => by
    rw [iaddr_inj] at heq; obtain ⟨rfl, rfl⟩ := heq; exact hκ hκ')

theorem AgreeR.mat {K : ℕ → Prop} {s t : MachineState F} (h : AgreeR K t.registers s.registers)
    (κ : ℕ) (hκ : ¬ K κ) (i j : ℕ) : mat t κ i j = mat s κ i j :=
  h _ (fun κ' i' j' hκ' heq => by
    rw [faddr_inj] at heq; obtain ⟨rfl, rfl, rfl⟩ := heq; exact hκ hκ')

theorem AgreeI.odd {K : ℕ → Prop} {r r' : ℕ → ℕ} (h : AgreeI K r r') (m : ℕ) :
    r (2*m+1) = r' (2*m+1) := h _ (fun κ i _ heq => iaddr_ne_odd κ i m heq.symm)
theorem AgreeR.odd {K : ℕ → Prop} {r r' : ℕ → F} (h : AgreeR K r r') (m : ℕ) :
    r (2*m+1) = r' (2*m+1) := h _ (fun κ i j _ heq => faddr_ne_odd κ i j m heq.symm)

theorem Eff.of_agree [Zero F] {KF KI : ℕ → Prop} {s t : MachineState F}
    (hR : AgreeR KF t.registers s.registers) (hI : AgreeI KI t.indices s.indices)
    (hout : t.outputs = s.outputs) (hctr : ¬ KI KCTR) : Eff KF KI s t where
  frF κ hκ i j := hR.mat κ hκ i j
  frI κ hκ i := hI.arr κ hκ i
  out := hout
  fresh := fresh_of_host (fun m => hR.odd m) (fun m => hI.odd m) (hI.arr KCTR hctr 0)
  ctr := le_of_eq (hI.arr KCTR hctr 0).symm

theorem agreeI_setArr (s : MachineState F) (κ i v : ℕ) (K : ℕ → Prop) (hK : K κ) :
    AgreeI K (setArr s κ i v).indices s.indices := by
  intro a ha
  simp only [setArr_indices_eval]
  rw [Function.update_of_ne]
  exact fun h => ha κ i hK h

theorem agreeR_setMat (s : MachineState F) (κ i j : ℕ) (v : F) (K : ℕ → Prop) (hK : K κ) :
    AgreeR K (setMat s κ i j v).registers s.registers := by
  intro a ha
  show Function.update s.registers (faddr κ i j) v a = s.registers a
  rw [Function.update_of_ne]
  exact fun h => ha κ i j hK h
end

section
variable {F : Type*} [Field F] [DecidableEq F] {n : ℕ} {inp : List F}

theorem for2_spec (wi wj : ℕ) (a b : IndexExpr) (body : AlgebraicProgram F) (s : MachineState F)
    (κZ : ℕ) (SF SI : ℕ → Prop) (val : ℕ → ℕ → F) (c : ℕ)
    (hw : wi ≠ wj) (hSIi : ¬ SI wi) (hSIj : ¬ SI wj)
    (hB : ∀ r, AgreeI (fun κ => κ = wi ∨ κ = wj ∨ SI κ) r s.indices →
      b.eval n r = b.eval n s.indices)
    (hbody : ∀ i < a.eval n s.indices, ∀ j < b.eval n s.indices, ∀ u : MachineState F,
      AgreeR (fun κ => κ = κZ ∨ SF κ) u.registers s.registers →
      AgreeI (fun κ => κ = wi ∨ κ = wj ∨ SI κ) u.indices s.indices →
      arr u wi 0 = i → arr u wi 1 = a.eval n s.indices →
      arr u wj 0 = j → arr u wj 1 = b.eval n s.indices → u.outputs = s.outputs →
      ∃ v, Runs n inp body u v ∧ AgreeR (fun κ => κ = κZ ∨ SF κ) v.registers u.registers ∧
        (∀ i' j', mat v κZ i' j' = if i' = i ∧ j' = j then val i j else mat u κZ i' j') ∧
        AgreeI SI v.indices u.indices ∧ v.outputs = u.outputs ∧ v.cost ≤ u.cost + c) :
    ∃ t, Runs n inp (forLoop wi a (forLoop wj b body)) s t ∧
      (∀ i j, mat t κZ i j = if i < a.eval n s.indices ∧ j < b.eval n s.indices then val i j
        else mat s κZ i j) ∧
      AgreeR (fun κ => κ = κZ ∨ SF κ) t.registers s.registers ∧
      AgreeI (fun κ => κ = wi ∨ κ = wj ∨ SI κ) t.indices s.indices ∧
      t.outputs = s.outputs ∧
      t.cost ≤ s.cost + a.eval n s.indices * b.eval n s.indices * c := by
  set A := a.eval n s.indices
  set B := b.eval n s.indices
  set KI : ℕ → Prop := fun κ => κ = wi ∨ κ = wj ∨ SI κ
  set KF : ℕ → Prop := fun κ => κ = κZ ∨ SF κ
  let Inv : ℕ → MachineState F → Prop := fun k u => AgreeR KF u.registers s.registers ∧
      AgreeI KI u.indices s.indices ∧ arr u wi 1 = A ∧
      (∀ i j, mat u κZ i j = if i < k ∧ j < B then val i j else mat s κZ i j) ∧
      u.outputs = s.outputs ∧ u.cost ≤ s.cost + k * B * c
  have hinit : Inv 0 (setArr (setArr s wi 1 A) wi 0 0) := by
    refine ⟨AgreeR.refl _ _, ?_, by simp [arr_setArr], ?_, rfl, by simp⟩
    · exact (agreeI_setArr _ _ _ _ KI (Or.inl rfl)).trans (agreeI_setArr _ _ _ _ KI (Or.inl rfl)) (fun _ h => h)
    · intro i j; simp
  have hstep : ∀ k < A, ∀ u, Inv k u → arr u wi 0 = k → arr u wi 1 = A →
      ∃ v, Runs n inp (forLoop wj b body) u v ∧ arr v wi 0 = k ∧ arr v wi 1 = A ∧
        Inv (k+1) (setArr v wi 0 (k+1)) := by
    intro k hk u ⟨hR, hI, hA1, hZ, hout, hcost⟩ hk0 _
    have hBu : b.eval n u.indices = B := hB _ hI
    obtain ⟨v, hv, hvR, hvI, hvA1, hvZ, hvout, hvcost, hv0⟩ : ∃ v, Runs n inp (forLoop wj b body) u v ∧
        AgreeR KF v.registers s.registers ∧ AgreeI KI v.indices s.indices ∧ arr v wi 1 = A ∧
        (∀ i j, mat v κZ i j = if i < k + 1 ∧ j < B then val i j else mat s κZ i j) ∧
        v.outputs = s.outputs ∧ v.cost ≤ s.cost + (k+1) * B * c ∧ arr v wi 0 = k := by
      let Inv2 : ℕ → MachineState F → Prop := fun l x => AgreeR KF x.registers s.registers ∧
          AgreeI KI x.indices s.indices ∧ arr x wi 0 = k ∧ arr x wi 1 = A ∧
          (∀ i j, mat x κZ i j = if i < k ∨ (i = k ∧ j < l) then (if j < B then val i j else mat s κZ i j)
            else mat s κZ i j) ∧
          x.outputs = s.outputs ∧ x.cost ≤ s.cost + k * B * c + l * c
      suffices h0 : Inv2 0 (setArr (setArr u wj 1 (b.eval n u.indices)) wj 0 0) ∧
        ∀ l < b.eval n u.indices, ∀ x, Inv2 l x → arr x wj 0 = l → arr x wj 1 = b.eval n u.indices →
          ∃ y, Runs n inp body x y ∧ arr y wj 0 = l ∧ arr y wj 1 = b.eval n u.indices ∧
            Inv2 (l+1) (setArr y wj 0 (l+1)) by
        obtain ⟨v, hv, hInv⟩ := forLoop_spec wj b body u Inv2 h0.1 h0.2
        rw [hBu] at hInv
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hInv
        refine ⟨v, hv, h1, h2, h4, ?_, h6, ?_, h3⟩
        · intro i j; rw [h5 i j]
          by_cases hi : i < k
          · simp [hi, show i < k + 1 by omega]
          · by_cases hik : i = k
            · subst hik; by_cases hj : j < B <;> simp [hj]
            · simp [hi, hik, show ¬ i < k + 1 by omega]
        · calc v.cost ≤ s.cost + k * B * c + B * c := h7
            _ = s.cost + (k+1) * B * c := by ring
      refine ⟨?_, ?_⟩
      · refine ⟨hR, ?_, ?_, ?_, ?_, hout, by simpa using hcost⟩
        · exact (agreeI_setArr _ _ _ _ KI (Or.inr (Or.inl rfl))).trans
            ((agreeI_setArr _ _ _ _ KI (Or.inr (Or.inl rfl))).trans hI (fun _ h => h)) (fun _ h => h)
        · simp [arr_setArr, hw, hk0]
        · simp [arr_setArr, hw, hA1]
        · intro i j; simp only [mat_setArr]; rw [hZ i j]
          by_cases hi : i < k
          · simp [hi]
          · simp [hi]
      · intro l hl x ⟨hxR, hxI, hx0, hx1, hxZ, hxout, hxcost⟩ hl0 hl1
        rw [hBu] at hl hl1
        obtain ⟨y, hy, hyR, hyZ, hyI, hyout, hycost⟩ := hbody k hk l hl x hxR hxI hx0 hx1 hl0 hl1 hxout
        refine ⟨y, hy, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
        · rw [hyI.arr wj hSIj, hl0]
        · rw [hyI.arr wj hSIj, hl1, hBu]
        · exact hyR.trans hxR (fun _ h => h)
        · exact (agreeI_setArr _ _ _ _ KI (Or.inr (Or.inl rfl))).trans
            (hyI.trans hxI (fun κ h => Or.inr (Or.inr h))) (fun _ h => h)
        · simp [arr_setArr, hw, hyI.arr wi hSIi, hx0]
        · simp [arr_setArr, hw, hyI.arr wi hSIi, hx1]
        · intro i j; simp only [mat_setArr]; rw [hyZ i j]
          by_cases hij : i = k ∧ j = l
          · obtain ⟨rfl, rfl⟩ := hij; simp [hl]
          · rw [if_neg hij, hxZ i j]
            by_cases hi : i < k
            · simp [hi]
            · by_cases hik : i = k
              · subst hik
                have : j ≠ l := fun h => hij ⟨rfl, h⟩
                by_cases hj : j < l
                · simp [hj, show j < l + 1 by omega]
                · simp [hj, show ¬ j < l + 1 by omega]
              · simp [hi, hik]
        · simp [hyout, hxout]
        · simp only [setArr_cost]; calc y.cost ≤ x.cost + c := hycost
            _ ≤ s.cost + k * B * c + l * c + c := by omega
            _ = s.cost + k * B * c + (l+1) * c := by ring
    refine ⟨v, hv, hv0, hvA1, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · exact hvR
    · exact (agreeI_setArr _ _ _ _ KI (Or.inl rfl)).trans hvI (fun _ h => h)
    · simp [arr_setArr, hvA1]
    · intro i j; simp only [mat_setArr]; exact hvZ i j
    · simpa using hvout
    · simpa using hvcost
  obtain ⟨t, ht, h1, h2, h3, h4, h5, h6⟩ := forLoop_spec wi a _ s Inv hinit hstep
  exact ⟨t, ht, h4, h1, h2, h5, h6⟩

theorem for1_gen (w : ℕ) (a : IndexExpr) (body : AlgebraicProgram F) (s : MachineState F)
    (Inv : ℕ → MachineState F → Prop)
    (hstable : ∀ k u x v, Inv k u → Inv k (setArr u w x v))
    (h0 : Inv 0 s)
    (hbody : ∀ k < a.eval n s.indices, ∀ u, Inv k u → arr u w 0 = k →
      arr u w 1 = a.eval n s.indices →
      ∃ v, Runs n inp body u v ∧ Inv (k+1) v ∧ arr v w 0 = k ∧ arr v w 1 = a.eval n s.indices) :
    ∃ t, Runs n inp (forLoop w a body) s t ∧ Inv (a.eval n s.indices) t := by
  refine forLoop_spec w a body s Inv (hstable _ _ _ _ (hstable _ _ _ _ h0)) ?_
  intro k hk u hu h0' h1'
  obtain ⟨v, hv, hI, hv0, hv1⟩ := hbody k hk u hu h0' h1'
  exact ⟨v, hv, hv0, hv1, hstable _ _ _ _ hI⟩

theorem for2_gen (wi wj : ℕ) (a b : IndexExpr) (body : AlgebraicProgram F) (s : MachineState F)
    (Inv : ℕ → ℕ → MachineState F → Prop) (hw : wi ≠ wj)
    (hstable : ∀ i j u κ x v, (κ = wi ∨ κ = wj) → Inv i j u → Inv i j (setArr u κ x v))
    (h0 : Inv 0 0 s)
    (hB : ∀ i u, Inv i 0 u → b.eval n u.indices = b.eval n s.indices)
    (hrow : ∀ i < a.eval n s.indices, ∀ u, Inv i (b.eval n s.indices) u → Inv (i+1) 0 u)
    (hbody : ∀ i < a.eval n s.indices, ∀ j < b.eval n s.indices, ∀ u, Inv i j u →
      arr u wi 0 = i → arr u wi 1 = a.eval n s.indices →
      arr u wj 0 = j → arr u wj 1 = b.eval n s.indices →
      ∃ v, Runs n inp body u v ∧ Inv i (j+1) v ∧ arr v wi 0 = i ∧ arr v wi 1 = a.eval n s.indices ∧
        arr v wj 0 = j ∧ arr v wj 1 = b.eval n s.indices) :
    ∃ t, Runs n inp (forLoop wi a (forLoop wj b body)) s t ∧ Inv (a.eval n s.indices) 0 t := by
  set A := a.eval n s.indices
  set B := b.eval n s.indices
  refine for1_gen wi a _ s (fun i u => Inv i 0 u) (fun k u x v h => hstable _ _ _ _ _ _ (Or.inl rfl) h)
    h0 ?_
  intro i hi u hu hu0 hu1
  have hBu := hB i u hu
  obtain ⟨v, hv, hI⟩ := for1_gen wj b body u
    (fun j x => Inv i j x ∧ arr x wi 0 = i ∧ arr x wi 1 = A)
    (fun k x y z h => ⟨hstable _ _ _ _ _ _ (Or.inr rfl) h.1, by simp [hw, h.2.1], by simp [hw, h.2.2]⟩)
    ⟨hu, hu0, hu1⟩ (by
      intro j hj x ⟨hx, hx0, hx1⟩ hxj0 hxj1
      rw [hBu] at hj hxj1
      obtain ⟨y, hy, hyI, hy0, hy1, hyj0, hyj1⟩ := hbody i hi j hj x hx hx0 hx1 hxj0 hxj1
      exact ⟨y, hy, ⟨hyI, hy0, hy1⟩, hyj0, hyj1.trans hBu.symm⟩)
  rw [hBu] at hI
  exact ⟨v, hv, hrow i hi v hI.1, hI.2.1, hI.2.2⟩
end
end OPS
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Finset
namespace OPS
open OddPermSum.Evaluation

namespace MK

def cE : IndexExpr := IE.ri (.literal KCTR) (.literal 0)
def dimE : IndexExpr := IE.ri (.literal KDIM) (.literal 0)
def octE : IndexExpr := IE.ri (.literal KOCT) (.literal 0)
def oA (x : IndexExpr) : IndexExpr := .add (.mul (.literal 2) (IE.pair cE x)) (.literal 1)

def relocE : IndexExpr → IndexExpr
  | .literal v => .literal v
  | .dimension => dimE
  | .read a => .read (oA (relocE a))
  | .add a b => .add (relocE a) (relocE b)
  | .sub a b => .sub (relocE a) (relocE b)
  | .mul a b => .mul (relocE a) (relocE b)
  | .div a b => .div (relocE a) (relocE b)
  | .mod a b => .mod (relocE a) (relocE b)
  | .less a b => .less (relocE a) (relocE b)
  | .equal a b => .equal (relocE a) (relocE b)

theorem eval_oA (n : ℕ) (r : ℕ → ℕ) (x : IndexExpr) :
    (oA x).eval n r = 2 * Nat.pair (r (iaddr KCTR 0)) (x.eval n r) + 1 := by
  simp [oA, cE, IndexExpr.eval]

theorem relocE_eval (n σ c : ℕ) (r rM : ℕ → ℕ) (hc : r (iaddr KCTR 0) = c)
    (hd : r (iaddr KDIM 0) = σ) (hi : ∀ a, r (2 * Nat.pair c a + 1) = rM a) :
    ∀ e : IndexExpr, (relocE e).eval n r = e.eval σ rM := by
  intro e
  induction e with
  | literal v => rfl
  | dimension => simp [relocE, dimE, hd, IndexExpr.eval]
  | read a ih => simp only [relocE, IndexExpr.eval, eval_oA, hc, ih, hi]
  | add a b iha ihb => simp only [relocE, IndexExpr.eval, iha, ihb]
  | sub a b iha ihb => simp only [relocE, IndexExpr.eval, iha, ihb]
  | mul a b iha ihb => simp only [relocE, IndexExpr.eval, iha, ihb]
  | div a b iha ihb => simp only [relocE, IndexExpr.eval, iha, ihb]
  | mod a b iha ihb => simp only [relocE, IndexExpr.eval, iha, ihb]
  | less a b iha ihb => simp only [relocE, IndexExpr.eval, iha, ihb]
  | equal a b iha ihb => simp only [relocE, IndexExpr.eval, iha, ihb]

theorem flatten_getD {F : Type*} (z : F) (k : ℕ) :
    ∀ (m : ℕ) (f : Fin m → List F), (∀ i, (f i).length = k) → ∀ p,
    (List.ofFn f).flatten.getD p z =
      if h : p < m * k then (f ⟨p / k, by
        have hk : 0 < k := by
          rcases Nat.eq_zero_or_pos k with hk | hk
          · subst hk; simp at h
          · exact hk
        exact (Nat.div_lt_iff_lt_mul hk).2 h⟩).getD (p % k) z else z := by
  intro m
  rcases Nat.eq_zero_or_pos k with hk0 | hk
  · subst hk0
    intro f hf p
    have : (List.ofFn f).flatten = [] := by
      rw [List.flatten_eq_nil_iff]
      intro l hl
      rw [List.mem_ofFn] at hl
      obtain ⟨i, rfl⟩ := hl
      exact List.eq_nil_of_length_eq_zero (hf i)
    rw [this]; simp
  induction m with
  | zero => intro f _ p; simp
  | succ m ih =>
    intro f hf p
    rw [List.ofFn_succ, List.flatten_cons]
    by_cases hp : p < k
    · rw [List.getD_append _ _ _ _ (by rw [hf]; exact hp)]
      rw [dif_pos (by nlinarith)]
      have h1 : p / k = 0 := Nat.div_eq_of_lt hp
      have h2 : p % k = p := Nat.mod_eq_of_lt hp
      congr 1
      · congr 1; ext; simp [h1]
      · exact h2.symm
    · push Not at hp
      rw [List.getD_append_right _ _ _ _ (by rw [hf]; exact hp), hf,
        ih (fun i => f i.succ) (fun i => hf _) (p - k)]
      by_cases h : p - k < m * k
      · rw [dif_pos h, dif_pos (by rw [Nat.succ_mul]; omega)]
        have e1 : p / k = (p - k) / k + 1 := by
          rw [← Nat.sub_add_cancel hp]; rw [Nat.add_div_right _ hk]; simp
        have e2 : p % k = (p - k) % k := by
          rw [← Nat.sub_add_cancel hp]; simp
        rw [e2]; congr 2; ext; simp [e1]
      · rw [dif_neg h, dif_neg (by rw [Nat.succ_mul]; omega)]

theorem matrixEncoding_getD {F : Type*} [Zero F] {σ : ℕ} (A : Matrix (Fin σ) (Fin σ) F) (p : ℕ) :
    (matrixEncoding A).getD p 0 =
      if h : p < σ * σ then A ⟨p / σ, by
        have hk : 0 < σ := by
          rcases Nat.eq_zero_or_pos σ with hk | hk
          · subst hk; simp at h
          · exact hk
        exact (Nat.div_lt_iff_lt_mul hk).2 h⟩ ⟨p % σ, Nat.mod_lt _ (by
          rcases Nat.eq_zero_or_pos σ with hk | hk
          · subst hk; simp at h
          · exact hk)⟩ else 0 := by
  unfold matrixEncoding
  rw [flatten_getD 0 σ σ _ (by simp)]
  split_ifs with h
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    rw [dif_pos (Nat.mod_lt _ (by
          rcases Nat.eq_zero_or_pos σ with hk | hk
          · subst hk; simp at h
          · exact hk))]
    rfl
  · rfl

theorem matrixEncoding_length {F : Type*} {σ : ℕ} (A : Matrix (Fin σ) (Fin σ) F) :
    (matrixEncoding A).length = σ * σ := by
  unfold matrixEncoding
  simp [List.length_flatten, List.sum_ofFn]

section
variable {F : Type*} [Field F] [DecidableEq F]

def reloc (κZ κX κY : ℕ) : AlgebraicProgram F → AlgebraicProgram F
  | .skip => .skip
  | .setIndex d a => .setIndex (oA (relocE d)) (relocE a)
  | .constant d v => .constant (oA (relocE d)) v
  | .input d a =>
      .branch (.less (relocE a) (.mul dimE dimE))
        (.copy (oA (relocE d)) (IE.fa (.literal κX) (.div (relocE a) dimE) (.mod (relocE a) dimE)))
        (.branch (.less (relocE a) (.add (.mul dimE dimE) (.mul dimE dimE)))
          (.copy (oA (relocE d)) (IE.fa (.literal κY) (.div (.sub (relocE a) (.mul dimE dimE)) dimE)
              (.mod (.sub (relocE a) (.mul dimE dimE)) dimE)))
          (.constant (oA (relocE d)) 0))
  | .copy d a => .copy (oA (relocE d)) (oA (relocE a))
  | .add d a b => .add (oA (relocE d)) (oA (relocE a)) (oA (relocE b))
  | .sub d a b => .sub (oA (relocE d)) (oA (relocE a)) (oA (relocE b))
  | .mul d a b => .mul (oA (relocE d)) (oA (relocE a)) (oA (relocE b))
  | .inverse d a => .inverse (oA (relocE d)) (oA (relocE a))
  | .zeroTest d a => .zeroTest (oA (relocE d)) (oA (relocE a))
  | .output a => .sequence (.copy (IE.fa (.literal κZ) (.div octE dimE) (.mod octE dimE)) (oA (relocE a)))
      (.setIndex (IE.ia (.literal KOCT) (.literal 0)) (.add octE (.literal 1)))
  | .sequence a b => .sequence (reloc κZ κX κY a) (reloc κZ κX κY b)
  | .branch c a b => .branch (relocE c) (reloc κZ κX κY a) (reloc κZ κX κY b)
  | .loop c a => .loop (relocE c) (reloc κZ κX κY a)

structure Rel (κZ c σ : ℕ) (hb sM h : MachineState F) : Prop where
  regs : ∀ a, h.registers (2 * Nat.pair c a + 1) = sM.registers a
  idx : ∀ a, h.indices (2 * Nat.pair c a + 1) = sM.indices a
  frR : ∀ x, (∀ a, x ≠ 2 * Nat.pair c a + 1) → (∀ i j, x ≠ faddr κZ i j) →
    h.registers x = hb.registers x
  frI : ∀ x, (∀ a, x ≠ 2 * Nat.pair c a + 1) → x ≠ iaddr KOCT 0 → h.indices x = hb.indices x
  out : h.outputs = hb.outputs
  oct : h.indices (iaddr KOCT 0) = sM.outputs.length
  obuf : ∀ q < sM.outputs.length, h.registers (faddr κZ (q / σ) (q % σ)) = sM.outputs.getD q 0
  ar : h.arithmetic = hb.arithmetic + sM.arithmetic
  te : h.tests = hb.tests + sM.tests

structure Base (κZ κX κY c σ : ℕ) (inp0 : List F) (hb : MachineState F) : Prop where
  ctr : hb.indices (iaddr KCTR 0) = c
  dim : hb.indices (iaddr KDIM 0) = σ
  hXZ : κX ≠ κZ
  hYZ : κY ≠ κZ
  input : ∀ p, inp0.getD p 0 = if p < σ * σ then hb.registers (faddr κX (p / σ) (p % σ))
      else if p < σ * σ + σ * σ then hb.registers (faddr κY ((p - σ*σ) / σ) ((p - σ*σ) % σ))
      else 0

theorem odd_inj {c a b : ℕ} : 2 * Nat.pair c a + 1 = 2 * Nat.pair c b + 1 ↔ a = b := by
  constructor
  · intro h
    have : Nat.pair c a = Nat.pair c b := by omega
    exact (Nat.pair_eq_pair.mp this).2
  · rintro rfl; rfl

section
variable {κZ κX κY c σ : ℕ} {inp0 : List F} {hb sM h : MachineState F}

theorem Rel.ctr (hR : Rel κZ c σ hb sM h) (hB : Base κZ κX κY c σ inp0 hb) :
    h.indices (iaddr KCTR 0) = c := by
  rw [hR.frI _ (fun a => iaddr_ne_odd _ _ _) (by rw [Ne, iaddr_inj]; decide), hB.ctr]

theorem Rel.dim (hR : Rel κZ c σ hb sM h) (hB : Base κZ κX κY c σ inp0 hb) :
    h.indices (iaddr KDIM 0) = σ := by
  rw [hR.frI _ (fun a => iaddr_ne_odd _ _ _) (by rw [Ne, iaddr_inj]; decide), hB.dim]

theorem Rel.evalE (hR : Rel κZ c σ hb sM h) (hB : Base κZ κX κY c σ inp0 hb) (n : ℕ)
    (e : IndexExpr) : (relocE e).eval n h.indices = e.eval σ sM.indices :=
  relocE_eval n σ c h.indices sM.indices (hR.ctr hB) (hR.dim hB) hR.idx e

theorem Rel.evalA (hR : Rel κZ c σ hb sM h) (hB : Base κZ κX κY c σ inp0 hb) (n : ℕ)
    (e : IndexExpr) : (oA (relocE e)).eval n h.indices = 2 * Nat.pair c (e.eval σ sM.indices) + 1 := by
  rw [eval_oA, hR.ctr hB, hR.evalE hB]

theorem Rel.evalDim (hR : Rel κZ c σ hb sM h) (hB : Base κZ κX κY c σ inp0 hb) (n : ℕ) :
    dimE.eval n h.indices = σ := by
  simp only [MK.dimE, IE.eval_ri, IndexExpr.eval]; exact hR.dim hB

theorem rel_setR (hR : Rel κZ c σ hb sM h) (d : ℕ) (v : F) (da dt : ℕ) :
    Rel κZ c σ hb
      { sM with registers := Function.update sM.registers d v,
                arithmetic := sM.arithmetic + da, tests := sM.tests + dt }
      { h with registers := Function.update h.registers (2 * Nat.pair c d + 1) v,
               arithmetic := h.arithmetic + da, tests := h.tests + dt } where
  regs a := by
    simp only [Function.update_apply, odd_inj]
    split_ifs
    · rfl
    · exact hR.regs a
  idx := hR.idx
  frR x hx hz := by
    simp only
    rw [Function.update_of_ne (hx d)]; exact hR.frR x hx hz
  frI := hR.frI
  out := hR.out
  oct := hR.oct
  obuf q hq := by
    simp only
    rw [Function.update_of_ne (faddr_ne_odd _ _ _ _)]; exact hR.obuf q hq
  ar := by simp only; rw [hR.ar]; ring
  te := by simp only; rw [hR.te]; ring

theorem rel_setI (hR : Rel κZ c σ hb sM h) (d : ℕ) (v : ℕ) (dt : ℕ) :
    Rel κZ c σ hb
      { sM with indices := Function.update sM.indices d v, tests := sM.tests + dt }
      { h with indices := Function.update h.indices (2 * Nat.pair c d + 1) v,
               tests := h.tests + dt } where
  regs := hR.regs
  idx a := by
    simp only [Function.update_apply, odd_inj]
    split_ifs
    · rfl
    · exact hR.idx a
  frR := hR.frR
  frI x hx ho := by
    simp only
    rw [Function.update_of_ne (hx d)]; exact hR.frI x hx ho
  out := hR.out
  oct := by
    simp only
    rw [Function.update_of_ne (iaddr_ne_odd _ _ _)]; exact hR.oct
  obuf := hR.obuf
  ar := hR.ar
  te := by simp only; rw [hR.te]; ring
end

theorem exec_copy_eq {n : ℕ} {inp : List F} (k : ℕ) (d a : IndexExpr) (h : MachineState F) :
    execute n inp (k+1) (.copy d a) h =
      some { h with registers := Function.update h.registers (d.eval n h.indices) (h.registers (a.eval n h.indices)) } := rfl

theorem exec_const_eq {n : ℕ} {inp : List F} (k : ℕ) (d : IndexExpr) (v : F) (h : MachineState F) :
    execute n inp (k+1) (.constant d v) h =
      some { h with registers := Function.update h.registers (d.eval n h.indices) v } := rfl

theorem sim (κZ κX κY c σ : ℕ) (inp0 : List F) (hb : MachineState F)
    (hB : Base κZ κX κY c σ inp0 hb) (n : ℕ) (inp : List F) :
    ∀ (f : ℕ) (p : AlgebraicProgram F) (sM sM' h : MachineState F),
      execute σ inp0 f p sM = some sM' → Rel κZ c σ hb sM h →
      ∃ h', execute n inp (3 * f) (reloc κZ κX κY p) h = some h' ∧ Rel κZ c σ hb sM' h' := by
  intro f
  induction f with
  | zero => intro p sM sM' h hex; simp [exec_zero] at hex
  | succ f ih =>
    intro p sM sM' h hex hR
    have h3 : 3 * (f+1) = (3*f+2) + 1 := by ring
    rw [h3]
    cases p with
    | skip =>
      simp only [execute, Option.some.injEq] at hex; subst hex
      exact ⟨h, rfl, hR⟩
    | setIndex d a =>
      simp only [execute, Option.some.injEq] at hex; subst hex
      refine ⟨_, rfl, ?_⟩
      beta_reduce
      rw [hR.evalA hB, hR.evalE hB]
      exact rel_setI hR _ _ 0
    | constant d v =>
      simp only [execute, Option.some.injEq] at hex; subst hex
      refine ⟨_, rfl, ?_⟩
      beta_reduce
      rw [hR.evalA hB]
      exact rel_setR hR _ _ 0 0
    | copy d a =>
      simp only [execute, Option.some.injEq] at hex; subst hex
      refine ⟨_, rfl, ?_⟩
      beta_reduce
      rw [hR.evalA hB, hR.evalA hB, hR.regs]
      exact rel_setR hR _ _ 0 0
    | add d a b =>
      simp only [execute, Option.some.injEq] at hex; subst hex
      refine ⟨_, rfl, ?_⟩
      beta_reduce
      rw [hR.evalA hB, hR.evalA hB, hR.evalA hB, hR.regs, hR.regs]
      exact rel_setR hR _ _ 1 0
    | sub d a b =>
      simp only [execute, Option.some.injEq] at hex; subst hex
      refine ⟨_, rfl, ?_⟩
      beta_reduce
      rw [hR.evalA hB, hR.evalA hB, hR.evalA hB, hR.regs, hR.regs]
      exact rel_setR hR _ _ 1 0
    | mul d a b =>
      simp only [execute, Option.some.injEq] at hex; subst hex
      refine ⟨_, rfl, ?_⟩
      beta_reduce
      rw [hR.evalA hB, hR.evalA hB, hR.evalA hB, hR.regs, hR.regs]
      exact rel_setR hR _ _ 1 0
    | inverse d a =>
      simp only [execute] at hex
      split_ifs at hex with hz
      simp only [Option.some.injEq] at hex; subst hex
      refine ⟨_, ?_, rel_setR hR (d.eval σ sM.indices) (sM.registers (a.eval σ sM.indices))⁻¹ 1 1⟩
      simp only [reloc, execute]
      beta_reduce
      rw [hR.evalA hB, hR.evalA hB, hR.regs, if_neg hz]
    | zeroTest d a =>
      simp only [execute, Option.some.injEq] at hex; subst hex
      refine ⟨_, rfl, ?_⟩
      beta_reduce
      rw [hR.evalA hB, hR.evalA hB, hR.regs]
      exact rel_setI hR _ _ 1
    | input d a =>
      simp only [execute, Option.some.injEq] at hex; subst hex
      set A := a.eval σ sM.indices with hA
      refine ⟨_, ?_, rel_setR hR (d.eval σ sM.indices) (inp0.getD A 0) 0 0⟩
      have hr : ∀ κ, κ ≠ κZ → ∀ i j, h.registers (faddr κ i j) = hb.registers (faddr κ i j) := by
        intro κ hκ i j
        exact hR.frR _ (fun _ => faddr_ne_odd _ _ _ _)
          (fun i' j' he => hκ (faddr_inj.mp he).1)
      simp only [reloc]
      rw [exec_branch]
      by_cases h1 : A < σ * σ
      · rw [if_neg (by simp [IndexExpr.eval, hR.evalE hB, hR.evalDim hB, ← hA, h1])]
        rw [show 3*f+2 = (3*f+1)+1 by ring, exec_copy_eq, hR.evalA hB]
        simp only [IE.eval_fa, IndexExpr.eval, hR.evalE hB, hR.evalDim hB, ← hA]
        rw [hr κX hB.hXZ, hB.input A, if_pos h1]; rfl
      · rw [if_pos (by simp [IndexExpr.eval, hR.evalE hB, hR.evalDim hB, ← hA, h1])]
        rw [show 3*f+2 = (3*f+1)+1 by ring, exec_branch]
        by_cases h2 : A < σ * σ + σ * σ
        · rw [if_neg (by simp [IndexExpr.eval, hR.evalE hB, hR.evalDim hB, ← hA, h2])]
          rw [show 3*f+1 = (3*f)+1 by ring, exec_copy_eq, hR.evalA hB]
          simp only [IE.eval_fa, IndexExpr.eval, hR.evalE hB, hR.evalDim hB, ← hA]
          rw [hr κY hB.hYZ, hB.input A, if_neg h1, if_pos h2]; rfl
        · rw [if_pos (by simp [IndexExpr.eval, hR.evalE hB, hR.evalDim hB, ← hA, h2])]
          rw [show 3*f+1 = (3*f)+1 by ring, exec_const_eq, hR.evalA hB]
          rw [hB.input A, if_neg h1, if_neg h2]; rfl
    | output a =>
      simp only [execute, Option.some.injEq] at hex; subst hex
      set A := a.eval σ sM.indices with hA
      set len := sM.outputs.length with hlen
      have hoct : octE.eval n h.indices = len := by
        simp only [octE, IE.eval_ri, IndexExpr.eval]; exact hR.oct
      refine ⟨{ h with
          registers := Function.update h.registers (faddr κZ (len / σ) (len % σ)) (sM.registers A),
          indices := Function.update h.indices (iaddr KOCT 0) (len + 1) }, ?_, ?_⟩
      · simp only [reloc]
        rw [exec_seq, show 3*f+2 = (3*f+1)+1 by ring, exec_copy_eq]
        simp only [IE.eval_fa, IndexExpr.eval, hoct, hR.evalDim hB]
        rw [hR.evalA hB, hR.regs, Option.bind_some]
        simp only [execute, IE.eval_ia, IndexExpr.eval]
        beta_reduce
        rw [hoct]
      · have hinj : ∀ q, q / σ = len / σ → q % σ = len % σ → q = len := by
          intro q h1 h2
          rw [← Nat.div_add_mod q σ, ← Nat.div_add_mod len σ, h1, h2]
        exact {
          regs := fun a' => by
            simp only; rw [Function.update_of_ne (faddr_ne_odd _ _ _ _).symm]; exact hR.regs a'
          idx := fun a' => by
            simp only; rw [Function.update_of_ne (iaddr_ne_odd _ _ _).symm]; exact hR.idx a'
          frR := fun x hx hz => by
            simp only; rw [Function.update_of_ne (hz _ _)]; exact hR.frR x hx hz
          frI := fun x hx ho => by
            simp only; rw [Function.update_of_ne ho]; exact hR.frI x hx ho
          out := hR.out
          oct := by simp [hlen]
          obuf := fun q hq => by
            simp only [List.length_append, List.length_singleton] at hq
            simp only
            by_cases hql : q = len
            · subst hql
              rw [Function.update_self]
              rw [List.getD_append_right _ _ _ _ le_rfl]; simp
            · rw [Function.update_of_ne (fun he => hql (hinj q (faddr_inj.mp he).2.1 (faddr_inj.mp he).2.2))]
              rw [List.getD_append _ _ _ _ (by omega)]
              exact hR.obuf q (by omega)
          ar := hR.ar
          te := hR.te }
    | sequence a b =>
      rw [exec_seq] at hex
      cases hu : execute σ inp0 f a sM with
      | none => rw [hu] at hex; simp at hex
      | some u =>
        rw [hu] at hex
        obtain ⟨h1, he1, hR1⟩ := ih a sM u h hu hR
        obtain ⟨h2, he2, hR2⟩ := ih b u sM' h1 hex hR1
        refine ⟨h2, ?_, hR2⟩
        simp only [reloc]
        rw [exec_seq, execute_mono (by omega : 3*f ≤ 3*f+2) he1]
        exact execute_mono (by omega : 3*f ≤ 3*f+2) he2
    | branch cc a b =>
      rw [exec_branch] at hex
      obtain ⟨h1, he1, hR1⟩ := ih _ sM sM' h hex hR
      refine ⟨h1, ?_, hR1⟩
      simp only [reloc]
      rw [exec_branch, hR.evalE hB]
      split_ifs at he1 ⊢ <;> exact execute_mono (by omega : 3*f ≤ 3*f+2) he1
    | loop cc a =>
      rw [exec_loop] at hex
      simp only [reloc]
      rw [exec_loop, hR.evalE hB]
      split_ifs at hex ⊢ with hc
      · simp only [Option.some.injEq] at hex; subst hex
        exact ⟨h, rfl, hR⟩
      · cases hu : execute σ inp0 f a sM with
        | none => rw [hu] at hex; simp at hex
        | some u =>
          rw [hu] at hex
          obtain ⟨h1, he1, hR1⟩ := ih a sM u h hu hR
          obtain ⟨h2, he2, hR2⟩ := ih (.loop cc a) u sM' h1 hex hR1
          refine ⟨h2, ?_, hR2⟩
          rw [execute_mono (by omega : 3*f ≤ 3*f+2) he1]
          exact execute_mono (by omega : 3*f ≤ 3*f+2) he2

end

section
variable {F : Type*} [Field F]

def init0 : MachineState F :=
  { indices := fun _ => 0, registers := fun _ => 0, outputs := [], arithmetic := 0, tests := 0 }

theorem run_eq [inst : DecidableEq F] (p : AlgebraicProgram F) (σ : ℕ) (i : List F) (fuel : ℕ) :
    run p σ i fuel = execute σ i fuel p init0 := by
  obtain rfl : inst = Classical.decEq F := Subsingleton.elim _ _
  rfl

theorem run_det {p : AlgebraicProgram F} {σ : ℕ} {i : List F} {f1 f2 : ℕ} {a b : MachineState F}
    (h1 : run p σ i f1 = some a) (h2 : run p σ i f2 = some b) : a = b := by
  classical
  rw [run_eq] at h1 h2
  have e1 := execute_mono (le_max_left f1 f2) h1
  have e2 := execute_mono (le_max_right f1 f2) h2
  rw [e1] at e2; exact Option.some.inj e2
end

end MK

section
variable {F : Type*} [Field F]

open Classical in

noncomputable def mrunCost (M : AlgebraicProgram F) (σ : ℕ) (A B : Matrix (Fin σ) (Fin σ) F) : ℕ :=
  if h : ∃ fuel s, run M σ (matrixEncoding A ++ matrixEncoding B) fuel = some s then
    (Classical.choose (Classical.choose_spec h)).cost
  else 0

def toMat (σ : ℕ) (X : ℕ → ℕ → F) : Matrix (Fin σ) (Fin σ) F := fun i j => X i j

theorem mrunCost_le {M : AlgebraicProgram F} {ω C : ℝ} {n₀ : ℕ} (hM : MultipliesWithin M ω C n₀)
    (σ : ℕ) (hσ : max 1 n₀ ≤ σ) (A B : Matrix (Fin σ) (Fin σ) F) :
    (mrunCost M σ A B : ℝ) ≤ C * (σ : ℝ) ^ ω := by
  obtain ⟨_, hall⟩ := hM
  obtain ⟨fuel, s, hrun, _, hcost⟩ := hall σ A B
  have hex : ∃ fuel s, run M σ (matrixEncoding A ++ matrixEncoding B) fuel = some s := ⟨fuel, s, hrun⟩
  unfold mrunCost
  rw [dif_pos hex]
  have hspec := Classical.choose_spec (Classical.choose_spec hex)
  rw [MK.run_det hspec hrun]
  exact hcost hσ

variable [DecidableEq F]

noncomputable def mcall (M : AlgebraicProgram F) (w κZ κX κY : ℕ) (σe : IndexExpr) :
    AlgebraicProgram F :=
  .sequence (.setIndex (IE.ia (.literal KDIM) (.literal 0)) σe)
   (.sequence (.setIndex (IE.ia (.literal KOCT) (.literal 0)) (.literal 0))
    (.sequence (MK.reloc κZ κX κY M)
      (.setIndex (IE.ia (.literal KCTR) (.literal 0))
        (.add (IE.ri (.literal KCTR) (.literal 0)) (.literal 1)))))

theorem mcall_spec (M : AlgebraicProgram F)
    (hM : ∀ σ (A B : Matrix (Fin σ) (Fin σ) F), ∃ fuel s,
      run M σ (matrixEncoding A ++ matrixEncoding B) fuel = some s ∧ s.outputs = matrixEncoding (A * B))
    (w κZ κX κY : ℕ) (σe : IndexExpr) {n : ℕ} {inp : List F} (s : MachineState F)
    (hw : w ≥ 4) (hZ : κZ ≠ κX ∧ κZ ≠ κY) (hZb : κZ ≠ KBUF ∧ κZ ≠ KOBUF)
    (hXb : κX ≠ KBUF ∧ κX ≠ KOBUF) (hYb : κY ≠ KBUF ∧ κY ≠ KOBUF)
    (hfresh : Fresh s) :
    let σ := σe.eval n s.indices
    ∃ t, Runs n inp (mcall M w κZ κX κY σe) s t ∧
      (∀ i < σ, ∀ j < σ, mat t κZ i j = ∑ k ∈ range σ, mat s κX i k * mat s κY k j) ∧
      Eff (fun κ => κ = κZ ∨ κ = KBUF ∨ κ = KOBUF)
        (fun κ => κ = w ∨ κ = w+1 ∨ κ = w+2 ∨ κ = w+3 ∨ κ = KCTR ∨ κ = KDIM ∨ κ = KOCT) s t ∧
      t.cost = s.cost + mrunCost M σ (toMat σ (mat s κX)) (toMat σ (mat s κY)) := by
  intro σ
  set c := arr s KCTR 0 with hc
  set A := toMat σ (mat s κX) with hA
  set B := toMat σ (mat s κY) with hB
  set inp0 := matrixEncoding A ++ matrixEncoding B with hinp0
  have r1 : Runs n inp (.setIndex (IE.ia (.literal KDIM) (.literal 0)) σe) s (setArr s KDIM 0 σ) :=
    runs_setI _ _ _ s
  set s1 := setArr s KDIM 0 σ with hs1
  have r2 : Runs n inp (.setIndex (IE.ia (.literal KOCT) (.literal 0)) (.literal 0)) s1
      (setArr s1 KOCT 0 0) := runs_setI _ _ _ s1
  set s2 := setArr s1 KOCT 0 0 with hs2
  obtain ⟨fuel, sM', hrun, hout⟩ := hM σ A B
  have hex : execute σ inp0 fuel M MK.init0 = some sM' := by rw [← MK.run_eq]; exact hrun
  have hlenA := MK.matrixEncoding_length A
  have hbase : MK.Base κZ κX κY c σ inp0 s2 := {
    ctr := by show arr s2 KCTR 0 = c; simp [s2, s1, c, KCTR, KDIM, KOCT]
    dim := by show arr s2 KDIM 0 = σ; simp [s2, s1, KDIM, KOCT]
    hXZ := hZ.1.symm
    hYZ := hZ.2.symm
    input := fun p => by
      have e2 : s2.registers = s.registers := rfl
      rw [e2]
      by_cases h1 : p < σ * σ
      · rw [if_pos h1, hinp0, List.getD_append _ _ _ _ (by rw [hlenA]; exact h1),
          MK.matrixEncoding_getD, dif_pos h1]; rfl
      · rw [if_neg h1, hinp0, List.getD_append_right _ _ _ _ (by rw [hlenA]; omega), hlenA,
          MK.matrixEncoding_getD]
        by_cases h2 : p < σ * σ + σ * σ
        · rw [if_pos h2, dif_pos (by omega)]; rfl
        · rw [if_neg h2, dif_neg (by omega)] }
  have hodd_s2 : ∀ m, s2.indices (2 * m + 1) = s.indices (2 * m + 1) := by
    intro m
    simp only [s2, s1, setArr_indices_eval]
    rw [Function.update_of_ne (iaddr_ne_odd _ _ _).symm, Function.update_of_ne (iaddr_ne_odd _ _ _).symm]
  have hrel0 : MK.Rel κZ c σ s2 MK.init0 s2 := {
    regs := fun a => (hfresh c le_rfl a).1
    idx := fun a => by rw [hodd_s2]; exact (hfresh c le_rfl a).2
    frR := fun _ _ _ => rfl
    frI := fun _ _ _ => rfl
    out := rfl
    oct := by show arr s2 KOCT 0 = 0; simp [s2]
    obuf := fun q hq => by simp [MK.init0] at hq
    ar := by simp [MK.init0]
    te := by simp [MK.init0] }
  obtain ⟨h', he, hR'⟩ := MK.sim κZ κX κY c σ inp0 s2 hbase n inp fuel M MK.init0 sM' s2 hex hrel0
  have r3 : Runs n inp (MK.reloc κZ κX κY M) s2 h' := ⟨_, he⟩
  have hctr' := hR'.ctr hbase
  have r4 : Runs n inp (.setIndex (IE.ia (.literal KCTR) (.literal 0))
        (.add (IE.ri (.literal KCTR) (.literal 0)) (.literal 1))) h' (setArr h' KCTR 0 (c+1)) := by
    have := runs_setI (n := n) (inp := inp) (.literal KCTR) (.literal 0)
        (.add (IE.ri (.literal KCTR) (.literal 0)) (.literal 1)) h'
    simp only [IndexExpr.eval, IE.eval_ri] at this
    rw [hctr'] at this; exact this
  set t := setArr h' KCTR 0 (c+1) with ht
  have hlenOut : sM'.outputs.length = σ * σ := by rw [hout]; exact MK.matrixEncoding_length _
  refine ⟨t, Runs.seq r1 (Runs.seq r2 (Runs.seq r3 r4)), ?_, ?_, ?_⟩
  · intro i hi j hj
    have hσ : 0 < σ := by omega
    have hq : i * σ + j < σ * σ := by nlinarith
    have hq1 : (i * σ + j) / σ = i := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hσ, Nat.div_eq_of_lt hj]; simp
    have hq2 : (i * σ + j) % σ = j := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
    have hob := hR'.obuf (i * σ + j) (by rw [hlenOut]; exact hq)
    rw [hq1, hq2] at hob
    show h'.registers (faddr κZ i j) = _
    rw [hob, hout, MK.matrixEncoding_getD, dif_pos hq, Matrix.mul_apply]
    simp only [hA, hB, toMat, hq1, hq2]
    exact Fin.sum_univ_eq_sum_range (fun k => mat s κX i k * mat s κY k j) σ
  · exact {
      frF := fun κ hκ i j => by
        push Not at hκ
        show h'.registers (faddr κ i j) = s.registers (faddr κ i j)
        rw [hR'.frR _ (fun _ => faddr_ne_odd _ _ _ _) (fun i' j' he => hκ.1 (faddr_inj.mp he).1)]
        rfl
      frI := fun κ hκ i => by
        push Not at hκ
        obtain ⟨_, _, _, _, h5, h6, h7⟩ := hκ
        rw [ht, arr_setArr, if_neg (by tauto)]
        show h'.indices (iaddr κ i) = _
        rw [hR'.frI _ (fun _ => iaddr_ne_odd _ _ _) (by rw [Ne, iaddr_inj]; tauto)]
        show arr s2 κ i = arr s κ i
        simp [s2, s1, h6, h7]
      out := by rw [ht]; show h'.outputs = s.outputs; rw [hR'.out]; rfl
      fresh := fun _ c' hc' a => by
        have hct : arr t KCTR 0 = c + 1 := by rw [ht, arr_setArr]; simp
        rw [hct] at hc'
        have hne : ∀ a', 2 * Nat.pair c' a + 1 ≠ 2 * Nat.pair c a' + 1 := by
          intro a' he
          have : Nat.pair c' a = Nat.pair c a' := by omega
          have := (Nat.pair_eq_pair.mp this).1; omega
        constructor
        · show h'.registers _ = 0
          rw [hR'.frR _ hne (fun i j he => faddr_ne_odd _ _ _ _ he.symm)]
          exact (hfresh c' (by omega) a).1
        · show (setArr h' KCTR 0 (c+1)).indices _ = 0
          rw [setArr_indices_eval, Function.update_of_ne (iaddr_ne_odd _ _ _).symm,
            hR'.frI _ hne (iaddr_ne_odd _ _ _).symm, hodd_s2]
          exact (hfresh c' (by omega) a).2
      ctr := by rw [ht, arr_setArr]; simp; omega }
  · have hex2 : ∃ fuel s, run M σ (matrixEncoding A ++ matrixEncoding B) fuel = some s :=
      ⟨fuel, sM', hrun⟩
    have hmc : mrunCost M σ A B = sM'.cost := by
      unfold mrunCost
      rw [dif_pos hex2]
      exact congrArg MachineState.cost
        (MK.run_det (Classical.choose_spec (Classical.choose_spec hex2)) hrun)
    rw [hmc]
    show h'.arithmetic + h'.tests = s.arithmetic + s.tests + (sM'.arithmetic + sM'.tests)
    rw [hR'.ar, hR'.te]
    simp only [s2, s1, setArr]
    ring

end
end OPS
end

section
set_option autoImplicit false
open Finset
namespace OPS
open OddPermSum.Evaluation

def Kw (w : ℕ) : ℕ → Prop := fun κ => w ≤ κ ∧ κ < w + 4

def Stab (K : ℕ → Prop) (n : ℕ) (r0 : ℕ → ℕ) (e : IndexExpr) : Prop :=
  ∀ r, AgreeI K r r0 → e.eval n r = e.eval n r0

section Stab
variable {K : ℕ → Prop} {n : ℕ} {r0 : ℕ → ℕ}
theorem Stab.lit (v : ℕ) : Stab K n r0 (.literal v) := fun _ _ => rfl
theorem Stab.dim : Stab K n r0 .dimension := fun _ _ => rfl
theorem Stab.add {a b : IndexExpr} (ha : Stab K n r0 a) (hb : Stab K n r0 b) :
    Stab K n r0 (.add a b) := fun r hr => by simp only [IndexExpr.eval]; rw [ha r hr, hb r hr]
theorem Stab.sub {a b : IndexExpr} (ha : Stab K n r0 a) (hb : Stab K n r0 b) :
    Stab K n r0 (.sub a b) := fun r hr => by simp only [IndexExpr.eval]; rw [ha r hr, hb r hr]
theorem Stab.mul {a b : IndexExpr} (ha : Stab K n r0 a) (hb : Stab K n r0 b) :
    Stab K n r0 (.mul a b) := fun r hr => by simp only [IndexExpr.eval]; rw [ha r hr, hb r hr]
theorem Stab.div {a b : IndexExpr} (ha : Stab K n r0 a) (hb : Stab K n r0 b) :
    Stab K n r0 (.div a b) := fun r hr => by simp only [IndexExpr.eval]; rw [ha r hr, hb r hr]
theorem Stab.mod {a b : IndexExpr} (ha : Stab K n r0 a) (hb : Stab K n r0 b) :
    Stab K n r0 (.mod a b) := fun r hr => by simp only [IndexExpr.eval]; rw [ha r hr, hb r hr]
theorem Stab.less {a b : IndexExpr} (ha : Stab K n r0 a) (hb : Stab K n r0 b) :
    Stab K n r0 (.less a b) := fun r hr => by simp only [IndexExpr.eval]; rw [ha r hr, hb r hr]
theorem Stab.equal {a b : IndexExpr} (ha : Stab K n r0 a) (hb : Stab K n r0 b) :
    Stab K n r0 (.equal a b) := fun r hr => by simp only [IndexExpr.eval]; rw [ha r hr, hb r hr]
theorem Stab.pair {a b : IndexExpr} (ha : Stab K n r0 a) (hb : Stab K n r0 b) :
    Stab K n r0 (IE.pair a b) := fun r hr => by rw [IE.eval_pair, IE.eval_pair, ha r hr, hb r hr]
theorem Stab.ri {κ : ℕ} {i : IndexExpr} (hκ : ¬ K κ) (hi : Stab K n r0 i) :
    Stab K n r0 (IE.ri (.literal κ) i) := fun r hr => by
  rw [IE.eval_ri, IE.eval_ri, hi r hr]
  exact hr _ (fun κ' i' hκ' heq => by
    rw [iaddr_inj] at heq; obtain ⟨h1, -⟩ := heq; simp [IndexExpr.eval] at h1; subst h1; exact hκ hκ')
theorem Stab.mono {K' : ℕ → Prop} {e : IndexExpr} (h : Stab K n r0 e) (hK : ∀ κ, K' κ → K κ) :
    Stab K' n r0 e := fun r hr => h r (hr.mono hK)
end Stab

section Defs
variable {F : Type*}

def ci (w : ℕ) : IndexExpr := IE.ri (.literal w) (.literal 0)
def cj (w : ℕ) : IndexExpr := IE.ri (.literal (w+1)) (.literal 0)
def ck (w : ℕ) : IndexExpr := IE.ri (.literal (w+2)) (.literal 0)
def loop2 (w : ℕ) (a b : IndexExpr) (body : AlgebraicProgram F) : AlgebraicProgram F :=
  forLoop w a (forLoop (w+1) b body)

def lit0 : IndexExpr := .literal 0

def mfill (w : ℕ) (κZ a b : IndexExpr) (v : F) : AlgebraicProgram F :=
  loop2 w a b (.constant (IE.fa κZ (ci w) (cj w)) v)

def mdiag [One F] [Zero F] (w : ℕ) (κZ a : IndexExpr) : AlgebraicProgram F :=
  loop2 w a a (.branch (.equal (ci w) (cj w)) (.constant (IE.fa κZ (ci w) (cj w)) 1)
    (.constant (IE.fa κZ (ci w) (cj w)) 0))

def mcopy (w : ℕ) (κZ κX a b zi zj xi xj : IndexExpr) : AlgebraicProgram F :=
  loop2 w a b (.copy (IE.fa κZ (.add (ci w) zi) (.add (cj w) zj)) (IE.fa κX (.add (ci w) xi) (.add (cj w) xj)))

def mtrans (w : ℕ) (κZ κX a b : IndexExpr) : AlgebraicProgram F :=
  loop2 w a b (.copy (IE.fa κZ (ci w) (cj w)) (IE.fa κX (cj w) (ci w)))

def mselR (w : ℕ) (κZ κX κρ a b o : IndexExpr) : AlgebraicProgram F :=
  loop2 w a b (.copy (IE.fa κZ (ci w) (cj w)) (IE.fa κX (.read (IE.ia κρ (.add (ci w) o))) (cj w)))

def mselC (w : ℕ) (κZ κX κγ a b o : IndexExpr) : AlgebraicProgram F :=
  loop2 w a b (.copy (IE.fa κZ (ci w) (cj w)) (IE.fa κX (ci w) (.read (IE.ia κγ (.add (cj w) o)))))

inductive ZOp | add | sub | mul

def ZOp.instr : ZOp → IndexExpr → IndexExpr → IndexExpr → AlgebraicProgram F
  | .add => .add | .sub => .sub | .mul => .mul
def ZOp.eval [Field F] : ZOp → F → F → F
  | .add => (· + ·) | .sub => (· - ·) | .mul => (· * ·)

def mzip (op : ZOp) (w : ℕ) (κZ κX κY a b : IndexExpr) : AlgebraicProgram F :=
  loop2 w a b (op.instr (IE.fa κZ (ci w) (cj w)) (IE.fa κX (ci w) (cj w)) (IE.fa κY (ci w) (cj w)))

def mscale (w : ℕ) (κZ κX κs a b : IndexExpr) : AlgebraicProgram F :=
  loop2 w a b (.mul (IE.fa κZ (ci w) (cj w)) (IE.fa κs lit0 lit0) (IE.fa κX (ci w) (cj w)))

def maccum (w : ℕ) (κacc κX a b : IndexExpr) : AlgebraicProgram F :=
  loop2 w a b (.add (IE.fa κacc lit0 lit0) (IE.fa κacc lit0 lit0) (IE.fa κX (ci w) (cj w)))

def mmulN [Zero F] (w : ℕ) (κZ κX κY κT a b c : IndexExpr) : AlgebraicProgram F :=
  loop2 w a c (.sequence (.constant (IE.fa κZ (ci w) (cj w)) 0)
    (forLoop (w+2) b (.sequence (.mul (IE.fa κT lit0 lit0) (IE.fa κX (ci w) (ck w)) (IE.fa κY (ck w) (cj w)))
      (.add (IE.fa κZ (ci w) (cj w)) (IE.fa κZ (ci w) (cj w)) (IE.fa κT lit0 lit0)))))

def moutput (w : ℕ) (κZ a b : IndexExpr) : AlgebraicProgram F :=
  loop2 w a b (.output (IE.fa κZ (ci w) (cj w)))

def minput (w : ℕ) (κZ a : IndexExpr) : AlgebraicProgram F :=
  loop2 w a a (.input (IE.fa κZ (ci w) (cj w)) (.add (.mul (ci w) a) (cj w)))
end Defs

section MACHelpers
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [DecidableEq F] {n : ℕ} {inp : List F}

namespace MAC

theorem eval_ci (w n : ℕ) (r : ℕ → ℕ) : (ci w).eval n r = r (iaddr w 0) := by
  simp [ci, IndexExpr.eval]
theorem eval_cj (w n : ℕ) (r : ℕ → ℕ) : (cj w).eval n r = r (iaddr (w+1) 0) := by
  simp [cj, IndexExpr.eval]
theorem eval_ck (w n : ℕ) (r : ℕ → ℕ) : (ck w).eval n r = r (iaddr (w+2) 0) := by
  simp [ck, IndexExpr.eval]
theorem eval_lit0 (n : ℕ) (r : ℕ → ℕ) : lit0.eval n r = 0 := rfl

theorem charge_zero (s : MachineState F) : charge s 0 0 = s := by
  cases s; simp [charge]

theorem kw_ctr {w : ℕ} (hw : 10 ≤ w) : ¬ Kw w KCTR := by
  simp only [Kw, KCTR]; omega

theorem eff_of {KF : ℕ → Prop} {w : ℕ} (hw : 10 ≤ w) {s t : MachineState F}
    (hR : AgreeR KF t.registers s.registers) (hI : AgreeI (Kw w) t.indices s.indices)
    (hout : t.outputs = s.outputs) : Eff KF (Kw w) s t :=
  Eff.of_agree hR hI hout (kw_ctr hw)

theorem agreeI_self (K : ℕ → Prop) (r : ℕ → ℕ) : AgreeI K r r := fun _ _ => rfl

theorem loop2W (w : ℕ) (a b : IndexExpr) (body : AlgebraicProgram F) (s : MachineState F)
    (κZ oi oj : ℕ) (SF : ℕ → Prop) (val : ℕ → ℕ → F) (c : ℕ)
    (ha : Stab (Kw w) n s.indices a) (hb : Stab (Kw w) n s.indices b)
    (hbody : ∀ i < a.eval n s.indices, ∀ j < b.eval n s.indices, ∀ u : MachineState F,
      AgreeI (Kw w) u.indices s.indices → AgreeR (fun κ => κ = κZ ∨ SF κ) u.registers s.registers →
      arr u w 0 = i → arr u (w+1) 0 = j → u.outputs = s.outputs →
      ∃ v, Runs n inp body u v ∧ AgreeI (fun κ => κ = w+2 ∨ κ = w+3) v.indices u.indices ∧
        AgreeR (fun κ => κ = κZ ∨ SF κ) v.registers u.registers ∧
        (∀ p q, mat v κZ p q = if p = i + oi ∧ q = j + oj then val i j else mat u κZ p q) ∧
        v.outputs = u.outputs ∧ v.cost = u.cost + c) :
    ∃ t, Runs n inp (loop2 w a b body) s t ∧
      (∀ p q, mat t κZ p q = if oi ≤ p ∧ p < oi + a.eval n s.indices ∧ oj ≤ q ∧
          q < oj + b.eval n s.indices then val (p - oi) (q - oj) else mat s κZ p q) ∧
      AgreeR (fun κ => κ = κZ ∨ SF κ) t.registers s.registers ∧ AgreeI (Kw w) t.indices s.indices ∧
      t.outputs = s.outputs ∧ t.cost = s.cost + a.eval n s.indices * b.eval n s.indices * c := by
  set A := a.eval n s.indices
  set B := b.eval n s.indices
  set KF : ℕ → Prop := fun κ => κ = κZ ∨ SF κ
  let D : ℕ → ℕ → ℕ → ℕ → Prop := fun i j p q =>
    oi ≤ p ∧ oj ≤ q ∧ q < oj + B ∧ (p < oi + i ∨ (p = oi + i ∧ q < oj + j))
  let Inv : ℕ → ℕ → MachineState F → Prop := fun i j u =>
    AgreeI (Kw w) u.indices s.indices ∧ AgreeR KF u.registers s.registers ∧
    (∀ p q, mat u κZ p q = if D i j p q then val (p - oi) (q - oj) else mat s κZ p q) ∧
    u.outputs = s.outputs ∧ u.cost = s.cost + (i * B + j) * c
  have hst : ∀ i j u κ x v, (κ = w ∨ κ = w+1) → Inv i j u → Inv i j (setArr u κ x v) := by
    intro i j u κ x v hκ ⟨h1, h2, h3, h4, h5⟩
    refine ⟨(agreeI_setArr u κ x v (Kw w) (by simp only [Kw]; omega)).trans h1 (fun _ h => h),
      h2, fun p q => by rw [mat_setArr]; exact h3 p q, h4, by simpa using h5⟩
  have h0 : Inv 0 0 s := by
    refine ⟨agreeI_self _ _, AgreeR.refl _ _, fun p q => ?_, rfl, by simp⟩
    rw [if_neg]; simp only [D]; omega
  have hB : ∀ i u, Inv i 0 u → b.eval n u.indices = B := fun i u hu => hb _ hu.1
  have hrow : ∀ i < A, ∀ u, Inv i B u → Inv (i+1) 0 u := by
    intro i _ u ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, fun p q => ?_, h4, ?_⟩
    · rw [h3 p q]; exact if_congr (by simp only [D]; omega) rfl rfl
    · rw [h5]; ring
  have hbody' : ∀ i < A, ∀ j < B, ∀ u, Inv i j u →
      arr u w 0 = i → arr u w 1 = A → arr u (w+1) 0 = j → arr u (w+1) 1 = B →
      ∃ v, Runs n inp body u v ∧ Inv i (j+1) v ∧ arr v w 0 = i ∧ arr v w 1 = A ∧
        arr v (w+1) 0 = j ∧ arr v (w+1) 1 = B := by
    intro i hi j hj u ⟨h1, h2, h3, h4, h5⟩ hu0 hu1 hv0 hv1
    obtain ⟨v, hv, hvI, hvR, hvZ, hvout, hvc⟩ := hbody i hi j hj u h1 h2 hu0 hv0 h4
    have harr : ∀ κ, κ = w ∨ κ = w + 1 → ∀ k, arr v κ k = arr u κ k := by
      intro κ hκ k; exact hvI.arr κ (by omega) k
    refine ⟨v, hv, ⟨hvI.trans h1 (fun κ h => by simp only [Kw]; omega), hvR.trans h2 (fun _ h => h),
      fun p q => ?_, hvout.trans h4, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rw [hvZ p q]
      by_cases hpq : p = i + oi ∧ q = j + oj
      · obtain ⟨rfl, rfl⟩ := hpq
        rw [if_pos ⟨rfl, rfl⟩, if_pos (by simp only [D]; omega)]
        congr 1 <;> omega
      · rw [if_neg hpq, h3 p q]
        exact if_congr (by simp only [D]; omega) rfl rfl
    · rw [hvc, h5]; ring
    · rw [harr w (Or.inl rfl), hu0]
    · rw [harr w (Or.inl rfl), hu1]
    · rw [harr (w+1) (Or.inr rfl), hv0]
    · rw [harr (w+1) (Or.inr rfl), hv1]
  obtain ⟨t, ht, ⟨h1, h2, h3, h4, h5⟩⟩ := for2_gen w (w+1) a b body s Inv (by omega) hst h0 hB hrow hbody'
  refine ⟨t, ht, fun p q => ?_, h2, h1, h4, by rw [h5]; ring⟩
  rw [h3 p q]; exact if_congr (by simp only [D]; omega) rfl rfl

theorem loop2_one (w : ℕ) (hw : 10 ≤ w) (a b : IndexExpr) (body : AlgebraicProgram F)
    (s : MachineState F) (κZ oi oj : ℕ) (val : ℕ → ℕ → F) (c : ℕ)
    (ha : Stab (Kw w) n s.indices a) (hb : Stab (Kw w) n s.indices b)
    (hbody : ∀ i < a.eval n s.indices, ∀ j < b.eval n s.indices, ∀ u : MachineState F,
      AgreeI (Kw w) u.indices s.indices → AgreeR (· = κZ) u.registers s.registers →
      arr u w 0 = i → arr u (w+1) 0 = j →
      Runs n inp body u (charge (setMat u κZ (i + oi) (j + oj) (val i j)) c 0)) :
    ∃ t, Runs n inp (loop2 w a b body) s t ∧
      (∀ p q, mat t κZ p q = if oi ≤ p ∧ p < oi + a.eval n s.indices ∧ oj ≤ q ∧
          q < oj + b.eval n s.indices then val (p - oi) (q - oj) else mat s κZ p q) ∧
      Eff (· = κZ) (Kw w) s t ∧ t.cost = s.cost + a.eval n s.indices * b.eval n s.indices * c := by
  obtain ⟨t, ht, hZ, hR, hI, hout, hc⟩ := loop2W (inp := inp) w a b body s κZ oi oj (fun _ => False)
    val c ha hb (by
      intro i hi j hj u hI hR h0 h1 _
      refine ⟨_, hbody i hi j hj u hI (hR.mono (fun κ h => by simpa using h)) h0 h1, agreeI_self _ _,
        agreeR_setMat _ _ _ _ _ _ (Or.inl rfl), fun p q => ?_, rfl, by simp⟩
      simp only [mat_charge, mat_setMat]
      by_cases h : p = i + oi ∧ q = j + oj
      · simp [h]
      · rw [if_neg (by tauto), if_neg h])
  exact ⟨t, ht, hZ, eff_of hw (hR.mono (fun κ h => by simpa using h)) hI hout, hc⟩

theorem stab_eq {K : ℕ → Prop} {s u : MachineState F} {e : IndexExpr} (h : Stab K n s.indices e)
    (hu : AgreeI K u.indices s.indices) : e.eval n u.indices = e.eval n s.indices := h _ hu

theorem runs_zop (op : ZOp) (κ i j κa ia ja κb ib jb : IndexExpr) (s : MachineState F) :
    Runs n inp (op.instr (IE.fa κ i j) (IE.fa κa ia ja) (IE.fa κb ib jb)) s
      (charge (setMat s (κ.eval n s.indices) (i.eval n s.indices) (j.eval n s.indices)
        (op.eval (mat s (κa.eval n s.indices) (ia.eval n s.indices) (ja.eval n s.indices))
         (mat s (κb.eval n s.indices) (ib.eval n s.indices) (jb.eval n s.indices)))) 1 0) := by
  cases op
  · exact runs_add _ _ _ _ _ _ _ _ _ s
  · exact runs_sub _ _ _ _ _ _ _ _ _ s
  · exact runs_mul _ _ _ _ _ _ _ _ _ s

end MAC
end MACHelpers

section Specs
variable {F : Type*} [Field F] [DecidableEq F] {n : ℕ} {inp : List F}


theorem mfill_spec (w : ℕ) (κZ a b : IndexExpr) (v : F) (s : MachineState F) (hw : 10 ≤ w)
    (hs : ∀ e ∈ [κZ, a, b], Stab (Kw w) n s.indices e) :
    ∃ t, Runs n inp (mfill w κZ a b v) s t ∧
      (∀ p q, mat t (κZ.eval n s.indices) p q =
        if p < a.eval n s.indices ∧ q < b.eval n s.indices then v else mat s (κZ.eval n s.indices) p q) ∧
      Eff (· = κZ.eval n s.indices) (Kw w) s t ∧ t.cost = s.cost := by
  obtain ⟨t, ht, hZ, hE, hc⟩ := MAC.loop2_one (inp := inp) w hw a b
    (.constant (IE.fa κZ (ci w) (cj w)) v) s (κZ.eval n s.indices) 0 0 (fun _ _ => v) 0
    (hs a (by simp)) (hs b (by simp)) (by
      intro i hi j hj u hI hR h0 h1
      have := runs_const (n := n) (inp := inp) κZ (ci w) (cj w) v u
      rw [MAC.stab_eq (hs κZ (by simp)) hI, MAC.eval_ci, MAC.eval_cj] at this
      unfold arr at h0 h1; rw [h0, h1] at this
      simpa only [Nat.add_zero, MAC.charge_zero] using this)
  refine ⟨t, ht, fun p q => by rw [hZ p q]; simp, hE, by simp [hc]⟩

theorem mdiag_spec (w : ℕ) (κZ a : IndexExpr) (s : MachineState F) (hw : 10 ≤ w)
    (hs : ∀ e ∈ [κZ, a], Stab (Kw w) n s.indices e) :
    ∃ t, Runs n inp (mdiag w κZ a) s t ∧
      (∀ p q, mat t (κZ.eval n s.indices) p q =
        if p < a.eval n s.indices ∧ q < a.eval n s.indices then (if p = q then 1 else 0)
        else mat s (κZ.eval n s.indices) p q) ∧
      Eff (· = κZ.eval n s.indices) (Kw w) s t ∧ t.cost = s.cost := by
  obtain ⟨t, ht, hZ, hE, hc⟩ := MAC.loop2_one (inp := inp) w hw a a
    (.branch (.equal (ci w) (cj w)) (.constant (IE.fa κZ (ci w) (cj w)) 1)
      (.constant (IE.fa κZ (ci w) (cj w)) 0)) s (κZ.eval n s.indices) 0 0
    (fun i j => if i = j then 1 else 0) 0
    (hs a (by simp)) (hs a (by simp)) (by
      intro i hi j hj u hI hR h0 h1
      unfold arr at h0 h1
      have hc : (IndexExpr.equal (ci w) (cj w)).eval n u.indices = if i = j then 1 else 0 := by
        simp only [IndexExpr.eval, MAC.eval_ci, MAC.eval_cj, h0, h1]
      have e := MAC.stab_eq (hs κZ (by simp)) hI
      by_cases hij : i = j
      · refine Runs.branch_pos (by rw [hc, if_pos hij]; simp) ?_
        have := runs_const (n := n) (inp := inp) κZ (ci w) (cj w) (1 : F) u
        rw [e, MAC.eval_ci, MAC.eval_cj, h0, h1] at this
        simpa only [Nat.add_zero, MAC.charge_zero, if_pos hij] using this
      · refine Runs.branch_neg (by rw [hc, if_neg hij]) ?_
        have := runs_const (n := n) (inp := inp) κZ (ci w) (cj w) (0 : F) u
        rw [e, MAC.eval_ci, MAC.eval_cj, h0, h1] at this
        simpa only [Nat.add_zero, MAC.charge_zero, if_neg hij] using this)
  refine ⟨t, ht, fun p q => by rw [hZ p q]; simp, hE, by simp [hc]⟩

theorem mcopy_spec (w : ℕ) (κZ κX a b zi zj xi xj : IndexExpr) (s : MachineState F) (hw : 10 ≤ w)
    (hs : ∀ e ∈ [κZ, κX, a, b, zi, zj, xi, xj], Stab (Kw w) n s.indices e)
    (hne : κZ.eval n s.indices ≠ κX.eval n s.indices) :
    ∃ t, Runs n inp (mcopy w κZ κX a b zi zj xi xj) s t ∧
      (∀ p q, mat t (κZ.eval n s.indices) p q =
        if zi.eval n s.indices ≤ p ∧ p < zi.eval n s.indices + a.eval n s.indices ∧
           zj.eval n s.indices ≤ q ∧ q < zj.eval n s.indices + b.eval n s.indices
        then mat s (κX.eval n s.indices) (p - zi.eval n s.indices + xi.eval n s.indices)
          (q - zj.eval n s.indices + xj.eval n s.indices)
        else mat s (κZ.eval n s.indices) p q) ∧
      Eff (· = κZ.eval n s.indices) (Kw w) s t ∧ t.cost = s.cost := by
  obtain ⟨t, ht, hZ, hE, hc⟩ := MAC.loop2_one (inp := inp) w hw a b
    (.copy (IE.fa κZ (.add (ci w) zi) (.add (cj w) zj)) (IE.fa κX (.add (ci w) xi) (.add (cj w) xj)))
    s (κZ.eval n s.indices) (zi.eval n s.indices) (zj.eval n s.indices)
    (fun i j => mat s (κX.eval n s.indices) (i + xi.eval n s.indices) (j + xj.eval n s.indices)) 0
    (hs a (by simp)) (hs b (by simp)) (by
      intro i hi j hj u hI hR h0 h1
      unfold arr at h0 h1
      have := runs_copy (n := n) (inp := inp) κZ (.add (ci w) zi) (.add (cj w) zj)
        κX (.add (ci w) xi) (.add (cj w) xj) u
      simp only [IndexExpr.eval, MAC.eval_ci, MAC.eval_cj, h0, h1,
        MAC.stab_eq (hs κZ (by simp)) hI, MAC.stab_eq (hs κX (by simp)) hI,
        MAC.stab_eq (hs zi (by simp)) hI, MAC.stab_eq (hs zj (by simp)) hI,
        MAC.stab_eq (hs xi (by simp)) hI, MAC.stab_eq (hs xj (by simp)) hI] at this
      rw [hR.mat _ (by simpa using Ne.symm hne)] at this
      simpa only [MAC.charge_zero] using this)
  exact ⟨t, ht, hZ, hE, by simp [hc]⟩

theorem mtrans_spec (w : ℕ) (κZ κX a b : IndexExpr) (s : MachineState F) (hw : 10 ≤ w)
    (hs : ∀ e ∈ [κZ, κX, a, b], Stab (Kw w) n s.indices e)
    (hne : κZ.eval n s.indices ≠ κX.eval n s.indices) :
    ∃ t, Runs n inp (mtrans w κZ κX a b) s t ∧
      (∀ p q, mat t (κZ.eval n s.indices) p q =
        if p < a.eval n s.indices ∧ q < b.eval n s.indices then mat s (κX.eval n s.indices) q p
        else mat s (κZ.eval n s.indices) p q) ∧
      Eff (· = κZ.eval n s.indices) (Kw w) s t ∧ t.cost = s.cost := by
  obtain ⟨t, ht, hZ, hE, hc⟩ := MAC.loop2_one (inp := inp) w hw a b
    (.copy (IE.fa κZ (ci w) (cj w)) (IE.fa κX (cj w) (ci w))) s (κZ.eval n s.indices) 0 0
    (fun i j => mat s (κX.eval n s.indices) j i) 0
    (hs a (by simp)) (hs b (by simp)) (by
      intro i hi j hj u hI hR h0 h1
      unfold arr at h0 h1
      have := runs_copy (n := n) (inp := inp) κZ (ci w) (cj w) κX (cj w) (ci w) u
      simp only [MAC.eval_ci, MAC.eval_cj, h0, h1,
        MAC.stab_eq (hs κZ (by simp)) hI, MAC.stab_eq (hs κX (by simp)) hI] at this
      rw [hR.mat _ (by simpa using Ne.symm hne)] at this
      simpa only [Nat.add_zero, MAC.charge_zero] using this)
  refine ⟨t, ht, fun p q => by rw [hZ p q]; simp, hE, by simp [hc]⟩

theorem mselR_spec (w : ℕ) (κZ κX κρ a b o : IndexExpr) (s : MachineState F) (hw : 10 ≤ w)
    (hs : ∀ e ∈ [κZ, κX, κρ, a, b, o], Stab (Kw w) n s.indices e)
    (hne : κZ.eval n s.indices ≠ κX.eval n s.indices) (hρ : ¬ Kw w (κρ.eval n s.indices)) :
    ∃ t, Runs n inp (mselR w κZ κX κρ a b o) s t ∧
      (∀ p q, mat t (κZ.eval n s.indices) p q =
        if p < a.eval n s.indices ∧ q < b.eval n s.indices
        then mat s (κX.eval n s.indices) (arr s (κρ.eval n s.indices) (p + o.eval n s.indices)) q
        else mat s (κZ.eval n s.indices) p q) ∧
      Eff (· = κZ.eval n s.indices) (Kw w) s t ∧ t.cost = s.cost := by
  obtain ⟨t, ht, hZ, hE, hc⟩ := MAC.loop2_one (inp := inp) w hw a b
    (.copy (IE.fa κZ (ci w) (cj w)) (IE.fa κX (.read (IE.ia κρ (.add (ci w) o))) (cj w)))
    s (κZ.eval n s.indices) 0 0
    (fun i j => mat s (κX.eval n s.indices) (arr s (κρ.eval n s.indices) (i + o.eval n s.indices)) j) 0
    (hs a (by simp)) (hs b (by simp)) (by
      intro i hi j hj u hI hR h0 h1
      unfold arr at h0 h1
      have := runs_copy (n := n) (inp := inp) κZ (ci w) (cj w) κX (.read (IE.ia κρ (.add (ci w) o))) (cj w) u
      simp only [IndexExpr.eval, IE.eval_ia, MAC.eval_ci, MAC.eval_cj, h0, h1,
        MAC.stab_eq (hs κZ (by simp)) hI, MAC.stab_eq (hs κX (by simp)) hI,
        MAC.stab_eq (hs κρ (by simp)) hI, MAC.stab_eq (hs o (by simp)) hI] at this
      rw [hR.mat _ (by simpa using Ne.symm hne)] at this
      have hρa := hI.arr _ hρ (i + o.eval n s.indices)
      unfold arr at hρa; rw [hρa] at this
      simpa only [Nat.add_zero, MAC.charge_zero, arr] using this)
  refine ⟨t, ht, fun p q => by rw [hZ p q]; simp, hE, by simp [hc]⟩

theorem mselC_spec (w : ℕ) (κZ κX κγ a b o : IndexExpr) (s : MachineState F) (hw : 10 ≤ w)
    (hs : ∀ e ∈ [κZ, κX, κγ, a, b, o], Stab (Kw w) n s.indices e)
    (hne : κZ.eval n s.indices ≠ κX.eval n s.indices) (hγ : ¬ Kw w (κγ.eval n s.indices)) :
    ∃ t, Runs n inp (mselC w κZ κX κγ a b o) s t ∧
      (∀ p q, mat t (κZ.eval n s.indices) p q =
        if p < a.eval n s.indices ∧ q < b.eval n s.indices
        then mat s (κX.eval n s.indices) p (arr s (κγ.eval n s.indices) (q + o.eval n s.indices))
        else mat s (κZ.eval n s.indices) p q) ∧
      Eff (· = κZ.eval n s.indices) (Kw w) s t ∧ t.cost = s.cost := by
  obtain ⟨t, ht, hZ, hE, hc⟩ := MAC.loop2_one (inp := inp) w hw a b
    (.copy (IE.fa κZ (ci w) (cj w)) (IE.fa κX (ci w) (.read (IE.ia κγ (.add (cj w) o)))))
    s (κZ.eval n s.indices) 0 0
    (fun i j => mat s (κX.eval n s.indices) i (arr s (κγ.eval n s.indices) (j + o.eval n s.indices))) 0
    (hs a (by simp)) (hs b (by simp)) (by
      intro i hi j hj u hI hR h0 h1
      unfold arr at h0 h1
      have := runs_copy (n := n) (inp := inp) κZ (ci w) (cj w) κX (ci w) (.read (IE.ia κγ (.add (cj w) o))) u
      simp only [IndexExpr.eval, IE.eval_ia, MAC.eval_ci, MAC.eval_cj, h0, h1,
        MAC.stab_eq (hs κZ (by simp)) hI, MAC.stab_eq (hs κX (by simp)) hI,
        MAC.stab_eq (hs κγ (by simp)) hI, MAC.stab_eq (hs o (by simp)) hI] at this
      rw [hR.mat _ (by simpa using Ne.symm hne)] at this
      have hγa := hI.arr _ hγ (j + o.eval n s.indices)
      unfold arr at hγa; rw [hγa] at this
      simpa only [Nat.add_zero, MAC.charge_zero, arr] using this)
  refine ⟨t, ht, fun p q => by rw [hZ p q]; simp, hE, by simp [hc]⟩

theorem mzip_spec (op : ZOp) (w : ℕ) (κZ κX κY a b : IndexExpr) (s : MachineState F) (hw : 10 ≤ w)
    (hs : ∀ e ∈ [κZ, κX, κY, a, b], Stab (Kw w) n s.indices e)
    (hne : κZ.eval n s.indices ≠ κX.eval n s.indices ∧ κZ.eval n s.indices ≠ κY.eval n s.indices) :
    ∃ t, Runs n inp (mzip op w κZ κX κY a b) s t ∧
      (∀ p q, mat t (κZ.eval n s.indices) p q =
        if p < a.eval n s.indices ∧ q < b.eval n s.indices
        then op.eval (mat s (κX.eval n s.indices) p q) (mat s (κY.eval n s.indices) p q)
        else mat s (κZ.eval n s.indices) p q) ∧
      Eff (· = κZ.eval n s.indices) (Kw w) s t ∧
      t.cost = s.cost + a.eval n s.indices * b.eval n s.indices := by
  obtain ⟨t, ht, hZ, hE, hc⟩ := MAC.loop2_one (inp := inp) w hw a b
    (op.instr (IE.fa κZ (ci w) (cj w)) (IE.fa κX (ci w) (cj w)) (IE.fa κY (ci w) (cj w)))
    s (κZ.eval n s.indices) 0 0
    (fun i j => op.eval (mat s (κX.eval n s.indices) i j) (mat s (κY.eval n s.indices) i j)) 1
    (hs a (by simp)) (hs b (by simp)) (by
      intro i hi j hj u hI hR h0 h1
      unfold arr at h0 h1
      have := MAC.runs_zop (n := n) (inp := inp) op κZ (ci w) (cj w) κX (ci w) (cj w) κY (ci w) (cj w) u
      simp only [MAC.eval_ci, MAC.eval_cj, h0, h1,
        MAC.stab_eq (hs κZ (by simp)) hI, MAC.stab_eq (hs κX (by simp)) hI,
        MAC.stab_eq (hs κY (by simp)) hI] at this
      rw [hR.mat _ (by simpa using Ne.symm hne.1), hR.mat _ (by simpa using Ne.symm hne.2)] at this
      simpa only [Nat.add_zero] using this)
  refine ⟨t, ht, fun p q => by rw [hZ p q]; simp, hE, by simp [hc]⟩

theorem mscale_spec (w : ℕ) (κZ κX κs a b : IndexExpr) (s : MachineState F) (hw : 10 ≤ w)
    (hs : ∀ e ∈ [κZ, κX, κs, a, b], Stab (Kw w) n s.indices e)
    (hne : κZ.eval n s.indices ≠ κX.eval n s.indices ∧ κZ.eval n s.indices ≠ κs.eval n s.indices) :
    ∃ t, Runs n inp (mscale w κZ κX κs a b) s t ∧
      (∀ p q, mat t (κZ.eval n s.indices) p q =
        if p < a.eval n s.indices ∧ q < b.eval n s.indices
        then mat s (κs.eval n s.indices) 0 0 * mat s (κX.eval n s.indices) p q
        else mat s (κZ.eval n s.indices) p q) ∧
      Eff (· = κZ.eval n s.indices) (Kw w) s t ∧
      t.cost = s.cost + a.eval n s.indices * b.eval n s.indices := by
  obtain ⟨t, ht, hZ, hE, hc⟩ := MAC.loop2_one (inp := inp) w hw a b
    (.mul (IE.fa κZ (ci w) (cj w)) (IE.fa κs lit0 lit0) (IE.fa κX (ci w) (cj w)))
    s (κZ.eval n s.indices) 0 0
    (fun i j => mat s (κs.eval n s.indices) 0 0 * mat s (κX.eval n s.indices) i j) 1
    (hs a (by simp)) (hs b (by simp)) (by
      intro i hi j hj u hI hR h0 h1
      unfold arr at h0 h1
      have := runs_mul (n := n) (inp := inp) κZ (ci w) (cj w) κs lit0 lit0 κX (ci w) (cj w) u
      simp only [MAC.eval_ci, MAC.eval_cj, MAC.eval_lit0, h0, h1,
        MAC.stab_eq (hs κZ (by simp)) hI, MAC.stab_eq (hs κX (by simp)) hI,
        MAC.stab_eq (hs κs (by simp)) hI] at this
      rw [hR.mat _ (by simpa using Ne.symm hne.2), hR.mat _ (by simpa using Ne.symm hne.1)] at this
      simpa only [Nat.add_zero] using this)
  refine ⟨t, ht, fun p q => by rw [hZ p q]; simp, hE, by simp [hc]⟩

theorem maccum_spec (w : ℕ) (κacc κX a b : IndexExpr) (s : MachineState F) (hw : 10 ≤ w)
    (hs : ∀ e ∈ [κacc, κX, a, b], Stab (Kw w) n s.indices e)
    (hne : κacc.eval n s.indices ≠ κX.eval n s.indices) :
    ∃ t, Runs n inp (maccum w κacc κX a b) s t ∧
      mat t (κacc.eval n s.indices) 0 0 = mat s (κacc.eval n s.indices) 0 0 +
        ∑ p ∈ range (a.eval n s.indices), ∑ q ∈ range (b.eval n s.indices), mat s (κX.eval n s.indices) p q ∧
      (∀ p q, (p, q) ≠ (0, 0) → mat t (κacc.eval n s.indices) p q = mat s (κacc.eval n s.indices) p q) ∧
      Eff (· = κacc.eval n s.indices) (Kw w) s t ∧
      t.cost = s.cost + a.eval n s.indices * b.eval n s.indices := by
  set κa := κacc.eval n s.indices
  set κx := κX.eval n s.indices
  set A := a.eval n s.indices
  set B := b.eval n s.indices
  let X : ℕ → ℕ → F := fun p q => mat s κx p q
  let Inv : ℕ → ℕ → MachineState F → Prop := fun i j u =>
    AgreeI (Kw w) u.indices s.indices ∧ AgreeR (· = κa) u.registers s.registers ∧
    mat u κa 0 0 = mat s κa 0 0 + (∑ p ∈ range i, ∑ q ∈ range B, X p q + ∑ q ∈ range j, X i q) ∧
    (∀ p q, (p, q) ≠ (0, 0) → mat u κa p q = mat s κa p q) ∧
    u.outputs = s.outputs ∧ u.cost = s.cost + (i * B + j)
  have hst : ∀ i j u κ x v, (κ = w ∨ κ = w+1) → Inv i j u → Inv i j (setArr u κ x v) := by
    intro i j u κ x v hκ ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨(agreeI_setArr u κ x v (Kw w) (by simp only [Kw]; omega)).trans h1 (fun _ h => h),
      h2, by rw [mat_setArr]; exact h3, fun p q h => by rw [mat_setArr]; exact h4 p q h, h5,
      by simpa using h6⟩
  have h0 : Inv 0 0 s := ⟨MAC.agreeI_self _ _, AgreeR.refl _ _, by simp, fun _ _ _ => rfl, rfl, by simp⟩
  have hB : ∀ i u, Inv i 0 u → b.eval n u.indices = B := fun i u hu => (hs b (by simp)) _ hu.1
  have hrow : ∀ i < A, ∀ u, Inv i B u → Inv (i+1) 0 u := by
    intro i _ u ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨h1, h2, ?_, h4, h5, ?_⟩
    · rw [h3, Finset.sum_range_succ (fun p => ∑ q ∈ range B, X p q)]; simp
    · rw [h6]; ring
  have hbody : ∀ i < A, ∀ j < B, ∀ u, Inv i j u →
      arr u w 0 = i → arr u w 1 = A → arr u (w+1) 0 = j → arr u (w+1) 1 = B →
      ∃ v, Runs n inp (.add (IE.fa κacc lit0 lit0) (IE.fa κacc lit0 lit0) (IE.fa κX (ci w) (cj w))) u v ∧
        Inv i (j+1) v ∧ arr v w 0 = i ∧ arr v w 1 = A ∧ arr v (w+1) 0 = j ∧ arr v (w+1) 1 = B := by
    intro i hi j hj u ⟨h1, h2, h3, h4, h5, h6⟩ hu0 hu1 hv0 hv1
    have := runs_add (n := n) (inp := inp) κacc lit0 lit0 κacc lit0 lit0 κX (ci w) (cj w) u
    unfold arr at hu0 hv0
    simp only [MAC.eval_ci, MAC.eval_cj, MAC.eval_lit0, hu0, hv0,
      MAC.stab_eq (hs κacc (by simp)) h1, MAC.stab_eq (hs κX (by simp)) h1] at this
    rw [h2.mat κx (by simpa using Ne.symm hne)] at this
    refine ⟨_, this, ⟨h1, (agreeR_setMat u κa 0 0 _ (· = κa) rfl).trans h2 (fun _ h => h), ?_, ?_, h5, ?_⟩,
      hu0, hu1, hv0, hv1⟩
    · rw [mat_charge, mat_setMat, if_pos ⟨rfl, rfl, rfl⟩, h3, Finset.sum_range_succ]; ring
    · intro p q hpq
      simp only [mat_charge, mat_setMat]
      rw [if_neg (by rintro ⟨-, rfl, rfl⟩; exact hpq rfl)]; exact h4 p q hpq
    · simp only [charge_cost, setMat_cost, h6]; ring
  obtain ⟨t, ht, h1, h2, h3, h4, h5, h6⟩ :=
    for2_gen w (w+1) a b _ s Inv (by omega) hst h0 hB hrow hbody
  refine ⟨t, ht, by rw [h3]; simp only [Finset.sum_range_zero, add_zero]; rfl, h4, MAC.eff_of hw h2 h1 h5, by rw [h6]; ring⟩

theorem mmulN_spec (w : ℕ) (κZ κX κY κT a b c : IndexExpr) (s : MachineState F) (hw : 10 ≤ w)
    (hs : ∀ e ∈ [κZ, κX, κY, κT, a, b, c], Stab (Kw w) n s.indices e)
    (hne : κZ.eval n s.indices ≠ κX.eval n s.indices ∧ κZ.eval n s.indices ≠ κY.eval n s.indices ∧
      κT.eval n s.indices ≠ κX.eval n s.indices ∧ κT.eval n s.indices ≠ κY.eval n s.indices ∧
      κT.eval n s.indices ≠ κZ.eval n s.indices) :
    ∃ t, Runs n inp (mmulN w κZ κX κY κT a b c) s t ∧
      (∀ p q, mat t (κZ.eval n s.indices) p q =
        if p < a.eval n s.indices ∧ q < c.eval n s.indices
        then ∑ k ∈ range (b.eval n s.indices), mat s (κX.eval n s.indices) p k * mat s (κY.eval n s.indices) k q
        else mat s (κZ.eval n s.indices) p q) ∧
      Eff (fun κ => κ = κZ.eval n s.indices ∨ κ = κT.eval n s.indices) (Kw w) s t ∧
      t.cost = s.cost + 2 * (a.eval n s.indices * b.eval n s.indices * c.eval n s.indices) := by
  obtain ⟨hzx, hzy, htx, hty, htz⟩ := hne
  set κz := κZ.eval n s.indices
  set κx := κX.eval n s.indices
  set κy := κY.eval n s.indices
  set κt := κT.eval n s.indices
  set B := b.eval n s.indices
  have sZ := hs κZ (by simp); have sX := hs κX (by simp); have sY := hs κY (by simp)
  have sT := hs κT (by simp); have sb := hs b (by simp)
  let X : ℕ → ℕ → F := fun p q => mat s κx p q
  let Y : ℕ → ℕ → F := fun p q => mat s κy p q
  let body2 : AlgebraicProgram F :=
    .sequence (.mul (IE.fa κT lit0 lit0) (IE.fa κX (ci w) (ck w)) (IE.fa κY (ck w) (cj w)))
      (.add (IE.fa κZ (ci w) (cj w)) (IE.fa κZ (ci w) (cj w)) (IE.fa κT lit0 lit0))
  obtain ⟨t, ht, hZ, hR, hI, hout, hc⟩ := MAC.loop2W (inp := inp) w a c
    (.sequence (.constant (IE.fa κZ (ci w) (cj w)) 0) (forLoop (w+2) b body2)) s κz 0 0 (· = κt)
    (fun p q => ∑ k ∈ range B, X p k * Y k q) (2 * B) (hs a (by simp)) (hs c (by simp)) (by
      intro i hi j hj u hIu hRu h0 h1 houtu
      unfold arr at h0 h1
      have r1 := runs_const (n := n) (inp := inp) κZ (ci w) (cj w) (0 : F) u
      rw [MAC.stab_eq sZ hIu, MAC.eval_ci, MAC.eval_cj, h0, h1] at r1
      let Inv2 : ℕ → MachineState F → Prop := fun k x =>
        AgreeI (· = w+2) x.indices u.indices ∧
        AgreeR (fun κ => κ = κz ∨ κ = κt) x.registers u.registers ∧
        mat x κz i j = ∑ l ∈ range k, X i l * Y l j ∧
        (∀ p q, ¬ (p = i ∧ q = j) → mat x κz p q = mat u κz p q) ∧
        x.outputs = u.outputs ∧ x.cost = u.cost + 2 * k
      have hst2 : ∀ k x z v, Inv2 k x → Inv2 k (setArr x (w+2) z v) := by
        intro k x z v ⟨g1, g2, g3, g4, g5, g6⟩
        exact ⟨(agreeI_setArr x (w+2) z v (· = w+2) rfl).trans g1 (fun _ h => h), g2,
          by rw [mat_setArr]; exact g3, fun p q h => by rw [mat_setArr]; exact g4 p q h, g5,
          by simpa using g6⟩
      have h02 : Inv2 0 (setMat u κz i j 0) := by
        refine ⟨MAC.agreeI_self _ _, agreeR_setMat u κz i j 0 _ (Or.inl rfl), by simp, ?_, rfl, by simp⟩
        intro p q h; rw [mat_setMat, if_neg (by tauto)]
      have hb2 : ∀ k < b.eval n (setMat u κz i j 0).indices, ∀ x, Inv2 k x → arr x (w+2) 0 = k →
          arr x (w+2) 1 = b.eval n (setMat u κz i j 0).indices →
          ∃ v, Runs n inp body2 x v ∧ Inv2 (k+1) v ∧ arr v (w+2) 0 = k ∧
            arr v (w+2) 1 = b.eval n (setMat u κz i j 0).indices := by
        intro k hk x ⟨g1, g2, g3, g4, g5, g6⟩ hx0 hx1
        have hIx : AgreeI (Kw w) x.indices s.indices :=
          g1.trans hIu (fun κ h => by show w ≤ κ ∧ κ < w + 4; omega)
        have hRx : AgreeR (fun κ => κ = κz ∨ κ = κt) x.registers s.registers :=
          g2.trans (hRu.mono (fun κ h => by tauto)) (fun _ h => h)
        have ei : x.indices (iaddr w 0) = i := by
          have := g1.arr w (by omega) 0; unfold arr at this; rw [this, h0]
        have ej : x.indices (iaddr (w+1) 0) = j := by
          have := g1.arr (w+1) (by omega) 0; unfold arr at this; rw [this, h1]
        unfold arr at hx0
        have r2 := runs_mul (n := n) (inp := inp) κT lit0 lit0 κX (ci w) (ck w) κY (ck w) (cj w) x
        simp only [MAC.eval_ci, MAC.eval_cj, MAC.eval_ck, MAC.eval_lit0, ei, ej, hx0,
          MAC.stab_eq sT hIx, MAC.stab_eq sX hIx, MAC.stab_eq sY hIx] at r2
        rw [hRx.mat κx (by tauto), hRx.mat κy (by tauto)] at r2
        set x2 := charge (setMat x κt 0 0 (X i k * Y k j)) 1 0 with hx2
        have r3 := runs_add (n := n) (inp := inp) κZ (ci w) (cj w) κZ (ci w) (cj w) κT lit0 lit0 x2
        have hx2i : x2.indices = x.indices := rfl
        simp only [hx2i, MAC.eval_ci, MAC.eval_cj, MAC.eval_lit0, ei, ej,
          MAC.stab_eq sT hIx, MAC.stab_eq sZ hIx] at r3
        have m1 : mat x2 κz i j = mat x κz i j := by
          rw [hx2, mat_charge, mat_setMat, if_neg (by tauto)]
        have m2 : mat x2 κt 0 0 = X i k * Y k j := by
          rw [hx2, mat_charge, mat_setMat, if_pos ⟨rfl, rfl, rfl⟩]
        rw [m1, m2] at r3
        refine ⟨_, Runs.seq r2 r3, ⟨g1, ?_, ?_, ?_, g5, ?_⟩, hx0, hx1⟩
        · exact (agreeR_setMat _ _ _ _ _ _ (Or.inl rfl)).trans
            ((agreeR_setMat _ _ _ _ _ _ (Or.inr rfl)).trans g2 (fun _ h => h)) (fun _ h => h)
        · rw [mat_charge, mat_setMat, if_pos ⟨rfl, rfl, rfl⟩, g3, Finset.sum_range_succ]
        · intro p q h
          rw [mat_charge, mat_setMat, if_neg (by tauto), hx2, mat_charge, mat_setMat,
            if_neg (by intro h; first | exact htz h.1 | exact htz h.1.symm)]
          exact g4 p q h
        · simp only [charge_cost, setMat_cost, hx2, g6]; ring
      have hbI : b.eval n (setMat u κz i j 0).indices = B := MAC.stab_eq sb hIu
      obtain ⟨v, hv, ⟨g1, g2, g3, g4, g5, g6⟩⟩ := for1_gen (w+2) b body2 _ Inv2 hst2 h02 hb2
      rw [hbI] at g3 g6
      refine ⟨v, Runs.seq r1 hv, g1.mono (fun κ h => Or.inl h), g2, fun p q => ?_, g5, g6⟩
      by_cases hpq : p = i ∧ q = j
      · obtain ⟨rfl, rfl⟩ := hpq; rw [if_pos ⟨rfl, rfl⟩, g3]
      · rw [if_neg (by simpa using hpq)]; exact g4 p q hpq)
  refine ⟨t, ht, fun p q => by rw [hZ p q]; simp only [Nat.zero_le, zero_add, true_and, Nat.sub_zero]; rfl,
    MAC.eff_of hw hR hI hout, by rw [hc]; ring⟩

theorem moutput_spec (w : ℕ) (κZ a b : IndexExpr) (s : MachineState F) (hw : 10 ≤ w)
    (hs : ∀ e ∈ [κZ, a, b], Stab (Kw w) n s.indices e) :
    ∃ t, Runs n inp (moutput w κZ a b) s t ∧
      t.outputs = s.outputs ++ (List.ofFn fun i : Fin (a.eval n s.indices) =>
        List.ofFn fun j : Fin (b.eval n s.indices) => mat s (κZ.eval n s.indices) i j).flatten ∧
      t.registers = s.registers ∧ AgreeI (Kw w) t.indices s.indices ∧ t.cost = s.cost := by
  set κz := κZ.eval n s.indices
  set A := a.eval n s.indices
  set B := b.eval n s.indices
  let X : ℕ → ℕ → F := fun p q => mat s κz p q
  let pre : ℕ → ℕ → List F := fun i j =>
    ((List.range i).map fun p => (List.range B).map fun q => X p q).flatten ++ (List.range j).map (X i)
  let Inv : ℕ → ℕ → MachineState F → Prop := fun i j u =>
    u.registers = s.registers ∧ AgreeI (Kw w) u.indices s.indices ∧
    u.outputs = s.outputs ++ pre i j ∧ u.cost = s.cost
  have hst : ∀ i j u κ x v, (κ = w ∨ κ = w+1) → Inv i j u → Inv i j (setArr u κ x v) := by
    intro i j u κ x v hκ ⟨h1, h2, h3, h4⟩
    exact ⟨h1, (agreeI_setArr u κ x v (Kw w) (by simp only [Kw]; omega)).trans h2 (fun _ h => h),
      h3, by simpa using h4⟩
  have h0 : Inv 0 0 s := ⟨rfl, MAC.agreeI_self _ _, by simp [pre], rfl⟩
  have hB : ∀ i u, Inv i 0 u → b.eval n u.indices = B := fun i u hu => (hs b (by simp)) _ hu.2.1
  have hrow : ∀ i < A, ∀ u, Inv i B u → Inv (i+1) 0 u := by
    intro i _ u ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, ?_, h4⟩
    rw [h3]; simp [pre, List.range_succ]
  have hbody : ∀ i < A, ∀ j < B, ∀ u, Inv i j u →
      arr u w 0 = i → arr u w 1 = A → arr u (w+1) 0 = j → arr u (w+1) 1 = B →
      ∃ v, Runs n inp (.output (IE.fa κZ (ci w) (cj w))) u v ∧
        Inv i (j+1) v ∧ arr v w 0 = i ∧ arr v w 1 = A ∧ arr v (w+1) 0 = j ∧ arr v (w+1) 1 = B := by
    intro i hi j hj u ⟨h1, h2, h3, h4⟩ hu0 hu1 hv0 hv1
    have := runs_output (n := n) (inp := inp) κZ (ci w) (cj w) u
    unfold arr at hu0 hv0
    simp only [MAC.eval_ci, MAC.eval_cj, hu0, hv0, MAC.stab_eq (hs κZ (by simp)) h2] at this
    refine ⟨_, this, ⟨h1, h2, ?_, h4⟩, hu0, hu1, hv0, hv1⟩
    have hm : mat u (κZ.eval n s.indices) i j = X i j := by simp only [X, mat, h1]; rfl
    simp only [h3, hm, pre, List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc]
  obtain ⟨t, ht, h1, h2, h3, h4⟩ := for2_gen w (w+1) a b _ s Inv (by omega) hst h0 hB hrow hbody
  refine ⟨t, ht, ?_, h1, h2, h4⟩
  rw [h3]; congr 1; simp only [pre, List.range_zero, List.map_nil, List.append_nil]
  have key : ∀ {α : Type _} (m : ℕ) (g : ℕ → α), List.ofFn (fun i : Fin m => g i) = (List.range m).map g := by
    intro α m g; rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]; rfl
  rw [key A (fun i => List.ofFn fun j : Fin B => mat s κz i j)]
  exact congrArg List.flatten (List.map_congr_left (fun i _ => (key B (fun j => mat s κz i j)).symm))

theorem minput_spec (w : ℕ) (κZ a : IndexExpr) (s : MachineState F) (hw : 10 ≤ w)
    (hs : ∀ e ∈ [κZ, a], Stab (Kw w) n s.indices e) :
    ∃ t, Runs n inp (minput w κZ a) s t ∧
      (∀ p q, mat t (κZ.eval n s.indices) p q =
        if p < a.eval n s.indices ∧ q < a.eval n s.indices
        then inp.getD (p * a.eval n s.indices + q) 0 else mat s (κZ.eval n s.indices) p q) ∧
      Eff (· = κZ.eval n s.indices) (Kw w) s t ∧ t.cost = s.cost := by
  obtain ⟨t, ht, hZ, hE, hc⟩ := MAC.loop2_one (inp := inp) w hw a a
    (.input (IE.fa κZ (ci w) (cj w)) (.add (.mul (ci w) a) (cj w)))
    s (κZ.eval n s.indices) 0 0
    (fun i j => inp.getD (i * a.eval n s.indices + j) 0) 0
    (hs a (by simp)) (hs a (by simp)) (by
      intro i hi j hj u hI hR h0 h1
      unfold arr at h0 h1
      have := runs_input (n := n) (inp := inp) κZ (ci w) (cj w) (.add (.mul (ci w) a) (cj w)) u
      simp only [IndexExpr.eval, MAC.eval_ci, MAC.eval_cj, h0, h1,
        MAC.stab_eq (hs κZ (by simp)) hI, MAC.stab_eq (hs a (by simp)) hI] at this
      simpa only [Nat.add_zero, MAC.charge_zero] using this)
  refine ⟨t, ht, fun p q => by rw [hZ p q]; simp, hE, by simp [hc]⟩

end Specs
end OPS
end

section
set_option autoImplicit false
open Finset
namespace OPS
open OddPermSum.Evaluation

noncomputable def rmK (Cₘ : ℝ) (nₘ : ℕ) : ℝ := 8 * (Cₘ + 1) + 2 * ((max 1 nₘ : ℕ) : ℝ)

namespace RX
def pv (κ i : ℕ) : IndexExpr := IE.ri (.literal κ) (.literal i)
def min2 (x y : IndexExpr) : IndexExpr := .sub x (.sub x y)
def cdiv (x y : IndexExpr) : IndexExpr := .div (.add x (.sub y (.literal 1))) y

@[simp] theorem pv_eval {F : Type*} (n : ℕ) (x : MachineState F) (κ i : ℕ) :
    (pv κ i).eval n x.indices = arr x κ i := by simp [pv, arr, IndexExpr.eval]
@[simp] theorem min2_eval (n : ℕ) (r : ℕ → ℕ) (x y : IndexExpr) :
    (min2 x y).eval n r = min (x.eval n r) (y.eval n r) := by
  simp only [min2, IndexExpr.eval]; omega
@[simp] theorem cdiv_eval (n : ℕ) (r : ℕ → ℕ) (x y : IndexExpr) :
    (cdiv x y).eval n r = (x.eval n r + (y.eval n r - 1)) / y.eval n r := by
  simp only [cdiv, IndexExpr.eval]

theorem stab_pv {n : ℕ} {r0 : ℕ → ℕ} {lo κ i : ℕ} (h : κ < lo) :
    Stab (fun k => lo ≤ k ∧ k < lo + 4) n r0 (pv κ i) :=
  Stab.ri (by omega) (Stab.lit _)

def setI (w i : ℕ) (e : IndexExpr) {F : Type*} : AlgebraicProgram F :=
  .setIndex (IE.ia (.literal w) (.literal i)) e

def setup {F : Type*} (w : ℕ) (κZ κX κY a b c : IndexExpr) : AlgebraicProgram F :=
  .sequence (setI w 0 κZ) <| .sequence (setI w 1 κX) <| .sequence (setI w 2 κY) <|
  .sequence (setI w 3 a) <| .sequence (setI w 4 b) <| .sequence (setI w 5 c) <|
  .sequence (setI w 6 (min2 (min2 (pv w 3) (pv w 4)) (pv w 5))) <|
  .sequence (setI w 7 (cdiv (pv w 3) (pv w 6))) <|
  .sequence (setI w 8 (cdiv (pv w 4) (pv w 6))) <|
  setI w 9 (cdiv (pv w 5) (pv w 6))

section
variable {F : Type*} [Field F] [DecidableEq F]

noncomputable def inner (M : AlgebraicProgram F) (w sf : ℕ) : AlgebraicProgram F :=
  let σ := pv w 6
  let bi := pv (w+1) 0
  let bj := pv (w+2) 0
  let bk := pv (w+3) 0
  let ra := min2 σ (.sub (pv w 3) (.mul bi σ))
  let rb := min2 σ (.sub (pv w 4) (.mul bk σ))
  let rc := min2 σ (.sub (pv w 5) (.mul bj σ))
  .sequence (mfill (w+4) (.literal sf) σ σ 0) <|
  .sequence (mcopy (w+4) (.literal sf) (pv w 1) ra rb lit0 lit0 (.mul bi σ) (.mul bk σ)) <|
  .sequence (mfill (w+4) (.literal (sf+1)) σ σ 0) <|
  .sequence (mcopy (w+4) (.literal (sf+1)) (pv w 2) rb rc lit0 lit0 (.mul bk σ) (.mul bj σ)) <|
  .sequence (mcall M (w+4) (sf+2) sf (sf+1) σ) <|
  .sequence (mzip .add (w+4) (.literal (sf+4)) (.literal (sf+3)) (.literal (sf+2)) σ σ) <|
  mcopy (w+4) (.literal (sf+3)) (.literal (sf+4)) σ σ lit0 lit0 lit0 lit0

noncomputable def blockBody (M : AlgebraicProgram F) (w sf : ℕ) : AlgebraicProgram F :=
  let σ := pv w 6
  let bi := pv (w+1) 0
  let bj := pv (w+2) 0
  let ra := min2 σ (.sub (pv w 3) (.mul bi σ))
  let rc := min2 σ (.sub (pv w 5) (.mul bj σ))
  .sequence (mfill (w+4) (.literal (sf+3)) σ σ 0) <|
  .sequence (forLoop (w+3) (pv w 8) (inner M w sf)) <|
  mcopy (w+4) (pv w 0) (.literal (sf+3)) ra rc (.mul bi σ) (.mul bj σ) lit0 lit0

noncomputable def blocks (M : AlgebraicProgram F) (w sf : ℕ) : AlgebraicProgram F :=
  loop2 (w+1) (pv w 7) (pv w 9) (blockBody M w sf)

noncomputable def core (M : AlgebraicProgram F) (nₘ w sf : ℕ) : AlgebraicProgram F :=
  .branch (.less (.literal 0) (pv w 6))
    (.branch (.less (pv w 6) (.literal (max 1 nₘ)))
      (mmulN (w+4) (pv w 0) (pv w 1) (pv w 2) (.literal sf) (pv w 3) (pv w 4) (pv w 5))
      (blocks M w sf))
    (mfill (w+4) (pv w 0) (pv w 3) (pv w 5) 0)
end
end RX

section
variable {F : Type*} [Field F] [DecidableEq F]
noncomputable def rectMul (M : AlgebraicProgram F) (nₘ : ℕ) (w sf : ℕ)
    (κZ κX κY a b c : IndexExpr) : AlgebraicProgram F :=
  .sequence (RX.setup w κZ κX κY a b c) (RX.core M nₘ w sf)
end

namespace RX
section
variable {F : Type*} [Field F] [DecidableEq F] {n : ℕ} {inp : List F}

theorem setup_spec (w : ℕ) (κZ κX κY a b c : IndexExpr) (s : MachineState F) (hw : 10 ≤ w)
    (hs : ∀ e ∈ [κZ, κX, κY, a, b, c], Stab (fun κ => w ≤ κ) n s.indices e) :
    ∃ s1, Runs n inp (setup w κZ κX κY a b c) s s1 ∧
      Eff (fun _ => False) (fun κ => κ = w) s s1 ∧ s1.cost = s.cost ∧
      arr s1 w 0 = κZ.eval n s.indices ∧ arr s1 w 1 = κX.eval n s.indices ∧
      arr s1 w 2 = κY.eval n s.indices ∧ arr s1 w 3 = a.eval n s.indices ∧
      arr s1 w 4 = b.eval n s.indices ∧ arr s1 w 5 = c.eval n s.indices ∧
      arr s1 w 6 = min (min (a.eval n s.indices) (b.eval n s.indices)) (c.eval n s.indices) ∧
      arr s1 w 7 = (a.eval n s.indices + (arr s1 w 6 - 1)) / arr s1 w 6 ∧
      arr s1 w 8 = (b.eval n s.indices + (arr s1 w 6 - 1)) / arr s1 w 6 ∧
      arr s1 w 9 = (c.eval n s.indices + (arr s1 w 6 - 1)) / arr s1 w 6 := by
  simp only [List.forall_mem_cons, List.forall_mem_nil, and_true] at hs
  obtain ⟨hZ, hX, hY, ha, hb, hc, -⟩ := hs
  have hwc : w ≠ KCTR := by unfold KCTR; omega
  have step : ∀ (u : MachineState F) (i : ℕ) (e : IndexExpr),
      Eff (fun _ => False) (fun κ => κ = w) s u → AgreeI (fun κ => κ = w) u.indices s.indices →
      Runs n inp (setI w i e) u (setArr u w i (e.eval n u.indices)) ∧
      Eff (fun _ => False) (fun κ => κ = w) s (setArr u w i (e.eval n u.indices)) ∧
      AgreeI (fun κ => κ = w) (setArr u w i (e.eval n u.indices)).indices s.indices := by
    intro u i e hu hag
    refine ⟨runs_setI _ _ _ u, ?_, ?_⟩
    · exact (hu.trans (Eff.setArr u w i _ hwc)).mono (fun _ h => by tauto) (fun _ h => by tauto)
    · exact (agreeI_setArr u w i _ (fun κ => κ = w) rfl).trans hag (fun _ h => h)
  have ev : ∀ (u : MachineState F) (e : IndexExpr), Stab (fun κ => w ≤ κ) n s.indices e →
      AgreeI (fun κ => κ = w) u.indices s.indices → e.eval n u.indices = e.eval n s.indices :=
    fun u e he hag => he _ (hag.mono (fun κ h => by omega))
  obtain ⟨r0, e0, g0⟩ := step s 0 κZ (Eff.refl s |>.mono (fun _ h => h) (fun _ h => h.elim)) (AgreeI.refl _ _)
  set u0 := setArr s w 0 (κZ.eval n s.indices)
  obtain ⟨r1, e1, g1⟩ := step u0 1 κX e0 g0
  rw [ev u0 κX hX g0] at r1 e1 g1
  set u1 := setArr u0 w 1 (κX.eval n s.indices)
  obtain ⟨r2, e2, g2⟩ := step u1 2 κY e1 g1
  rw [ev u1 κY hY g1] at r2 e2 g2
  set u2 := setArr u1 w 2 (κY.eval n s.indices)
  obtain ⟨r3, e3, g3⟩ := step u2 3 a e2 g2
  rw [ev u2 a ha g2] at r3 e3 g3
  set u3 := setArr u2 w 3 (a.eval n s.indices)
  obtain ⟨r4, e4, g4⟩ := step u3 4 b e3 g3
  rw [ev u3 b hb g3] at r4 e4 g4
  set u4 := setArr u3 w 4 (b.eval n s.indices)
  obtain ⟨r5, e5, g5⟩ := step u4 5 c e4 g4
  rw [ev u4 c hc g4] at r5 e5 g5
  set u5 := setArr u4 w 5 (c.eval n s.indices)
  have v6 : (min2 (min2 (pv w 3) (pv w 4)) (pv w 5)).eval n u5.indices =
      min (min (a.eval n s.indices) (b.eval n s.indices)) (c.eval n s.indices) := by
    simp only [min2_eval, pv_eval]; simp [u5, u4, u3, u2, u1, u0, arr_setArr]
  obtain ⟨r6, e6, g6⟩ := step u5 6 (min2 (min2 (pv w 3) (pv w 4)) (pv w 5)) e5 g5
  rw [v6] at r6 e6 g6
  set σ := min (min (a.eval n s.indices) (b.eval n s.indices)) (c.eval n s.indices)
  set u6 := setArr u5 w 6 σ
  have v7 : (cdiv (pv w 3) (pv w 6)).eval n u6.indices = (a.eval n s.indices + (σ - 1)) / σ := by
    simp only [cdiv_eval, pv_eval]; simp [u6, u5, u4, u3, u2, u1, u0, arr_setArr]
  obtain ⟨r7, e7, g7⟩ := step u6 7 (cdiv (pv w 3) (pv w 6)) e6 g6
  rw [v7] at r7 e7 g7
  set u7 := setArr u6 w 7 ((a.eval n s.indices + (σ - 1)) / σ)
  have v8 : (cdiv (pv w 4) (pv w 6)).eval n u7.indices = (b.eval n s.indices + (σ - 1)) / σ := by
    simp only [cdiv_eval, pv_eval]; simp [u7, u6, u5, u4, u3, u2, u1, u0, arr_setArr]
  obtain ⟨r8, e8, g8⟩ := step u7 8 (cdiv (pv w 4) (pv w 6)) e7 g7
  rw [v8] at r8 e8 g8
  set u8 := setArr u7 w 8 ((b.eval n s.indices + (σ - 1)) / σ)
  have v9 : (cdiv (pv w 5) (pv w 6)).eval n u8.indices = (c.eval n s.indices + (σ - 1)) / σ := by
    simp only [cdiv_eval, pv_eval]; simp [u8, u7, u6, u5, u4, u3, u2, u1, u0, arr_setArr]
  obtain ⟨r9, e9, g9⟩ := step u8 9 (cdiv (pv w 5) (pv w 6)) e8 g8
  rw [v9] at r9 e9 g9
  set u9 := setArr u8 w 9 ((c.eval n s.indices + (σ - 1)) / σ)
  refine ⟨u9, ?_, e9, rfl, ?_⟩
  · unfold setup
    exact r0.seq (r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq (r7.seq (r8.seq r9))))))))
  · simp [u9, u8, u7, u6, u5, u4, u3, u2, u1, u0, arr_setArr]
end

section
variable {F : Type*} [Field F]
def Xb (X0 : ℕ → ℕ → F) (A B σ bi t i l : ℕ) : F :=
  if bi*σ + i < A ∧ t*σ + l < B then X0 (bi*σ+i) (t*σ+l) else 0
def Yb (Y0 : ℕ → ℕ → F) (B C σ bj t l j : ℕ) : F :=
  if t*σ + l < B ∧ bj*σ + j < C then Y0 (t*σ+l) (bj*σ+j) else 0
def accV (X0 Y0 : ℕ → ℕ → F) (A B C σ bi bj k i j : ℕ) : F :=
  ∑ t ∈ range k, ∑ l ∈ range σ, Xb X0 A B σ bi t i l * Yb Y0 B C σ bj t l j

def Cx (w : ℕ) (x : MachineState F) (Zk Xk Yk A B C σ nA nB nC : ℕ) : Prop :=
  arr x w 0 = Zk ∧ arr x w 1 = Xk ∧ arr x w 2 = Yk ∧ arr x w 3 = A ∧ arr x w 4 = B ∧
  arr x w 5 = C ∧ arr x w 6 = σ ∧ arr x w 7 = nA ∧ arr x w 8 = nB ∧ arr x w 9 = nC

theorem Cx.of_eff {w : ℕ} {x t : MachineState F} {Zk Xk Yk A B C σ nA nB nC : ℕ}
    {KF KI : ℕ → Prop} (e : Eff KF KI x t) (hKI : ¬ KI w) (h : Cx w x Zk Xk Yk A B C σ nA nB nC) :
    Cx w t Zk Xk Yk A B C σ nA nB nC := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [e.frI w hKI] <;> assumption
end

def KIi (w : ℕ) : ℕ → Prop := fun κ => (w+4 ≤ κ ∧ κ < w+8) ∨ κ = KCTR ∨ κ = KDIM ∨ κ = KOCT
def KFs (sf : ℕ) : ℕ → Prop := fun κ => sf ≤ κ ∨ κ = KBUF ∨ κ = KOBUF

section
variable {F : Type*} [Field F] [DecidableEq F] {n : ℕ} {inp : List F}

theorem effc {KF KI KF' KI' : ℕ → Prop} {x t u : MachineState F} (h1 : Eff KF KI x t)
    (h2 : Eff KF' KI' t u) (hF : ∀ κ, KF' κ → KF κ) (hI : ∀ κ, KI' κ → KI κ) : Eff KF KI x u :=
  (h1.trans h2).mono (fun κ h => h.elim id (hF κ)) (fun κ h => h.elim id (hI κ))

theorem stab_pvK {n : ℕ} {r0 : ℕ → ℕ} {lo κ i : ℕ} (h : κ < lo) : Stab (Kw lo) n r0 (pv κ i) :=
  Stab.ri (by unfold Kw; omega) (Stab.lit _)
theorem stab_min2 {K : ℕ → Prop} {n : ℕ} {r0 : ℕ → ℕ} {x y : IndexExpr} (hx : Stab K n r0 x)
    (hy : Stab K n r0 y) : Stab K n r0 (min2 x y) := Stab.sub hx (Stab.sub hx hy)

theorem effM {w sf m : ℕ} {r : ℕ → ℕ} {x t : MachineState F}
    (e : Eff (· = (IndexExpr.literal m).eval n r) (Kw (w+4)) x t) (hm : sf ≤ m) :
    Eff (KFs sf) (KIi w) x t :=
  e.mono (fun κ h => Or.inl (by simp only [IndexExpr.eval] at h; omega))
    (fun κ h => Or.inl (by unfold Kw at h; omega))

theorem inner_step (M : AlgebraicProgram F) {ω Cₘ : ℝ} {nₘ : ℕ} (hM : MultipliesWithin M ω Cₘ nₘ)
    (w sf : ℕ) (hw : 10 ≤ w) (hsf : 10 ≤ sf)
    (Zk Xk Yk A B C σ nA nB nC bi bj k : ℕ) (X0 Y0 : ℕ → ℕ → F)
    (hσ : max 1 nₘ ≤ σ)
    (hXk : Xk < sf) (hYk : Yk < sf) (hXb : Xk ≠ KBUF ∧ Xk ≠ KOBUF) (hYb : Yk ≠ KBUF ∧ Yk ≠ KOBUF)
    (x : MachineState F)
    (hc : Cx w x Zk Xk Yk A B C σ nA nB nC)
    (hbi : arr x (w+1) 0 = bi) (hbj : arr x (w+2) 0 = bj) (hk : arr x (w+3) 0 = k)
    (hX : ∀ p q, mat x Xk p q = X0 p q) (hY : ∀ p q, mat x Yk p q = Y0 p q)
    (hacc : ∀ i < σ, ∀ j < σ, mat x (sf+3) i j = accV X0 Y0 A B C σ bi bj k i j)
    (hfr : Fresh x) :
    ∃ y, Runs n inp (inner M w sf) x y ∧ Eff (KFs sf) (KIi w) x y ∧
      (∀ i < σ, ∀ j < σ, mat y (sf+3) i j = accV X0 Y0 A B C σ bi bj (k+1) i j) ∧
      (y.cost : ℝ) ≤ x.cost + (Cₘ * (σ : ℝ) ^ ω + (σ : ℝ) ^ 2) := by
  have hKI : ∀ κ, Kw (w+4) κ → KIi w κ := fun κ h => Or.inl (by unfold Kw at h; omega)
  have nI : ∀ j, j < 4 → ¬ KIi w (w + j) := by
    intro j hj h; unfold KIi KCTR KDIM KOCT at h; omega
  have ctx : ∀ u : MachineState F, Eff (KFs sf) (KIi w) x u →
      arr u w 1 = Xk ∧ arr u w 2 = Yk ∧ arr u w 3 = A ∧ arr u w 4 = B ∧ arr u w 5 = C ∧
      arr u w 6 = σ ∧ arr u (w+1) 0 = bi ∧ arr u (w+2) 0 = bj ∧ arr u (w+3) 0 = k := by
    intro u e
    obtain ⟨-, h1, h2, h3, h4, h5, h6, -, -, -⟩ := hc
    have f0 : ∀ i, arr u w i = arr x w i := e.frI w (by simpa using nI 0 (by omega))
    refine ⟨by rw [f0]; exact h1, by rw [f0]; exact h2, by rw [f0]; exact h3, by rw [f0]; exact h4,
      by rw [f0]; exact h5, by rw [f0]; exact h6, by rw [e.frI (w+1) (nI 1 (by omega))]; exact hbi,
      by rw [e.frI (w+2) (nI 2 (by omega))]; exact hbj, by rw [e.frI (w+3) (nI 3 (by omega))]; exact hk⟩
  have nF : ∀ κ, κ < sf → κ ≠ KBUF → κ ≠ KOBUF → ¬ KFs sf κ := by
    intro κ h1 h2 h3 h; unfold KFs at h; omega

  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := ctx x (Eff.refl x |>.mono (fun _ h => h.elim) (fun _ h => h.elim))
  obtain ⟨t1, r1, d1, e1, c1⟩ := mfill_spec (n := n) (inp := inp) (w+4) (.literal sf) (pv w 6) (pv w 6)
    (0 : F) x (by omega) (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (repeat' first | exact Stab.lit _ | exact stab_pvK (by omega) | apply stab_min2 | apply Stab.sub | apply Stab.mul))
  simp only [IndexExpr.eval, pv_eval, q6] at d1 c1
  have E1 : Eff (KFs sf) (KIi w) x t1 := effM e1 le_rfl

  obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9⟩ := ctx t1 E1
  obtain ⟨t2, r2, d2, e2, c2⟩ := mcopy_spec (n := n) (inp := inp) (w+4) (.literal sf) (pv w 1)
    (min2 (pv w 6) (.sub (pv w 3) (.mul (pv (w+1) 0) (pv w 6))))
    (min2 (pv w 6) (.sub (pv w 4) (.mul (pv (w+3) 0) (pv w 6)))) lit0 lit0
    (.mul (pv (w+1) 0) (pv w 6)) (.mul (pv (w+3) 0) (pv w 6)) t1 (by omega) (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (repeat' first | exact Stab.lit _ | exact stab_pvK (by omega) | apply stab_min2 | apply Stab.sub | apply Stab.mul))
    (by simp only [IndexExpr.eval, pv_eval, u1]; omega)
  simp only [IndexExpr.eval, pv_eval, min2_eval, lit0, u1, u3, u4, u6, u7, u9] at d2 c2
  have E2 : Eff (KFs sf) (KIi w) t1 t2 := effM e2 le_rfl
  have E12 := effc E1 E2 (fun _ h => h) (fun _ h => h)
  have hXt1 : ∀ p q, mat t1 Xk p q = X0 p q := fun p q => by
    rw [E1.frF Xk (nF Xk hXk hXb.1 hXb.2)]; exact hX p q
  have S2 : ∀ i < σ, ∀ l < σ, mat t2 sf i l = Xb X0 A B σ bi k i l := by
    intro i hi l hl
    rw [d2, d1, hXt1]; unfold Xb
    by_cases h : bi * σ + i < A ∧ k * σ + l < B
    · rw [if_pos (by omega), if_pos h]; congr 1 <;> omega
    · rw [if_neg (by omega), if_neg h, if_pos ⟨hi, hl⟩]

  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9⟩ := ctx t2 E12
  obtain ⟨t3, r3, d3, e3, c3⟩ := mfill_spec (n := n) (inp := inp) (w+4) (.literal (sf+1)) (pv w 6) (pv w 6)
    (0 : F) t2 (by omega) (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (repeat' first | exact Stab.lit _ | exact stab_pvK (by omega) | apply stab_min2 | apply Stab.sub | apply Stab.mul))
  simp only [IndexExpr.eval, pv_eval, v6] at d3 c3
  have E3 : Eff (KFs sf) (KIi w) t2 t3 := effM e3 (by omega)
  have E13 := effc E12 E3 (fun _ h => h) (fun _ h => h)

  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9⟩ := ctx t3 E13
  obtain ⟨t4, r4, d4, e4, c4⟩ := mcopy_spec (n := n) (inp := inp) (w+4) (.literal (sf+1)) (pv w 2)
    (min2 (pv w 6) (.sub (pv w 4) (.mul (pv (w+3) 0) (pv w 6))))
    (min2 (pv w 6) (.sub (pv w 5) (.mul (pv (w+2) 0) (pv w 6)))) lit0 lit0
    (.mul (pv (w+3) 0) (pv w 6)) (.mul (pv (w+2) 0) (pv w 6)) t3 (by omega) (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (repeat' first | exact Stab.lit _ | exact stab_pvK (by omega) | apply stab_min2 | apply Stab.sub | apply Stab.mul))
    (by simp only [IndexExpr.eval, pv_eval, w2]; omega)
  simp only [IndexExpr.eval, pv_eval, min2_eval, lit0, w2, w4, w5, w6, w8, w9] at d4 c4
  have E4 : Eff (KFs sf) (KIi w) t3 t4 := effM e4 (by omega)
  have E14 := effc E13 E4 (fun _ h => h) (fun _ h => h)
  have hYt3 : ∀ p q, mat t3 Yk p q = Y0 p q := fun p q => by
    rw [E13.frF Yk (nF Yk hYk hYb.1 hYb.2)]; exact hY p q
  have S4 : ∀ l < σ, ∀ j < σ, mat t4 (sf+1) l j = Yb Y0 B C σ bj k l j := by
    intro l hl j hj
    rw [d4, d3, hYt3]; unfold Yb
    by_cases h : k * σ + l < B ∧ bj * σ + j < C
    · rw [if_pos (by omega), if_pos h]; congr 1 <;> omega
    · rw [if_neg (by omega), if_neg h, if_pos ⟨hl, hj⟩]
  have S4X : ∀ i < σ, ∀ l < σ, mat t4 sf i l = Xb X0 A B σ bi k i l := by
    intro i hi l hl
    rw [e4.frF sf (by simp only [IndexExpr.eval]; omega), e3.frF sf (by simp only [IndexExpr.eval]; omega)]
    exact S2 i hi l hl

  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9⟩ := ctx t4 E14
  have hMr : ∀ σ' (P Q : Matrix (Fin σ') (Fin σ') F), ∃ fuel s,
      run M σ' (matrixEncoding P ++ matrixEncoding Q) fuel = some s ∧
        s.outputs = matrixEncoding (P * Q) := fun σ' P Q => by
    obtain ⟨f, s, h1, h2, _⟩ := hM.2 σ' P Q; exact ⟨f, s, h1, h2⟩
  obtain ⟨t5, r5, d5, e5, c5⟩ := mcall_spec (n := n) (inp := inp) M hMr (w+4) (sf+2) sf (sf+1) (pv w 6) t4
    (by omega) (by omega) (by unfold KBUF KOBUF; omega) (by unfold KBUF KOBUF; omega)
    (by unfold KBUF KOBUF; omega) (E14.fresh hfr)
  have hσ4 : (pv w 6).eval n t4.indices = σ := by rw [pv_eval, x6]
  have hcost5 : (mrunCost M ((pv w 6).eval n t4.indices) (toMat _ (mat t4 sf)) (toMat _ (mat t4 (sf+1))) : ℝ)
      ≤ Cₘ * (σ : ℝ) ^ ω := by
    have := mrunCost_le hM ((pv w 6).eval n t4.indices) (by rw [hσ4]; exact hσ)
      (toMat _ (mat t4 sf)) (toMat _ (mat t4 (sf+1)))
    exact this.trans_eq (by rw [hσ4])
  have E5 : Eff (KFs sf) (KIi w) t4 t5 := e5.mono
    (fun κ h => by simp only [KFs, KBUF, KOBUF] at h ⊢; omega)
    (fun κ h => by simp only [KIi] at h ⊢; omega)
  have E15 := effc E14 E5 (fun _ h => h) (fun _ h => h)
  have S5 : ∀ i < σ, ∀ j < σ, mat t5 (sf+2) i j =
      ∑ l ∈ range σ, Xb X0 A B σ bi k i l * Yb Y0 B C σ bj k l j := by
    intro i hi j hj
    rw [d5 i (by rw [hσ4]; exact hi) j (by rw [hσ4]; exact hj), hσ4]
    exact sum_congr rfl fun l hl => by rw [S4X i hi l (mem_range.1 hl), S4 l (mem_range.1 hl) j hj]
  have A5 : ∀ i j, mat t5 (sf+3) i j = mat x (sf+3) i j := by
    intro i j
    rw [e5.frF (sf+3) (by unfold KBUF KOBUF; omega), e4.frF _ (by simp only [IndexExpr.eval]; omega),
      e3.frF _ (by simp only [IndexExpr.eval]; omega), e2.frF _ (by simp only [IndexExpr.eval]; omega),
      e1.frF _ (by simp only [IndexExpr.eval]; omega)]

  obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9⟩ := ctx t5 E15
  obtain ⟨t6, r6, d6, e6, c6⟩ := mzip_spec (n := n) (inp := inp) .add (w+4) (.literal (sf+4))
    (.literal (sf+3)) (.literal (sf+2)) (pv w 6) (pv w 6) t5 (by omega) (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (repeat' first | exact Stab.lit _ | exact stab_pvK (by omega) | apply stab_min2 | apply Stab.sub | apply Stab.mul))
    (by simp only [IndexExpr.eval]; omega)
  simp only [IndexExpr.eval, pv_eval, y6] at d6 c6
  have E6 : Eff (KFs sf) (KIi w) t5 t6 := effM e6 (by omega)
  have E16 := effc E15 E6 (fun _ h => h) (fun _ h => h)

  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9⟩ := ctx t6 E16
  obtain ⟨t7, r7, d7, e7, c7⟩ := mcopy_spec (n := n) (inp := inp) (w+4) (.literal (sf+3))
    (.literal (sf+4)) (pv w 6) (pv w 6) lit0 lit0 lit0 lit0 t6 (by omega) (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (repeat' first | exact Stab.lit _ | exact stab_pvK (by omega) | apply stab_min2 | apply Stab.sub | apply Stab.mul))
    (by simp only [IndexExpr.eval]; omega)
  simp only [IndexExpr.eval, pv_eval, lit0, z6] at d7 c7
  have E7 : Eff (KFs sf) (KIi w) t6 t7 := effM e7 (by omega)
  refine ⟨t7, ?_, effc E16 E7 (fun _ h => h) (fun _ h => h), ?_, ?_⟩
  · unfold inner
    exact r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq r7)))))
  · intro i hi j hj
    rw [d7, if_pos (by omega)]
    simp only [Nat.sub_zero, Nat.add_zero]
    rw [d6, if_pos ⟨hi, hj⟩, A5, hacc i hi j hj, S5 i hi j hj]
    simp only [ZOp.eval, accV, sum_range_succ]
  · rw [c7, c6, c5, c4, c3, c2, c1]
    push_cast
    have : ((σ : ℝ)) ^ 2 = (σ : ℝ) * σ := sq _
    linarith

theorem ceil_mul_ge (A σ : ℕ) (h : 1 ≤ σ) : A ≤ (A + (σ - 1)) / σ * σ := by
  have h1 := Nat.div_add_mod (A + (σ-1)) σ
  have h2 := Nat.mod_lt (A + (σ-1)) (show σ > 0 by omega)
  rw [Nat.mul_comm] at h1
  omega

theorem sum_blocks {β : Type*} [AddCommMonoid β] (f : ℕ → β) (σ : ℕ) : ∀ N : ℕ,
    ∑ t ∈ range N, ∑ l ∈ range σ, f (t*σ + l) = ∑ m ∈ range (N*σ), f m
  | 0 => by simp
  | N+1 => by rw [sum_range_succ, sum_blocks f σ N, add_mul, one_mul, sum_range_add]

theorem accV_full (X0 Y0 : ℕ → ℕ → F) (A B C σ bi bj N i j : ℕ) (hi : bi*σ+i < A) (hj : bj*σ+j < C)
    (hB : B ≤ N*σ) :
    accV X0 Y0 A B C σ bi bj N i j = ∑ m ∈ range B, X0 (bi*σ+i) m * Y0 m (bj*σ+j) := by
  have key : ∀ t l, Xb X0 A B σ bi t i l * Yb Y0 B C σ bj t l j =
      (if t*σ+l < B then X0 (bi*σ+i) (t*σ+l) * Y0 (t*σ+l) (bj*σ+j) else 0) := by
    intro t l; unfold Xb Yb
    by_cases h : t*σ+l < B
    · rw [if_pos ⟨hi, h⟩, if_pos ⟨h, hj⟩, if_pos h]
    · rw [if_neg (fun h' => h h'.2), if_neg h, zero_mul]
  unfold accV; simp only [key]
  refine (sum_blocks (fun m => if m < B then X0 (bi*σ+i) m * Y0 m (bj*σ+j) else 0) σ N).trans ?_
  rw [← sum_filter]
  congr 1; ext m; simp only [mem_filter, mem_range]; omega

theorem blockBody_spec (M : AlgebraicProgram F) {ω Cₘ : ℝ} {nₘ : ℕ} (hM : MultipliesWithin M ω Cₘ nₘ)
    (w sf : ℕ) (hw : 10 ≤ w) (hsf : 10 ≤ sf)
    (Zk Xk Yk A B C σ nA nB nC bi bj : ℕ) (hσ : max 1 nₘ ≤ σ) (hnB : nB = (B + (σ - 1)) / σ)
    (hZk : Zk < sf) (hXk : Xk < sf) (hYk : Yk < sf) (hZb : Zk ≠ KBUF ∧ Zk ≠ KOBUF)
    (hXb : Xk ≠ KBUF ∧ Xk ≠ KOBUF) (hYb : Yk ≠ KBUF ∧ Yk ≠ KOBUF)
    (x : MachineState F) (hc : Cx w x Zk Xk Yk A B C σ nA nB nC)
    (hbi : arr x (w+1) 0 = bi) (hbj : arr x (w+2) 0 = bj) (hfr : Fresh x) :
    ∃ y, Runs n inp (blockBody M w sf) x y ∧
      Eff (fun κ => κ = Zk ∨ KFs sf κ) (fun κ => κ = w+3 ∨ KIi w κ) x y ∧
      (∀ p q, mat y Zk p q = if bi*σ ≤ p ∧ p < A ∧ p < bi*σ + σ ∧ bj*σ ≤ q ∧ q < C ∧ q < bj*σ + σ
        then ∑ m ∈ range B, mat x Xk p m * mat x Yk m q else mat x Zk p q) ∧
      (y.cost : ℝ) ≤ x.cost + nB * (Cₘ * (σ : ℝ) ^ ω + (σ : ℝ) ^ 2) := by
  have h1σ : 1 ≤ σ := le_trans (le_max_left _ _) hσ
  have nF : ∀ κ, κ < sf → κ ≠ KBUF → κ ≠ KOBUF → ¬ KFs sf κ := by
    intro κ h1 h2 h3 h; unfold KFs at h; omega
  have nI3 : ∀ j, j < 3 → ¬ (w + j = w + 3 ∨ KIi w (w + j)) := by
    intro j hj h; unfold KIi KCTR KDIM KOCT at h; omega
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := hc
  set X0 : ℕ → ℕ → F := mat x Xk
  set Y0 : ℕ → ℕ → F := mat x Yk
  set β : ℝ := Cₘ * (σ : ℝ) ^ ω + (σ : ℝ) ^ 2

  obtain ⟨t1, r1, d1, e1, c1⟩ := mfill_spec (n := n) (inp := inp) (w+4) (.literal (sf+3)) (pv w 6) (pv w 6)
    (0 : F) x (by omega) (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (repeat' first | exact Stab.lit _ | exact stab_pvK (by omega) | apply stab_min2 | apply Stab.sub | apply Stab.mul))
  simp only [IndexExpr.eval, pv_eval, q6] at d1 c1
  have E1 : Eff (KFs sf) (KIi w) x t1 := effM e1 (by omega)
  have hc1 : Cx w t1 Zk Xk Yk A B C σ nA nB nC :=
    Cx.of_eff E1 (by simpa using fun h => nI3 0 (by omega) (Or.inr h))
      ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9⟩

  let Inv : ℕ → MachineState F → Prop := fun k u =>
    Eff (KFs sf) (fun κ => κ = w+3 ∨ KIi w κ) t1 u ∧
    (∀ i < σ, ∀ j < σ, mat u (sf+3) i j = accV X0 Y0 A B C σ bi bj k i j) ∧
    (u.cost : ℝ) ≤ t1.cost + k * β
  have hst : ∀ k u x' v, Inv k u → Inv k (setArr u (w+3) x' v) := by
    rintro k u x' v ⟨h1, h2, h3⟩
    refine ⟨effc h1 (Eff.setArr u (w+3) x' v (by unfold KCTR; omega)) (fun _ h => h.elim)
      (fun _ h => Or.inl h), fun i hi j hj => by rw [mat_setArr]; exact h2 i hi j hj, by
      rw [setArr_cost]; exact h3⟩
  have h0 : Inv 0 t1 := by
    refine ⟨(Eff.refl t1).mono (fun _ h => h.elim) (fun _ h => h.elim), fun i hi j hj => ?_, by simp⟩
    rw [d1, if_pos ⟨hi, hj⟩]; simp [accV]
  have h8 : (pv w 8).eval n t1.indices = nB := by rw [pv_eval]; exact hc1.2.2.2.2.2.2.2.2.1
  obtain ⟨t2, r2, ⟨I1, I2, I3⟩⟩ := for1_gen (n := n) (inp := inp) (w+3) (pv w 8) (inner M w sf) t1 Inv hst h0 (by
    intro k hk u ⟨hu1, hu2, hu3⟩ hk0 hk1
    obtain ⟨y, ry, ey, ay, cy⟩ := inner_step (n := n) (inp := inp) M hM w sf hw hsf Zk Xk Yk A B C σ nA nB nC bi bj k X0 Y0 hσ
      hXk hYk hXb hYb u (Cx.of_eff hu1 (by simpa using nI3 0 (by omega)) hc1)
      (by rw [hu1.frI (w+1) (nI3 1 (by omega)), E1.frI (w+1) (fun h => nI3 1 (by omega) (Or.inr h))]; exact hbi)
      (by rw [hu1.frI (w+2) (nI3 2 (by omega)), E1.frI (w+2) (fun h => nI3 2 (by omega) (Or.inr h))]; exact hbj)
      hk0
      (fun p q => by rw [hu1.frF Xk (nF Xk hXk hXb.1 hXb.2), E1.frF Xk (nF Xk hXk hXb.1 hXb.2)])
      (fun p q => by rw [hu1.frF Yk (nF Yk hYk hYb.1 hYb.2), E1.frF Yk (nF Yk hYk hYb.1 hYb.2)])
      hu2 (hu1.fresh (E1.fresh hfr))
    have n3 : ¬ KIi w (w+3) := by unfold KIi KCTR KDIM KOCT; omega
    refine ⟨y, ry, ⟨effc hu1 ey (fun _ h => h) (fun _ h => Or.inr h), ay, ?_⟩, by rw [ey.frI _ n3]; exact hk0,
      by rw [ey.frI _ n3]; exact hk1⟩
    rw [h8] at hk
    push_cast
    linarith)
  rw [h8] at I2 I3

  have E12 : Eff (KFs sf) (fun κ => κ = w+3 ∨ KIi w κ) x t2 :=
    effc (E1.mono (fun _ h => h) (fun _ h => Or.inr h)) I1 (fun _ h => h) (fun _ h => h)
  have hc2 : Cx w t2 Zk Xk Yk A B C σ nA nB nC :=
    Cx.of_eff E12 (by simpa using nI3 0 (by omega)) ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9⟩
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9⟩ := hc2
  have ubi : arr t2 (w+1) 0 = bi := by rw [E12.frI (w+1) (nI3 1 (by omega))]; exact hbi
  have ubj : arr t2 (w+2) 0 = bj := by rw [E12.frI (w+2) (nI3 2 (by omega))]; exact hbj
  obtain ⟨t3, r3, d3, e3, c3⟩ := mcopy_spec (n := n) (inp := inp) (w+4) (pv w 0) (.literal (sf+3))
    (min2 (pv w 6) (.sub (pv w 3) (.mul (pv (w+1) 0) (pv w 6))))
    (min2 (pv w 6) (.sub (pv w 5) (.mul (pv (w+2) 0) (pv w 6))))
    (.mul (pv (w+1) 0) (pv w 6)) (.mul (pv (w+2) 0) (pv w 6)) lit0 lit0 t2 (by omega) (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (repeat' first | exact Stab.lit _ | exact stab_pvK (by omega) | apply stab_min2 | apply Stab.sub | apply Stab.mul))
    (by simp only [IndexExpr.eval, pv_eval, u0]; omega)
  simp only [IndexExpr.eval, pv_eval, min2_eval, lit0, u0, u3, u5, u6, ubi, ubj] at d3 c3 e3
  refine ⟨t3, ?_, ?_, ?_, ?_⟩
  · unfold blockBody; exact r1.seq (r2.seq r3)
  · exact effc (E12.mono (fun κ h => Or.inr h) (fun _ h => h)) e3 (fun κ h => Or.inl h)
      (fun κ h => Or.inr (Or.inl (by unfold Kw at h; omega)))
  · intro p q
    have hZ2 : mat t2 Zk p q = mat x Zk p q := E12.frF Zk (nF Zk hZk hZb.1 hZb.2) p q
    rw [d3, hZ2]
    by_cases h : bi*σ ≤ p ∧ p < A ∧ p < bi*σ + σ ∧ bj*σ ≤ q ∧ q < C ∧ q < bj*σ + σ
    · rw [if_pos (by omega), if_pos h]
      simp only [Nat.add_zero]
      rw [I2 (p - bi*σ) (by omega) (q - bj*σ) (by omega),
        accV_full X0 Y0 A B C σ bi bj nB _ _ (by omega) (by omega) (by rw [hnB]; exact ceil_mul_ge B σ h1σ),
        Nat.add_sub_cancel' h.1, Nat.add_sub_cancel' h.2.2.2.1]
    · rw [if_neg (by omega), if_neg h]
  · rw [c3]; rw [c1] at I3; exact I3

def KIb (w : ℕ) : ℕ → Prop := fun κ => (w+1 ≤ κ ∧ κ < w+8) ∨ κ = KCTR ∨ κ = KDIM ∨ κ = KOCT

theorem blocks_spec (M : AlgebraicProgram F) {ω Cₘ : ℝ} {nₘ : ℕ} (hM : MultipliesWithin M ω Cₘ nₘ)
    (w sf : ℕ) (hw : 10 ≤ w) (hsf : 10 ≤ sf)
    (Zk Xk Yk A B C σ nA nB nC : ℕ) (hσ : max 1 nₘ ≤ σ) (hnA : nA = (A + (σ - 1)) / σ)
    (hnB : nB = (B + (σ - 1)) / σ) (hnC : nC = (C + (σ - 1)) / σ)
    (hZk : Zk < sf) (hXk : Xk < sf) (hYk : Yk < sf) (hZb : Zk ≠ KBUF ∧ Zk ≠ KOBUF)
    (hXb : Xk ≠ KBUF ∧ Xk ≠ KOBUF) (hYb : Yk ≠ KBUF ∧ Yk ≠ KOBUF) (hZX : Zk ≠ Xk) (hZY : Zk ≠ Yk)
    (s1 : MachineState F) (hc : Cx w s1 Zk Xk Yk A B C σ nA nB nC) (hfr : Fresh s1) :
    ∃ t, Runs n inp (blocks M w sf) s1 t ∧
      Eff (fun κ => κ = Zk ∨ KFs sf κ) (KIb w) s1 t ∧
      (∀ p q, mat t Zk p q = if p < A ∧ q < C
        then ∑ m ∈ range B, mat s1 Xk p m * mat s1 Yk m q else mat s1 Zk p q) ∧
      (t.cost : ℝ) ≤ s1.cost + ((nA * nC * nB : ℕ) : ℝ) * (Cₘ * (σ : ℝ) ^ ω + (σ : ℝ) ^ 2) := by
  have h1σ : 1 ≤ σ := le_trans (le_max_left _ _) hσ
  have nFX : ¬ (Xk = Zk ∨ KFs sf Xk) := by
    rintro (h | h); exact hZX h.symm; simp only [KFs, KBUF, KOBUF] at h hXb; omega
  have nFY : ¬ (Yk = Zk ∨ KFs sf Yk) := by
    rintro (h | h); exact hZY h.symm; simp only [KFs, KBUF, KOBUF] at h hYb; omega
  have nIw : ¬ KIb w w := by unfold KIb KCTR KDIM KOCT; omega
  set β : ℝ := Cₘ * (σ : ℝ) ^ ω + (σ : ℝ) ^ 2
  set S : ℕ → ℕ → F := fun p q => ∑ m ∈ range B, mat s1 Xk p m * mat s1 Yk m q
  let Inv : ℕ → ℕ → MachineState F → Prop := fun bi bj u =>
    Eff (fun κ => κ = Zk ∨ KFs sf κ) (KIb w) s1 u ∧
    (∀ p q, mat u Zk p q = if p < A ∧ q < C ∧ (p < bi*σ ∨ (p < bi*σ + σ ∧ q < bj*σ))
      then S p q else mat s1 Zk p q) ∧
    (u.cost : ℝ) ≤ s1.cost + ((bi * nC + bj : ℕ) : ℝ) * (nB * β)
  have h7 : (pv w 7).eval n s1.indices = nA := by rw [pv_eval]; exact hc.2.2.2.2.2.2.2.1
  have h9 : (pv w 9).eval n s1.indices = nC := by rw [pv_eval]; exact hc.2.2.2.2.2.2.2.2.2
  have hA := ceil_mul_ge A σ h1σ
  have hC := ceil_mul_ge C σ h1σ
  rw [← hnA] at hA; rw [← hnC] at hC
  obtain ⟨t, rt, ⟨I1, I2, I3⟩⟩ := for2_gen (n := n) (inp := inp) (w+1) (w+2) (pv w 7) (pv w 9)
    (blockBody M w sf) s1 Inv (by omega)
    (by
      rintro i j u κ x' v hκ ⟨h1, h2, h3⟩
      refine ⟨effc h1 (Eff.setArr u κ x' v (by unfold KCTR; omega)) (fun _ h => h.elim)
        (fun κ' h => by unfold KIb; omega), fun p q => by rw [mat_setArr]; exact h2 p q,
        by rw [setArr_cost]; exact h3⟩)
    (by
      refine ⟨(Eff.refl s1).mono (fun _ h => h.elim) (fun _ h => h.elim), fun p q => ?_, by simp⟩
      rw [if_neg (by simp)])
    (by
      rintro i u ⟨h1, -, -⟩
      rw [pv_eval, pv_eval, h1.frI w nIw])
    (by
      rintro i hi u ⟨h1, h2, h3⟩
      rw [h9] at h3 h2
      refine ⟨h1, fun p q => ?_, ?_⟩
      · rw [h2 p q, add_mul, one_mul]
        by_cases hpq : p < A ∧ q < C ∧ p < i*σ + σ
        · rw [if_pos (by omega), if_pos (by omega)]
        · rw [if_neg (by omega), if_neg (by omega)]
      · rw [show (i + 1) * nC + 0 = i * nC + nC by ring]; exact h3)
    (by
      rintro i hi j hj u ⟨h1, h2, h3⟩ hu0 hu1 hv0 hv1
      rw [h7] at hi; rw [h9] at hj
      have hcu : Cx w u Zk Xk Yk A B C σ nA nB nC := Cx.of_eff h1 nIw hc
      obtain ⟨v, rv, ev, zv, cv⟩ := blockBody_spec (n := n) (inp := inp) M hM w sf hw hsf Zk Xk Yk A B C σ
        nA nB nC i j hσ hnB hZk hXk hYk hZb hXb hYb u hcu hu0 hv0 (h1.fresh hfr)
      have nI1 : ¬ (w + 1 = w + 3 ∨ KIi w (w + 1)) := by unfold KIi KCTR KDIM KOCT; omega
      have nI2 : ¬ (w + 2 = w + 3 ∨ KIi w (w + 2)) := by unfold KIi KCTR KDIM KOCT; omega
      refine ⟨v, rv, ⟨effc h1 ev (fun _ h => h) (fun κ h => by unfold KIb; unfold KIi at h; omega),
        fun p q => ?_, ?_⟩, by rw [ev.frI _ nI1]; exact hu0, by rw [ev.frI _ nI1]; exact hu1,
        by rw [ev.frI _ nI2]; exact hv0, by rw [ev.frI _ nI2]; exact hv1⟩
      · have hXu : mat u Xk = mat s1 Xk := funext fun a => funext fun b => h1.frF Xk nFX a b
        have hYu : mat u Yk = mat s1 Yk := funext fun a => funext fun b => h1.frF Yk nFY a b
        rw [zv p q, hXu, hYu, h2 p q]
        by_cases hb : i*σ ≤ p ∧ p < A ∧ p < i*σ + σ ∧ j*σ ≤ q ∧ q < C ∧ q < j*σ + σ
        · rw [if_pos hb, if_pos (by rw [add_mul, one_mul]; omega)]
        · rw [if_neg hb]
          by_cases hd : p < A ∧ q < C ∧ (p < i*σ ∨ (p < i*σ + σ ∧ q < j*σ))
          · rw [if_pos hd, if_pos (by rw [add_mul, one_mul]; omega)]
          · rw [if_neg hd, if_neg (by rw [add_mul, one_mul]; omega)]
      · push_cast at h3 ⊢
        linarith)
  rw [h7] at I2 I3
  refine ⟨t, rt, I1, fun p q => ?_, ?_⟩
  · rw [I2 p q]
    by_cases hpq : p < A ∧ q < C
    · rw [if_pos (by omega), if_pos hpq]
    · rw [if_neg (by omega), if_neg hpq]
  · refine I3.trans (le_of_eq ?_)
    push_cast; ring
end
theorem cdiv_mul_le (X σ : ℕ) (h1 : 1 ≤ σ) (h : σ ≤ X) : (X + (σ - 1)) / σ * σ ≤ 2 * X := by
  have := Nat.div_mul_le_self (X + (σ - 1)) σ
  omega

theorem cost_blocks (Cm ω : ℝ) (hC : 0 < Cm) (hω : 2 < ω) (hω3 : ω ≤ 3) (A B C σ : ℕ)
    (h1 : 1 ≤ σ) (hA : σ ≤ A) (hB : σ ≤ B) (hCc : σ ≤ C) :
    (((A + (σ - 1)) / σ * ((C + (σ - 1)) / σ) * ((B + (σ - 1)) / σ) : ℕ) : ℝ) *
      (Cm * (σ : ℝ) ^ ω + (σ : ℝ) ^ 2) ≤
      8 * (Cm + 1) * ((A * B * C : ℕ) : ℝ) * (σ : ℝ) ^ (ω - 3) := by
  set nA := (A + (σ - 1)) / σ
  set nB := (B + (σ - 1)) / σ
  set nC := (C + (σ - 1)) / σ
  have hσ : (1 : ℝ) ≤ σ := by exact_mod_cast h1
  have hσp : (0 : ℝ) < σ := by linarith
  have eA : ((nA * σ : ℕ) : ℝ) ≤ 2 * A := by exact_mod_cast cdiv_mul_le A σ h1 hA
  have eB : ((nB * σ : ℕ) : ℝ) ≤ 2 * B := by exact_mod_cast cdiv_mul_le B σ h1 hB
  have eC : ((nC * σ : ℕ) : ℝ) ≤ 2 * C := by exact_mod_cast cdiv_mul_le C σ h1 hCc
  push_cast at eA eB eC
  have hsq : (σ : ℝ) ^ (2 : ℝ) ≤ (σ : ℝ) ^ ω := Real.rpow_le_rpow_of_exponent_le hσ (by linarith)
  have hsq' : (σ : ℝ) ^ 2 ≤ (σ : ℝ) ^ ω := by
    have : (σ : ℝ) ^ (2 : ℝ) = (σ : ℝ) ^ (2 : ℕ) := by norm_cast
    rw [this] at hsq; exact hsq
  have hsplit : (σ : ℝ) ^ ω = (σ : ℝ) ^ (3 : ℕ) * (σ : ℝ) ^ (ω - 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hσp]; congr 1; push_cast; ring
  have hpos : 0 ≤ (σ : ℝ) ^ (ω - 3) := Real.rpow_nonneg hσp.le _
  have hn : (0 : ℝ) ≤ nA * nC * nB := by positivity
  calc ((nA * nC * nB : ℕ) : ℝ) * (Cm * (σ : ℝ) ^ ω + (σ : ℝ) ^ 2)
      ≤ (nA * nC * nB : ℝ) * ((Cm + 1) * (σ : ℝ) ^ ω) := by
        push_cast; apply mul_le_mul_of_nonneg_left _ hn; rw [add_mul, one_mul]; exact add_le_add_right hsq' _
    _ = (Cm + 1) * ((nA * σ) * (nB * σ) * (nC * σ)) * (σ : ℝ) ^ (ω - 3) := by
        rw [hsplit]; ring
    _ ≤ (Cm + 1) * ((2 * A) * (2 * B) * (2 * C)) * (σ : ℝ) ^ (ω - 3) := by
        apply mul_le_mul_of_nonneg_right _ hpos
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        have h0A : (0:ℝ) ≤ nA * σ := by positivity
        have h0B : (0:ℝ) ≤ nB * σ := by positivity
        have h0C : (0:ℝ) ≤ nC * σ := by positivity
        apply mul_le_mul (mul_le_mul eA eB h0B (by positivity)) eC h0C (by positivity)
    _ = 8 * (Cm + 1) * ((A * B * C : ℕ) : ℝ) * (σ : ℝ) ^ (ω - 3) := by push_cast; ring

theorem cost_naive (ω : ℝ) (hω : 2 < ω) (hω3 : ω ≤ 3) (A B C σ T0 : ℕ)
    (h1 : 1 ≤ σ) (hT : σ < T0) :
    ((2 * (A * B * C) : ℕ) : ℝ) ≤ 2 * (T0 : ℝ) * ((A * B * C : ℕ) : ℝ) * (σ : ℝ) ^ (ω - 3) := by
  have hσ : (1 : ℝ) ≤ σ := by exact_mod_cast h1
  have hσp : (0 : ℝ) < σ := by linarith
  have hT' : (σ : ℝ) ≤ T0 := by exact_mod_cast hT.le
  have h1 : (σ : ℝ) ^ (-1 : ℝ) ≤ (σ : ℝ) ^ (ω - 3) :=
    Real.rpow_le_rpow_of_exponent_le hσ (by linarith)
  have h2 : (σ : ℝ) ^ (-1 : ℝ) = 1 / σ := by rw [Real.rpow_neg_one]; ring
  have h3 : 1 ≤ (T0 : ℝ) * (σ : ℝ) ^ (ω - 3) := by
    rw [h2] at h1
    have : 1 ≤ (T0 : ℝ) * (1 / σ) := by rw [mul_one_div, le_div_iff₀ hσp]; linarith
    calc (1 : ℝ) ≤ T0 * (1 / σ) := this
      _ ≤ T0 * (σ : ℝ) ^ (ω - 3) := by apply mul_le_mul_of_nonneg_left h1; linarith
  have hx : (0 : ℝ) ≤ ((A * B * C : ℕ) : ℝ) := by positivity
  have hx' : (0:ℝ) ≤ (A:ℝ) * B * C := by positivity
  push_cast
  calc (2 : ℝ) * (A * B * C) = 2 * (A * B * C) * 1 := by ring
    _ ≤ 2 * (A * B * C) * (T0 * (σ : ℝ) ^ (ω - 3)) := by
        apply mul_le_mul_of_nonneg_left h3; linarith
    _ = 2 * T0 * (A * B * C) * (σ : ℝ) ^ (ω - 3) := by ring

end RX

section
variable {F : Type*} [Field F] [DecidableEq F]
open RX in
theorem rectMul_spec (M : AlgebraicProgram F) {ω Cₘ : ℝ} {nₘ : ℕ}
    (hM : MultipliesWithin M ω Cₘ nₘ) (hω : 2 < ω) (hω3 : ω ≤ 3)
    (w sf : ℕ) (κZ κX κY a b c : IndexExpr) {n : ℕ} {inp : List F} (s : MachineState F)
    (hw : 10 ≤ w) (hsf : 10 ≤ sf)
    (hs : ∀ e ∈ [κZ, κX, κY, a, b, c], Stab (fun κ => w ≤ κ) n s.indices e)
    (hZX : κZ.eval n s.indices ≠ κX.eval n s.indices) (hZY : κZ.eval n s.indices ≠ κY.eval n s.indices)
    (hk : ∀ e ∈ [κZ, κX, κY], e.eval n s.indices < sf ∧ e.eval n s.indices ≠ KBUF ∧
      e.eval n s.indices ≠ KOBUF)
    (hfresh : Fresh s) :
    ∃ t, Runs n inp (rectMul M nₘ w sf κZ κX κY a b c) s t ∧
      (∀ p q, mat t (κZ.eval n s.indices) p q =
        if p < a.eval n s.indices ∧ q < c.eval n s.indices
        then ∑ k ∈ range (b.eval n s.indices), mat s (κX.eval n s.indices) p k * mat s (κY.eval n s.indices) k q
        else mat s (κZ.eval n s.indices) p q) ∧
      Eff (fun κ => κ = κZ.eval n s.indices ∨ sf ≤ κ ∨ κ = KBUF ∨ κ = KOBUF)
        (fun κ => w ≤ κ ∨ κ = KCTR ∨ κ = KDIM ∨ κ = KOCT) s t ∧
      (t.cost : ℝ) ≤ s.cost + rmK Cₘ nₘ *
        ((a.eval n s.indices * b.eval n s.indices * c.eval n s.indices : ℕ) : ℝ) *
        ((min (min (a.eval n s.indices) (b.eval n s.indices)) (c.eval n s.indices) : ℕ) : ℝ) ^ (ω - 3) := by
  obtain ⟨s1, r1, e1, c1, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ :=
    setup_spec (n := n) (inp := inp) w κZ κX κY a b c s hw hs
  have hkZ := hk κZ (by simp)
  have hkX := hk κX (by simp)
  have hkY := hk κY (by simp)
  set Zk := κZ.eval n s.indices
  set Xk := κX.eval n s.indices
  set Yk := κY.eval n s.indices
  set A := a.eval n s.indices
  set B := b.eval n s.indices
  set C := c.eval n s.indices
  set σ := min (min A B) C with hσdef
  rw [a6] at a7 a8 a9
  have hc : Cx w s1 Zk Xk Yk A B C σ ((A + (σ - 1)) / σ) ((B + (σ - 1)) / σ) ((C + (σ - 1)) / σ) :=
    ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
  have fr1 : Fresh s1 := e1.fresh hfresh
  have mS : ∀ κ, mat s1 κ = mat s κ := fun κ => funext fun i => funext fun j => e1.frF κ id i j
  have hKw : ∀ κ, Kw (w+4) κ → w ≤ κ := fun κ h => by unfold Kw at h; omega
  have hCm : 0 < Cₘ := hM.1
  have hABC0 : (0 : ℝ) ≤ ((A * B * C : ℕ) : ℝ) * (σ : ℝ) ^ (ω - 3) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hT0 : (0 : ℝ) ≤ ((max 1 nₘ : ℕ) : ℝ) := Nat.cast_nonneg _
  unfold rectMul core
  have hl0 : (IndexExpr.less (.literal 0) (pv w 6)).eval n s1.indices = if 0 < σ then 1 else 0 := by
    simp only [IndexExpr.eval, pv_eval, a6]
  by_cases hσ0 : 0 < σ
  · have hlT : (IndexExpr.less (pv w 6) (.literal (max 1 nₘ))).eval n s1.indices =
        if σ < max 1 nₘ then 1 else 0 := by simp only [IndexExpr.eval, pv_eval, a6]
    by_cases hT : σ < max 1 nₘ
    · obtain ⟨t, rt, zt, et, ct⟩ := mmulN_spec (n := n) (inp := inp) (w+4) (pv w 0) (pv w 1) (pv w 2)
        (.literal sf) (pv w 3) (pv w 4) (pv w 5) s1 (by omega) (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (repeat' first | exact Stab.lit _ | exact stab_pvK (by omega)))
        (by simp only [IndexExpr.eval, pv_eval, a0, a1, a2]; omega)
      simp only [IndexExpr.eval, pv_eval, a0, a1, a2, a3, a4, a5, mS] at zt et ct
      refine ⟨t, r1.seq (Runs.branch_pos (by rw [hl0, if_pos hσ0]; simp)
        (Runs.branch_pos (by rw [hlT, if_pos hT]; simp) rt)), zt, ?_, ?_⟩
      · exact (e1.trans et).mono (fun κ h => by rcases h with h | h | h; exact h.elim; exact Or.inl h; omega)
          (fun κ h => by rcases h with h | h; exact Or.inl (by omega); exact Or.inl (hKw κ h))
      · rw [ct, c1]
        have h1 := cost_naive ω hω hω3 A B C σ (max 1 nₘ) hσ0 hT
        have hle : 2 * ((max 1 nₘ : ℕ) : ℝ) ≤ rmK Cₘ nₘ := by unfold rmK; linarith
        have h2 := mul_le_mul_of_nonneg_right hle hABC0
        push_cast at h1 h2 ⊢
        linarith
    · have hσ' : max 1 nₘ ≤ σ := by omega
      obtain ⟨t, rt, et, zt, ct⟩ := blocks_spec (n := n) (inp := inp) M hM w sf hw hsf Zk Xk Yk A B C σ _ _ _
        hσ' rfl rfl rfl hkZ.1 hkX.1 hkY.1 hkZ.2 hkX.2 hkY.2 hZX hZY s1 hc fr1
      simp only [mS] at zt
      refine ⟨t, r1.seq (Runs.branch_pos (by rw [hl0, if_pos hσ0]; simp)
        (Runs.branch_neg (by rw [hlT, if_neg hT]) rt)), zt, ?_, ?_⟩
      · exact (e1.trans et).mono (fun κ h => by
            rcases h with h | h; exact h.elim; rcases h with h | h; exact Or.inl h; exact Or.inr h)
          (fun κ h => by unfold KIb at h; omega)
      · rw [c1] at ct
        have := cost_blocks Cₘ ω hCm hω hω3 A B C σ hσ0 (by omega) (by omega) (by omega)
        have hle : 8 * (Cₘ + 1) ≤ rmK Cₘ nₘ := by unfold rmK; linarith
        calc (t.cost : ℝ) ≤ s.cost + 8 * (Cₘ + 1) * ((A * B * C : ℕ) : ℝ) * (σ : ℝ) ^ (ω - 3) := by
              linarith
          _ ≤ _ := by nlinarith
  · have hσz : σ = 0 := by omega
    obtain ⟨t, rt, zt, et, ct⟩ := mfill_spec (n := n) (inp := inp) (w+4) (pv w 0) (pv w 3) (pv w 5) (0 : F)
      s1 (by omega) (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (repeat' first | exact Stab.lit _ | exact stab_pvK (by omega)))
    simp only [IndexExpr.eval, pv_eval, a0, a3, a5, mS] at zt et ct
    refine ⟨t, r1.seq (Runs.branch_neg (by rw [hl0, if_neg hσ0]) rt), fun p q => ?_, ?_, ?_⟩
    · rw [zt p q]
      by_cases h : p < A ∧ q < C
      · have hB0 : B = 0 := by omega
        rw [if_pos h, if_pos h, hB0, sum_range_zero]
      · rw [if_neg h, if_neg h]
    · exact (e1.trans et).mono (fun κ h => by rcases h with h | h; exact h.elim; exact Or.inl h)
        (fun κ h => by rcases h with h | h; exact Or.inl (by omega); exact Or.inl (hKw κ h))
    · rw [ct, c1]
      have hABC : A * B * C = 0 := by
        rcases Nat.eq_zero_or_pos A with h | h
        · simp [h]
        rcases Nat.eq_zero_or_pos C with h' | h'
        · simp [h']
        have : B = 0 := by omega
        simp [this]
      rw [hABC]; simp
end
end OPS
end


