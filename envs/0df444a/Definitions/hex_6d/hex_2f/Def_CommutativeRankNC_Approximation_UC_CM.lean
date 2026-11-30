-- Prove2me | Definitions.hex_6d.hex_2f.Def_CommutativeRankNC_Approximation_UC_CM
-- name    : CommutativeRankNC_Approximation_UC_CM
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T12:14:36.772068+00:00
-- url     : https://prove2.me/theorems/6d2f1b6a-c2d9-50d4-a9d1-ad264c810a0d
-- title:
--   Counter machines run in logarithmic space
-- statement:
--   Every counter-machine program $P$ is simulated by a single logspace machine: there are $M$ and $c>0$ such that whenever $P$, started with register $0$ equal to $N<2^W$, terminates under the $W$-bounded semantics with output $s$, the machine $M$ on the unary input $1^N$ generates $s$ within work space $c\,(W+1)$.
--
--   The simulation stores every register in binary on a block-structured work tape, one bit per register per block.
-- source:
--   Lakhani–Mukhopadhyay, Approximating commutative rank of matrix spaces in NC, Section 5.3 (circuit implementation, pp. 23–24); infrastructure for the uniform-circuit construction behind Theorem 1.1

import Definitions.hex_37.hex_23.Def_CommutativeRankNC_Approximation_UC
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace CMB
open Classical
instance : Fintype HeadMove :=
  ⟨{.left, .stay, .right}, by intro x; cases x <;> simp⟩
structure BAct (Q : Type) (S : ℕ) where
  next : Option Q
  imove : HeadMove
  bmove : HeadMove
  write : Fin S → Bool
  emit : Option Bool
structure BCfg (Q : Type) (S : ℕ) where
  state : Option Q
  ih : ℕ
  bh : ℤ
  tape : ℤ → Fin S → Bool
  out : List Bool
variable {Q : Type} {S : ℕ}
def bstep (δ : Q → Option Bool → (Fin S → Bool) → BAct Q S) (input : List Bool)
    (c : BCfg Q S) : BCfg Q S :=
  match c.state with
  | none => c
  | some q =>
    let a := δ q input[c.ih]? (c.tape c.bh)
    ⟨a.next, moveInput c.ih input.length a.imove, moveWork c.bh a.bmove,
      Function.update c.tape c.bh a.write, c.out ++ a.emit.toList⟩
inductive Micro (S : ℕ) where
  | rd (j : Fin S) (acc : Fin S → Bool)
  | wr (j : Fin S) (g : Fin S → Bool) (d : HeadMove)
  | mv (d : HeadMove) (n : Fin (S + 2))
def Micro.code : Micro S →
    (Fin S × (Fin S → Bool)) ⊕ (Fin S × (Fin S → Bool) × HeadMove) ⊕ (HeadMove × Fin (S + 2))
  | .rd j acc => .inl (j, acc)
  | .wr j g d => .inr (.inl (j, g, d))
  | .mv d n => .inr (.inr (d, n))
theorem Micro.code_inj : Function.Injective (Micro.code (S := S)) := by
  intro x y h
  cases x <;> cases y <;> simp_all [Micro.code]
noncomputable instance : Fintype (Micro S) := Fintype.ofInjective _ Micro.code_inj
structure LAct (Λ : Type) where
  next : Option Λ
  inputMove : HeadMove
  workMove : HeadMove
  write : Bool
  emit : Option Bool
def mvCount (S : ℕ) : HeadMove → ℕ
  | .left => S - 1
  | .stay => 1
  | .right => S + 1
def mvDir : HeadMove → HeadMove
  | .left => .left
  | .stay => .right
  | .right => .right
def blank (S : ℕ) : Fin S → Bool := fun _ => false
def tr (δ : Q → Option Bool → (Fin S → Bool) → BAct Q S) (hS : 2 ≤ S) :
    Q × Micro S → Option Bool → Bool → LAct (Q × Micro S)
  | (q, .rd j acc), i, w =>
    let acc' := Function.update acc j w
    if h : j.val + 1 < S then ⟨some (q, .rd ⟨j.val + 1, h⟩ acc'), .stay, .right, w, none⟩
    else
      let a := δ q i acc'
      match a.next with
      | none => ⟨none, a.imove, .left, a.write j, a.emit⟩
      | some q' =>
        ⟨some (q', .wr ⟨j.val - 1, by omega⟩ a.write a.bmove), a.imove, .left, a.write j, a.emit⟩
  | (q, .wr j g d), _, _ =>
    if j.val = 0 then
      ⟨some (q, .mv d ⟨mvCount S d, by cases d <;> simp [mvCount] <;> omega⟩), .stay, .left, g j, none⟩
    else ⟨some (q, .wr ⟨j.val - 1, by omega⟩ g d), .stay, .left, g j, none⟩
  | (q, .mv d n), _, w =>
    if n.val ≤ 1 then ⟨some (q, .rd ⟨0, by omega⟩ (blank S)), .stay, mvDir d, w, none⟩
    else ⟨some (q, .mv d ⟨n.val - 1, by omega⟩), .stay, mvDir d, w, none⟩
variable [Fintype Q]
noncomputable def enc (Q : Type) [Fintype Q] (S : ℕ) : Q × Micro S ≃ Fin (Fintype.card (Q × Micro S)) :=
  Fintype.equivFin _
noncomputable def toMachine (δ : Q → Option Bool → (Fin S → Bool) → BAct Q S) (hS : 2 ≤ S)
    (q0 : Q) : LogspaceMachine where
  states := Fintype.card (Q × Micro S)
  initial := enc Q S (q0, .rd ⟨0, by omega⟩ (blank S))
  transition := fun s i w =>
    let a := tr δ hS ((enc Q S).symm s) i w
    ⟨a.next.map (enc Q S), a.inputMove, a.workMove, a.write, a.emit⟩
section sim
variable (δ : Q → Option Bool → (Fin S → Bool) → BAct Q S) (hS : 2 ≤ S) (q0 : Q)
  (input : List Bool)
theorem step_some (c : MachineConfiguration (toMachine δ hS q0)) (x : Q × Micro S)
    (hc : c.state = some (enc Q S x)) :
    machineStep (toMachine δ hS q0) input c =
      let a := tr δ hS x input[c.inputHead]? (c.tape c.workHead)
      ⟨a.next.map (enc Q S), moveInput c.inputHead input.length a.inputMove,
        moveWork c.workHead a.workMove, Function.update c.tape c.workHead a.write,
        c.output ++ a.emit.toList⟩ := by
  simp only [machineStep, hc, toMachine, Equiv.symm_apply_apply]
theorem run_add (c : MachineConfiguration (toMachine δ hS q0)) (m n : ℕ) :
    (machineStep (toMachine δ hS q0) input)^[m + n] c =
      (machineStep (toMachine δ hS q0) input)^[n]
        ((machineStep (toMachine δ hS q0) input)^[m] c) := by
  rw [Nat.add_comm, Function.iterate_add_apply]
theorem machineRun_eq (M : LogspaceMachine) (t : ℕ) :
    machineRun M input t = (machineStep M input)^[t] (machineStart M) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ← ih]; rfl
theorem cell_eq {p p' : ℤ} {j j' : ℕ} (hj : j < S) (hj' : j' < S)
    (h : (S : ℤ) * p + j = S * p' + j') : p = p' ∧ j = j' := by
  have hS0 : (S : ℤ) ≠ 0 := by omega
  have e1 : ((j : ℤ) + S * p) / S = p := by
    rw [Int.add_mul_ediv_left _ _ hS0, Int.ediv_eq_zero_of_lt (by omega) (by omega)]; simp
  have e2 : ((j' : ℤ) + S * p') / S = p' := by
    rw [Int.add_mul_ediv_left _ _ hS0, Int.ediv_eq_zero_of_lt (by omega) (by omega)]; simp
  have : p = p' := by
    rw [← e1, ← e2]; congr 1; omega
  subst this
  constructor
  · rfl
  · omega
def Rel (lc : MachineConfiguration (toMachine δ hS q0)) (bc : BCfg Q S) : Prop :=
  ∃ q, bc.state = some q ∧ lc.state = some (enc Q S (q, .rd ⟨0, by omega⟩ (blank S))) ∧
    lc.inputHead = bc.ih ∧ bc.ih ≤ input.length ∧ lc.workHead = S * bc.bh ∧
    (∀ (p : ℤ) (j : Fin S), lc.tape (S * p + j) = bc.tape p j) ∧ lc.output = bc.out
theorem moveInput_stay (h b : ℕ) (hb : h ≤ b) : moveInput h b .stay = h := by
  simp [moveInput]; omega
theorem moveInput_le (h b : ℕ) (hb : h ≤ b) (m : HeadMove) : moveInput h b m ≤ b := by
  cases m <;> simp [moveInput] <;> omega
theorem step_rd (c : MachineConfiguration (toMachine δ hS q0)) (q : Q) (j : Fin S)
    (acc : Fin S → Bool) (hc : c.state = some (enc Q S (q, .rd j acc))) (hj : j.val + 1 < S)
    (hih : c.inputHead ≤ input.length) :
    machineStep (toMachine δ hS q0) input c =
      ⟨some (enc Q S (q, .rd ⟨j.val + 1, hj⟩ (Function.update acc j (c.tape c.workHead)))),
        c.inputHead, c.workHead + 1, c.tape, c.output⟩ := by
  rw [step_some δ hS q0 input c _ hc]
  simp [tr, hj, moveInput_stay _ _ hih, moveWork]
  rfl
theorem read_phase (lc : MachineConfiguration (toMachine δ hS q0)) (bc : BCfg Q S)
    (q : Q) (hq : bc.state = some q) (hR : Rel δ hS q0 input lc bc) :
    ∀ j (hj : j < S),
      (machineStep (toMachine δ hS q0) input)^[j] lc =
      ⟨some (enc Q S (q, .rd ⟨j, hj⟩ (fun i => if i.val < j then bc.tape bc.bh i else false))),
        lc.inputHead, S * bc.bh + j, lc.tape, lc.output⟩ := by
  obtain ⟨q', hq', hst, hih, hle, hwh, htape, hout⟩ := hR
  rw [hq] at hq'; cases hq'
  intro j
  induction j with
  | zero =>
    intro hj
    simp only [Function.iterate_zero, id, ← hst, ← hwh]
    cases lc; simp only [Nat.cast_zero, add_zero]; congr
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply', ih (by omega)]
    rw [step_rd δ hS q0 input _ q ⟨j, by omega⟩ _ rfl hj (by simp [hih, hle])]
    have hread : lc.tape (S * bc.bh + j) = bc.tape bc.bh ⟨j, by omega⟩ := by
      have := htape bc.bh ⟨j, by omega⟩; simpa using this
    simp only [hread]
    have hacc : Function.update (fun i : Fin S => if i.val < j then bc.tape bc.bh i else false)
        ⟨j, by omega⟩ (bc.tape bc.bh ⟨j, by omega⟩) =
        fun i => if i.val < j + 1 then bc.tape bc.bh i else false := by
      funext i
      simp only [Function.update_apply]
      by_cases a : i = ⟨j, by omega⟩
      · subst a; simp
      · have : i.val ≠ j := fun h => a (Fin.ext h)
        simp only [a, if_false]
        by_cases b : i.val < j
        · simp [b, show i.val < j + 1 by omega]
        · simp [b, show ¬ i.val < j + 1 by omega]
    rw [hacc]
    congr 1
    · push_cast; ring
theorem step_dec (c : MachineConfiguration (toMachine δ hS q0)) (q : Q) (j : Fin S)
    (acc : Fin S → Bool) (hc : c.state = some (enc Q S (q, .rd j acc))) (hj : ¬ j.val + 1 < S) :
    let a := δ q input[c.inputHead]? (Function.update acc j (c.tape c.workHead))
    machineStep (toMachine δ hS q0) input c =
      ⟨a.next.map (fun q' => enc Q S (q', .wr ⟨j.val - 1, by omega⟩ a.write a.bmove)),
        moveInput c.inputHead input.length a.imove, c.workHead - 1,
        Function.update c.tape c.workHead (a.write j), c.output ++ a.emit.toList⟩ := by
  intro a
  rw [step_some δ hS q0 input c _ hc]
  simp only [tr, dif_neg hj]
  rcases h : (δ q input[c.inputHead]? (Function.update acc j (c.tape c.workHead))).next with _ | q'
  · simp [a, h, moveWork]; rfl
  · simp [a, h, moveWork]; rfl
theorem step_wr (c : MachineConfiguration (toMachine δ hS q0)) (q : Q) (j : Fin S)
    (g : Fin S → Bool) (d : HeadMove) (hc : c.state = some (enc Q S (q, .wr j g d)))
    (hih : c.inputHead ≤ input.length) :
    machineStep (toMachine δ hS q0) input c =
      ⟨some (enc Q S (q, if h : j.val = 0 then
          .mv d ⟨mvCount S d, by cases d <;> simp [mvCount] <;> omega⟩
          else .wr ⟨j.val - 1, by omega⟩ g d)),
        c.inputHead, c.workHead - 1, Function.update c.tape c.workHead (g j), c.output⟩ := by
  rw [step_some δ hS q0 input c _ hc]
  by_cases h : j.val = 0
  · simp [tr, h, moveInput_stay _ _ hih, moveWork]; rfl
  · simp [tr, h, moveInput_stay _ _ hih, moveWork]; rfl
def dirSign : HeadMove → ℤ
  | .left => -1
  | .stay => 1
  | .right => 1
theorem moveWork_mvDir (h : ℤ) (d : HeadMove) : moveWork h (mvDir d) = h + dirSign d := by
  cases d <;> simp [moveWork, mvDir, dirSign] <;> ring
theorem step_mv (c : MachineConfiguration (toMachine δ hS q0)) (q : Q) (d : HeadMove)
    (n : Fin (S + 2)) (hc : c.state = some (enc Q S (q, .mv d n)))
    (hih : c.inputHead ≤ input.length) :
    machineStep (toMachine δ hS q0) input c =
      ⟨some (enc Q S (q, if h : n.val ≤ 1 then .rd ⟨0, by omega⟩ (blank S)
          else .mv d ⟨n.val - 1, by omega⟩)),
        c.inputHead, c.workHead + dirSign d, c.tape, c.output⟩ := by
  rw [step_some δ hS q0 input c _ hc]
  by_cases h : n.val ≤ 1
  · simp [tr, h, moveInput_stay _ _ hih, moveWork_mvDir]; rfl
  · simp [tr, h, moveInput_stay _ _ hih, moveWork_mvDir]; rfl
theorem mv_phase (c : MachineConfiguration (toMachine δ hS q0)) (q : Q) (d : HeadMove) :
    ∀ (n : ℕ) (hn : n < S + 2), 1 ≤ n → c.state = some (enc Q S (q, .mv d ⟨n, hn⟩)) →
      c.inputHead ≤ input.length →
      (machineStep (toMachine δ hS q0) input)^[n] c =
        ⟨some (enc Q S (q, .rd ⟨0, by omega⟩ (blank S))), c.inputHead,
          c.workHead + n * dirSign d, c.tape, c.output⟩ ∧
      ∀ i ≤ n, ((machineStep (toMachine δ hS q0) input)^[i] c).workHead =
        c.workHead + i * dirSign d := by
  intro n
  induction n generalizing c with
  | zero => intro _ h; omega
  | succ n ih =>
    intro hn _ hc hih
    have h1 := step_mv δ hS q0 input c q d ⟨n + 1, hn⟩ hc hih
    by_cases hn1 : n + 1 ≤ 1
    · have : n = 0 := by omega
      subst this
      simp only [dif_pos hn1] at h1
      refine ⟨by simp [h1], ?_⟩
      intro i hi
      interval_cases i
      · simp
      · simp [h1]
    · simp only [dif_neg hn1] at h1
      have := ih (machineStep (toMachine δ hS q0) input c) (by omega) (by omega)
        (by rw [h1]; rfl) (by rw [h1]; exact hih)
      rw [h1] at this
      obtain ⟨e1, e2⟩ := this
      refine ⟨?_, ?_⟩
      · rw [Function.iterate_succ_apply, h1, e1]
        simp only [Nat.add_sub_cancel]; congr 1; push_cast; ring
      · intro i hi
        rcases i with _ | i
        · simp
        · rw [Function.iterate_succ_apply, h1, e2 i (by omega)]
          simp only; push_cast; ring
theorem iter_pred {α : Type} (f : α → α) (x : α) (n : ℕ) (hn : 1 ≤ n) :
    f^[n] x = f (f^[n - 1] x) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp [Function.iterate_succ_apply']
def gz (base : ℤ) (g : Fin S → Bool) : ℤ → Bool := fun z =>
  if h : 0 ≤ z - base ∧ z - base < S then g ⟨(z - base).toNat, by omega⟩ else false
theorem gz_add (base : ℤ) (g : Fin S → Bool) (i : ℕ) (hi : i < S) :
    gz base g (base + i) = g ⟨i, hi⟩ := by
  unfold gz; rw [dif_pos (by omega)]; congr; simp
theorem wr_phase (q : Q) (g : Fin S → Bool) (d : HeadMove) (base : ℤ) :
    ∀ (j : ℕ) (hj : j < S) (c : MachineConfiguration (toMachine δ hS q0)),
      c.state = some (enc Q S (q, .wr ⟨j, hj⟩ g d)) → c.inputHead ≤ input.length →
      c.workHead = base + j →
      (machineStep (toMachine δ hS q0) input)^[j + 1] c =
        ⟨some (enc Q S (q, .mv d ⟨mvCount S d, by cases d <;> simp [mvCount] <;> omega⟩)),
          c.inputHead, base - 1,
          fun z => if base ≤ z ∧ z ≤ base + j then gz base g z else c.tape z, c.output⟩ ∧
      ∀ i ≤ j + 1, ((machineStep (toMachine δ hS q0) input)^[i] c).workHead = base + j - i := by
  intro j
  induction j with
  | zero =>
    intro hj c hc hih hwh
    have h1 := step_wr δ hS q0 input c q ⟨0, hj⟩ g d hc hih
    simp only [dif_pos rfl] at h1
    refine ⟨?_, ?_⟩
    · rw [Function.iterate_one, h1]
      congr 1
      · rw [hwh]; simp
      · funext z
        rw [Function.update_apply, hwh]
        have := gz_add base g 0 hj
        simp only [Nat.cast_zero, add_zero] at this ⊢
        by_cases hz : z = base
        · subst hz; simp [this]
        · have : ¬ (base ≤ z ∧ z ≤ base) := by omega
          simp only [hz, this, if_false]
    · intro i hi
      interval_cases i
      · simp [hwh]
      · simp [h1, hwh]
  | succ j ih =>
    intro hj c hc hih hwh
    have h1 := step_wr δ hS q0 input c q ⟨j + 1, hj⟩ g d hc hih
    simp only [show j + 1 ≠ 0 from by omega, dif_neg, not_false_eq_true] at h1
    obtain ⟨e1, e2⟩ := ih (by omega) (machineStep (toMachine δ hS q0) input c) (by rw [h1]; rfl)
      (by rw [h1]; exact hih) (by rw [h1]; simp only [hwh]; push_cast; ring)
    refine ⟨?_, ?_⟩
    · rw [Function.iterate_succ_apply, e1, h1]
      congr 1
      funext z
      simp only [Function.update_apply, hwh]
      have hg := gz_add base g (j + 1) hj
      by_cases hz : base ≤ z ∧ z ≤ base + j
      · have h2 : base ≤ z ∧ z ≤ base + ↑(j + 1) := by push_cast; omega
        rw [if_pos hz, if_pos h2]
      · rw [if_neg hz]
        by_cases hz2 : z = base + ↑(j + 1)
        · have h2 : base ≤ z ∧ z ≤ base + ↑(j + 1) := by push_cast at hz2 ⊢; omega
          rw [if_pos hz2, if_pos h2, hz2, hg]
        · have h2 : ¬ (base ≤ z ∧ z ≤ base + ↑(j + 1)) := by push_cast at hz2 ⊢; omega
          rw [if_neg hz2, if_neg h2]
    · intro i hi
      rcases i with _ | i
      · simp [hwh]
      · rw [Function.iterate_succ_apply, e2 i (by omega)]; push_cast; ring
theorem bstep_some (input : List Bool) (bc : BCfg Q S) (q : Q) (hq : bc.state = some q) :
    bstep δ input bc =
      let a := δ q input[bc.ih]? (bc.tape bc.bh)
      ⟨a.next, moveInput bc.ih input.length a.imove, moveWork bc.bh a.bmove,
        Function.update bc.tape bc.bh a.write, bc.out ++ a.emit.toList⟩ := by
  simp [bstep, hq]
include hS in
theorem mvCount_pos (d : HeadMove) : 1 ≤ mvCount S d := by
  cases d <;> simp [mvCount] <;> omega
include hS in
theorem mv_target (base : ℤ) (bh : ℤ) (hb : base = S * bh) (d : HeadMove) :
    base - 1 + (mvCount S d : ℕ) * dirSign d = S * moveWork bh d := by
  subst hb
  cases d <;> simp only [mvCount, dirSign, moveWork]
  · rw [Nat.cast_sub (by omega : 1 ≤ S)]; push_cast; ring
  · push_cast; ring
  · push_cast; ring
theorem block_step (lc : MachineConfiguration (toMachine δ hS q0)) (bc : BCfg Q S)
    (hR : Rel δ hS q0 input lc bc) :
    ∃ n, (∀ i ≤ n, S * bc.bh - S ≤ ((machineStep (toMachine δ hS q0) input)^[i] lc).workHead ∧
        ((machineStep (toMachine δ hS q0) input)^[i] lc).workHead ≤ S * bc.bh + S) ∧
      ((∃ q', (bstep δ input bc).state = some q') →
        Rel δ hS q0 input ((machineStep (toMachine δ hS q0) input)^[n] lc) (bstep δ input bc)) ∧
      ((bstep δ input bc).state = none →
        ((machineStep (toMachine δ hS q0) input)^[n] lc).state = none ∧
        ((machineStep (toMachine δ hS q0) input)^[n] lc).output = (bstep δ input bc).out) := by
  obtain ⟨q, hq, hst, hih, hle, hwh, htape, hout⟩ := hR
  have hR : Rel δ hS q0 input lc bc := ⟨q, hq, hst, hih, hle, hwh, htape, hout⟩
  have hrd := read_phase δ hS q0 input lc bc q hq hR
  set base := (S : ℤ) * bc.bh with hbase
  set C1 := (machineStep (toMachine δ hS q0) input)^[S - 1] lc with hC1
  have eC1 := hrd (S - 1) (by omega)
  have hfull : Function.update (fun i : Fin S => if i.val < S - 1 then bc.tape bc.bh i else false)
      ⟨S - 1, by omega⟩ (lc.tape (base + ↑(S - 1))) = bc.tape bc.bh := by
    funext i
    have := htape bc.bh ⟨S - 1, by omega⟩
    simp only [Function.update_apply]
    by_cases hi : i = ⟨S - 1, by omega⟩
    · subst hi; simpa using this
    · have : i.val < S - 1 := by
        have := i.isLt; have : i.val ≠ S - 1 := fun h => hi (Fin.ext h); omega
      simp [hi, this]
  have hdec := step_dec δ hS q0 input C1 q ⟨S - 1, by omega⟩
    (fun i : Fin S => if i.val < S - 1 then bc.tape bc.bh i else false) (by rw [hC1, eC1]; rfl)
    (by simp; omega)
  rw [hC1, eC1] at hdec
  simp only [hfull] at hdec
  set a := δ q input[lc.inputHead]? (bc.tape bc.bh) with ha
  have hbs := bstep_some δ input bc q hq
  have ha' : δ q input[bc.ih]? (bc.tape bc.bh) = a := by rw [ha, hih]
  rw [ha'] at hbs
  have hS1 : S - 1 + 1 = S := by omega
  have hread_bd : ∀ i ≤ S - 1, base - S ≤ ((machineStep (toMachine δ hS q0) input)^[i] lc).workHead ∧
      ((machineStep (toMachine δ hS q0) input)^[i] lc).workHead ≤ base + S := by
    intro i hi
    rw [hrd i (by omega)]; simp only; constructor <;> push_cast <;> omega
  rcases hnext : a.next with _ | q'
  · 
    refine ⟨S, ?_, ?_, ?_⟩
    · intro i hi
      rcases Nat.lt_or_ge i S with h | h
      · exact hread_bd i (by omega)
      · have : i = S := by omega
        rw [this, iter_pred _ _ S (by omega), eC1, hdec]
        simp only; constructor <;> push_cast <;> omega
    · rintro ⟨q', hq'⟩
      rw [hbs] at hq'; simp [hnext] at hq'
    · intro _
      rw [iter_pred _ _ S (by omega), eC1, hdec, hbs]
      simp only [hnext, hout]
      constructor <;> first | rfl | trivial
  · 
    set C2 := (machineStep (toMachine δ hS q0) input)^[S] lc with hC2
    have eC2 : C2 = ⟨some (enc Q S (q', .wr ⟨S - 1 - 1, by omega⟩ a.write a.bmove)),
        moveInput lc.inputHead input.length a.imove, base + ↑(S - 1) - 1,
        Function.update lc.tape (base + ↑(S - 1)) (a.write ⟨S - 1, by omega⟩),
        lc.output ++ a.emit.toList⟩ := by
      rw [hC2, iter_pred _ _ S (by omega), eC1, hdec]; simp only [hnext]; rfl
    have hih2 : moveInput lc.inputHead input.length a.imove ≤ input.length :=
      moveInput_le _ _ (by omega) _
    obtain ⟨w1, w2⟩ := wr_phase δ hS q0 input q' a.write a.bmove base (S - 1 - 1) (by omega) C2
      (by rw [eC2]; rfl) (by rw [eC2]; exact hih2) (by rw [eC2]; simp only; push_cast; omega)
    set C3 := (machineStep (toMachine δ hS q0) input)^[S - 1 - 1 + 1] C2 with hC3
    obtain ⟨m1, m2⟩ := mv_phase δ hS q0 input C3 q' a.bmove (mvCount S a.bmove) (by
      cases a.bmove <;> simp [mvCount] <;> omega) (mvCount_pos hS _) (by rw [w1]; rfl) (by rw [w1, eC2]; exact hih2)
    refine ⟨S + (S - 1 - 1 + 1) + mvCount S a.bmove, ?_, ?_, ?_⟩
    · intro i hi
      rcases Nat.lt_or_ge i S with h | h
      · exact hread_bd i (by omega)
      rcases Nat.lt_or_ge i (S + (S - 1 - 1 + 1)) with h' | h'
      · obtain ⟨k, rfl⟩ : ∃ k, i = S + k := ⟨i - S, by omega⟩
        rw [run_add, ← hC2, w2 k (by omega)]
        constructor <;> push_cast <;> omega
      · obtain ⟨k, rfl⟩ : ∃ k, i = S + (S - 1 - 1 + 1) + k := ⟨i - (S + (S - 1 - 1 + 1)), by omega⟩
        rw [run_add, run_add, ← hC2, ← hC3, m2 k (by omega), w1]
        simp only
        have hk : k ≤ mvCount S a.bmove := by omega
        cases hm : a.bmove <;> rw [hm] at hk <;> simp [mvCount, dirSign] at hk ⊢ <;>
          constructor <;> push_cast <;> nlinarith
    · rintro ⟨q'', hq''⟩
      rw [run_add, run_add, ← hC2, ← hC3, m1, w1, eC2]
      refine ⟨q', by rw [hbs]; simp [hnext], rfl, by rw [hbs]; simp [hih], by rw [hbs]; exact moveInput_le _ _ hle _, ?_, ?_, ?_⟩
      · simp only [hbs]
        rw [mv_target hS base bc.bh hbase a.bmove]
      · intro p j
        simp only [hbs]
        by_cases hp : p = bc.bh
        · subst hp
          have h1 : base ≤ S * bc.bh + ↑↑j := by rw [hbase]; omega
          by_cases hj : j.val ≤ S - 1 - 1
          · have : S * bc.bh + ↑↑j ≤ base + ↑(S - 1 - 1) := by rw [hbase]; push_cast; omega
            simp only [h1, this, and_self, if_true, Function.update_self]
            simp [gz, hbase]
          · have hj' : j.val = S - 1 := by have := j.isLt; omega
            have : ¬ (S * bc.bh + ↑↑j ≤ base + ↑(S - 1 - 1)) := by rw [hbase]; push_cast; omega
            simp only [h1, this, and_false, if_false, Function.update_self]
            have : (S : ℤ) * bc.bh + ↑↑j = base + ↑(S - 1) := by rw [hbase, hj']
            rw [this, Function.update_self]
            congr 1; exact Fin.ext hj'.symm
        · rw [Function.update_of_ne hp]
          have hne : ¬ (base ≤ S * p + ↑↑j ∧ S * p + ↑↑j ≤ base + ↑(S - 1 - 1)) := by
            rintro ⟨h1, h2⟩
            have := cell_eq (S := S) (p := p) (p' := bc.bh) (j := j.val)
              (j' := (S * p + j - base).toNat) j.isLt (by omega) (by rw [hbase] at h1 h2 ⊢; omega)
            exact hp this.1
          simp only [hne, if_false]
          rw [Function.update_of_ne]
          · exact htape p j
          · intro h
            have := cell_eq (S := S) (p := p) (p' := bc.bh) (j := j.val) (j' := S - 1) j.isLt
              (by omega) (by rw [h, hbase])
            exact hp this.1
      · simp [hbs, hout]
    · intro h; rw [hbs] at h; simp [hnext] at h
theorem bstep_none_iter (c : BCfg Q S) (hc : c.state = none) (t : ℕ) :
    (bstep δ input)^[t] c = c := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih]; simp [bstep, hc]
theorem simulate (B : ℕ) : ∀ (t : ℕ) (bc : BCfg Q S) (lc : MachineConfiguration (toMachine δ hS q0)),
    Rel δ hS q0 input lc bc → ((bstep δ input)^[t] bc).state = none →
    (∀ i < t, 0 ≤ ((bstep δ input)^[i] bc).bh ∧ ((bstep δ input)^[i] bc).bh ≤ B) →
    ∃ T, ((machineStep (toMachine δ hS q0) input)^[T] lc).state = none ∧
      ((machineStep (toMachine δ hS q0) input)^[T] lc).output = ((bstep δ input)^[t] bc).out ∧
      ∀ i ≤ T, ((machineStep (toMachine δ hS q0) input)^[i] lc).workHead.natAbs ≤ S * (B + 1) := by
  intro t
  induction t with
  | zero =>
    intro bc lc hR hn _
    obtain ⟨q, hq, -⟩ := hR
    simp [hq] at hn
  | succ t ih =>
    intro bc lc hR hn hb
    obtain ⟨n, hbd, hsome, hnone⟩ := block_step δ hS q0 input lc bc hR
    have hb0 := hb 0 (by omega)
    simp only [Function.iterate_zero, id] at hb0
    have hbd' : ∀ i ≤ n, ((machineStep (toMachine δ hS q0) input)^[i] lc).workHead.natAbs ≤ S * (B + 1) := by
      intro i hi
      obtain ⟨h1, h2⟩ := hbd i hi
      have : (S : ℤ) * bc.bh ≤ S * B := by
        apply mul_le_mul_of_nonneg_left hb0.2 (by positivity)
      have : (0 : ℤ) ≤ S * bc.bh := by
        apply mul_nonneg (by positivity) hb0.1
      have : ((((machineStep (toMachine δ hS q0) input)^[i] lc).workHead.natAbs : ℕ) : ℤ) ≤
          ((S * (B + 1) : ℕ) : ℤ) := by
        rw [Int.natCast_natAbs]; push_cast; rw [abs_le]; constructor <;> nlinarith
      exact_mod_cast this
    rcases hst : (bstep δ input bc).state with _ | q'
    · obtain ⟨e1, e2⟩ := hnone hst
      refine ⟨n, e1, ?_, hbd'⟩
      rw [e2, Function.iterate_succ_apply, bstep_none_iter δ input _ hst]
    · have hR' := hsome ⟨q', hst⟩
      rw [Function.iterate_succ_apply] at hn
      obtain ⟨T, h1, h2, h3⟩ := ih (bstep δ input bc) _ hR' hn (by
        intro i hi; have := hb (i + 1) (by omega); rwa [Function.iterate_succ_apply] at this)
      refine ⟨n + T, by rw [run_add]; exact h1, by rw [run_add, h2, Function.iterate_succ_apply], ?_⟩
      intro i hi
      rcases Nat.lt_or_ge i n with h | h
      · exact hbd' i h.le
      · obtain ⟨k, rfl⟩ : ∃ k, i = n + k := ⟨i - n, by omega⟩
        rw [run_add]; exact h3 k (by omega)
def bstart (q0 : Q) : BCfg Q S := ⟨some q0, 0, 0, fun _ _ => false, []⟩
theorem generates (B t : ℕ) (hhalt : ((bstep δ input)^[t] (bstart q0)).state = none)
    (hb : ∀ i < t, 0 ≤ ((bstep δ input)^[i] (bstart q0)).bh ∧
      ((bstep δ input)^[i] (bstart q0)).bh ≤ B) :
    GeneratesWithin (toMachine δ hS q0) input ((bstep δ input)^[t] (bstart q0)).out (S * (B + 1)) := by
  have hR : Rel δ hS q0 input (machineStart (toMachine δ hS q0)) (bstart q0) := by
    refine ⟨q0, rfl, rfl, rfl, by simp [bstart], by simp [machineStart, bstart], ?_, rfl⟩
    intro p j; simp [machineStart, bstart]
  obtain ⟨T, h1, h2, h3⟩ := simulate δ hS q0 input B t _ _ hR hhalt hb
  refine ⟨T, ?_, ?_, ?_⟩
  · rw [machineRun_eq]; exact h1
  · rw [machineRun_eq]; exact h2
  · intro i hi; rw [machineRun_eq]; exact h3 i hi
end sim
end CMB
end UC
end CommutativeRankNC.Approximation
namespace CommutativeRankNC.Approximation
namespace UC
namespace CMR
open CMB Classical
theorem inc_bits (v : ℕ) : ∃ k, (∀ i < k, v.testBit i = true) ∧ v.testBit k = false ∧
    ∀ i, (v + 1).testBit i = (if i < k then false else if i = k then true else v.testBit i) := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
  rcases Nat.mod_two_eq_zero_or_one v with h | h
  · refine ⟨0, by simp, by simp [Nat.testBit_zero, h], fun i => ?_⟩
    rcases i with _ | i
    · simp [Nat.testBit_zero]; omega
    · simp only [Nat.testBit_succ]
      have : (v + 1) / 2 = v / 2 := by omega
      simp [this]
  · obtain ⟨k, h1, h2, h3⟩ := ih (v / 2) (by omega)
    have e : (v + 1) / 2 = v / 2 + 1 := by omega
    refine ⟨k + 1, fun i hi => ?_, by rw [Nat.testBit_succ]; exact h2, fun i => ?_⟩
    · rcases i with _ | i
      · simp [Nat.testBit_zero, h]
      · rw [Nat.testBit_succ]; exact h1 i (by omega)
    · rcases i with _ | i
      · simp [Nat.testBit_zero]; omega
      · rw [Nat.testBit_succ, Nat.testBit_succ, e, h3 i]
        split_ifs <;> first | rfl | omega
theorem dec_bits (v : ℕ) (hv : 0 < v) : ∃ k, (∀ i < k, v.testBit i = false) ∧ v.testBit k = true ∧
    ∀ i, (v - 1).testBit i = (if i < k then true else if i = k then false else v.testBit i) := by
  obtain ⟨k, h1, h2, h3⟩ := inc_bits (v - 1)
  have e : v - 1 + 1 = v := by omega
  rw [e] at h3
  refine ⟨k, fun i hi => by rw [h3 i]; simp [hi], by rw [h3 k]; simp, fun i => ?_⟩
  rw [h3 i]
  split_ifs with a b
  · exact h1 i a
  · subst b; exact h2
  · rfl
inductive Instr where
  | jmp (n : ℕ)
  | inc (r n : ℕ)
  | dec (r n : ℕ)
  | ifz (r z nz : ℕ)
  | emit (b : Bool) (n : ℕ)
  | rdin (s z : ℕ)
  | org (n : ℕ)
  | halt
inductive Phase where
  | main | ret | pre | fill | retZ | retNZ
  deriving DecidableEq
def Phase.code : Phase → Fin 6
  | .main => 0 | .ret => 1 | .pre => 2 | .fill => 3 | .retZ => 4 | .retNZ => 5
noncomputable instance : Fintype Phase :=
  Fintype.ofInjective Phase.code (by intro a b h; cases a <;> cases b <;> first | rfl | cases h)
variable (K : ℕ)
abbrev Blk := Fin (K + 2) → Bool
def orgB (g : Blk K) : Bool := g ⟨0, by omega⟩
def vldB (g : Blk K) : Bool := g ⟨1, by omega⟩
def bitB (r : ℕ) (g : Blk K) : Bool := if h : r < K then g ⟨r + 2, by omega⟩ else false
def setOrg (g : Blk K) : Blk K := Function.update g ⟨0, by omega⟩ true
def setVld (g : Blk K) : Blk K := Function.update g ⟨1, by omega⟩ true
def setBit (r : ℕ) (b : Bool) (g : Blk K) : Blk K :=
  if h : r < K then Function.update g ⟨r + 2, by omega⟩ b else g
variable (code : List Instr)
abbrev RQ := Fin code.length × Phase
def goto (n : ℕ) (ph : Phase) : Option (RQ code) :=
  if h : n < code.length then some (⟨n, h⟩, ph) else none
def mk (next : Option (RQ code)) (im bm : HeadMove) (w : Blk K) (e : Option Bool) :
    BAct (RQ code) (K + 2) := ⟨next, im, bm, w, e⟩
def retAct (ℓ : Fin code.length) (ph : Phase) (target : ℕ) (g : Blk K) : BAct (RQ code) (K + 2) :=
  if orgB K g then mk K code (goto code target .main) .stay .stay g none
  else mk K code (some (ℓ, ph)) .stay .left g none
def act (ins : Instr) (ℓ : Fin code.length) (ph : Phase) (i : Option Bool) (g : Blk K) :
    BAct (RQ code) (K + 2) :=
    match ins, ph with
    | .jmp n, _ => mk K code (goto code n .main) .stay .stay g none
    | .org n, _ => mk K code (goto code n .main) .stay .stay (setOrg K g) none
    | .emit b n, _ => mk K code (goto code n .main) .stay .stay g (some b)
    | .halt, _ => mk K code none .stay .stay g none
    | .rdin s z, _ =>
      if i = some true then mk K code (goto code s .main) .right .stay g none
      else mk K code (goto code z .main) .stay .stay g none
    | .inc r _, .main =>
      if bitB K r g then mk K code (some (ℓ, .main)) .stay .right (setBit K r false g) none
      else mk K code (some (ℓ, .ret)) .stay .stay (setVld K (setBit K r true g)) none
    | .inc _ n, _ => retAct K code ℓ ph n g
    | .dec r _, .main =>
      if ¬ vldB K g then mk K code (some (ℓ, .ret)) .stay .stay g none
      else if bitB K r g then mk K code (some (ℓ, .pre)) .stay .stay (setBit K r false g) none
      else mk K code (some (ℓ, .main)) .stay .right g none
    | .dec _ n, .pre =>
      if orgB K g then mk K code (goto code n .main) .stay .stay g none
      else mk K code (some (ℓ, .fill)) .stay .left g none
    | .dec r n, .fill =>
      if orgB K g then mk K code (goto code n .main) .stay .stay (setBit K r true g) none
      else mk K code (some (ℓ, .fill)) .stay .left (setBit K r true g) none
    | .dec _ n, _ => retAct K code ℓ ph n g
    | .ifz r _ _, .main =>
      if ¬ vldB K g then mk K code (some (ℓ, .retZ)) .stay .stay g none
      else if bitB K r g then mk K code (some (ℓ, .retNZ)) .stay .stay g none
      else mk K code (some (ℓ, .main)) .stay .right g none
    | .ifz _ _ nz, .retNZ => retAct K code ℓ ph nz g
    | .ifz _ z _, _ => retAct K code ℓ ph z g
def δ (x : RQ code) (i : Option Bool) (g : Blk K) : BAct (RQ code) (K + 2) :=
  act K code (code.get x.1) x.1 x.2 i g
def encF (B : ℕ → ℕ → Bool) (L : ℕ) : ℤ → Blk K := fun p j =>
  if p < 0 then false
  else if j.val = 0 then decide (p = 0)
  else if j.val = 1 then decide (p.toNat < L)
  else B (j.val - 2) p.toNat
theorem orgB_encF (B : ℕ → ℕ → Bool) (L q : ℕ) : orgB K (encF K B L q) = decide (q = 0) := by
  simp [orgB, encF]
theorem vldB_encF (B : ℕ → ℕ → Bool) (L q : ℕ) : vldB K (encF K B L q) = decide (q < L) := by
  simp [vldB, encF]
theorem bitB_encF (B : ℕ → ℕ → Bool) (L q r : ℕ) (hr : r < K) :
    bitB K r (encF K B L q) = B r q := by
  simp [bitB, encF, hr]
theorem encF_setBit (B : ℕ → ℕ → Bool) (L q r : ℕ) (hr : r < K) (b : Bool) :
    Function.update (encF K B L) (q : ℤ) (setBit K r b (encF K B L q)) =
      encF K (Function.update B r (Function.update (B r) q b)) L := by
  funext p j
  by_cases hp : p = q
  · subst hp
    simp only [Function.update_self, setBit, dif_pos hr]
    by_cases hj : j = ⟨r + 2, by omega⟩
    · subst hj; simp [encF]
    · rw [Function.update_of_ne hj]
      have : j.val ≠ r + 2 := fun h => hj (Fin.ext h)
      simp only [encF]
      split_ifs <;> try rfl
      rw [Function.update_of_ne (by omega)]
  · rw [Function.update_of_ne hp]
    simp only [encF]
    split_ifs with h1 h2 h3 <;> try rfl
    by_cases hr' : j.val - 2 = r
    · rw [hr', Function.update_self, Function.update_of_ne]
      omega
    · rw [Function.update_of_ne hr']
theorem encF_setVld (B : ℕ → ℕ → Bool) (L q : ℕ) (hq : q ≤ L) :
    Function.update (encF K B L) (q : ℤ) (setVld K (encF K B L q)) = encF K B (max L (q + 1)) := by
  funext p j
  by_cases hp : p = q
  · subst hp
    simp only [Function.update_self, setVld]
    by_cases hj : j = ⟨1, by omega⟩
    · subst hj; simp [encF]
    · rw [Function.update_of_ne hj]
      have : j.val ≠ 1 := fun h => hj (Fin.ext h)
      simp [encF, this]
  · rw [Function.update_of_ne hp]
    simp only [encF]
    split_ifs <;> try rfl
    simp only [decide_eq_decide]
    omega
theorem encF_setVldBit (B : ℕ → ℕ → Bool) (L q r : ℕ) (hr : r < K) (hq : q ≤ L) :
    Function.update (encF K B L) (q : ℤ) (setVld K (setBit K r true (encF K B L q))) =
      encF K (Function.update B r (Function.update (B r) q true)) (max L (q + 1)) := by
  have h1 := encF_setBit K B L q r hr true
  have h2 : setBit K r true (encF K B L q) =
      encF K (Function.update B r (Function.update (B r) q true)) L q := by
    rw [← h1, Function.update_self]
  rw [h2, ← encF_setVld K _ L q hq, ← h1, Function.update_idem, h1]
section run
variable (input : List Bool) (Bd : ℕ)
def Reach (c c' : BCfg (RQ code) (K + 2)) : Prop :=
  ∃ t, (bstep (δ K code) input)^[t] c = c' ∧
    ∀ i < t, 0 ≤ ((bstep (δ K code) input)^[i] c).bh ∧ ((bstep (δ K code) input)^[i] c).bh ≤ Bd
theorem Reach.refl (c : BCfg (RQ code) (K + 2)) : Reach K code input Bd c c :=
  ⟨0, rfl, fun i h => absurd h (Nat.not_lt_zero i)⟩
theorem Reach.trans {a b c : BCfg (RQ code) (K + 2)} (h1 : Reach K code input Bd a b)
    (h2 : Reach K code input Bd b c) : Reach K code input Bd a c := by
  obtain ⟨t1, e1, b1⟩ := h1
  obtain ⟨t2, e2, b2⟩ := h2
  refine ⟨t2 + t1, by rw [Function.iterate_add_apply, e1, e2], ?_⟩
  intro i hi
  rcases Nat.lt_or_ge i t1 with h | h
  · exact b1 i h
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + t1 := ⟨i - t1, by omega⟩
    rw [Function.iterate_add_apply, e1]; exact b2 j (by omega)
theorem Reach.congr {a b b' : BCfg (RQ code) (K + 2)} (h : Reach K code input Bd a b)
    (e : b = b') : Reach K code input Bd a b' := e ▸ h
theorem reach1 (ℓ : Fin code.length) (ph : Phase) (ih : ℕ) (bh : ℤ) (tape : ℤ → Blk K)
    (out : List Bool) (next : Option (RQ code)) (im bm : HeadMove) (w : Blk K) (e : Option Bool)
    (ha : act K code (code.get ℓ) ℓ ph input[ih]? (tape bh) = mk K code next im bm w e)
    (h0 : 0 ≤ bh) (h1 : bh ≤ Bd) (c' : BCfg (RQ code) (K + 2))
    (hc : c' = ⟨next, moveInput ih input.length im, moveWork bh bm, Function.update tape bh w,
      out ++ e.toList⟩) :
    Reach K code input Bd ⟨some (ℓ, ph), ih, bh, tape, out⟩ c' := by
  refine ⟨1, ?_, ?_⟩
  · rw [hc]
    rw [Function.iterate_one]
    simp only [bstep]
    rw [show δ K code (ℓ, ph) = act K code (code.get ℓ) ℓ ph from rfl, ha]
    rfl
  · intro i hi
    obtain rfl : i = 0 := by omega
    exact ⟨h0, h1⟩
theorem cfg_eq {a b : Option (RQ code)} {i1 i2 : ℕ} {h1 h2 : ℤ} {t1 t2 : ℤ → Blk K}
    {o1 o2 : List Bool} (ha : a = b) (hi : i1 = i2) (hh : h1 = h2) (ht : t1 = t2) (ho : o1 = o2) :
    (⟨a, i1, h1, t1, o1⟩ : BCfg (RQ code) (K + 2)) = ⟨b, i2, h2, t2, o2⟩ := by
  subst ha hi hh ht ho; rfl
theorem mi_stay (ih : ℕ) (hih : ih ≤ input.length) : moveInput ih input.length .stay = ih := by
  simp [moveInput]; omega
theorem ret_run (ℓ : Fin code.length) (ph : Phase) (target : ℕ)
    (hret : ∀ i g, act K code (code.get ℓ) ℓ ph i g = retAct K code ℓ ph target g)
    (ih : ℕ) (hih : ih ≤ input.length) (tape : ℤ → Blk K) (out : List Bool)
    (horg : ∀ p : ℕ, orgB K (tape p) = decide (p = 0)) :
    ∀ q : ℕ, q ≤ Bd →
      Reach K code input Bd ⟨some (ℓ, ph), ih, q, tape, out⟩
        ⟨goto code target .main, ih, 0, tape, out⟩ := by
  intro q
  induction q with
  | zero =>
    intro _
    have h0 := horg 0
    simp only [decide_true] at h0
    refine reach1 K code input Bd ℓ ph ih _ tape out (goto code target .main) .stay .stay
      (tape (0 : ℕ)) none ?_
      (by simp) (by simp) _ ?_
    · rw [hret]; simp only [retAct]; rw [if_pos (by simpa using h0)]
    · apply cfg_eq K code rfl (mi_stay input ih hih).symm (by simp [moveWork])
        (by simp) (by simp)
  | succ q ihq =>
    intro hq
    have h0 := horg (q + 1)
    simp only [Nat.add_one_ne_zero, decide_false] at h0
    refine (reach1 K code input Bd ℓ ph ih _ tape out (some (ℓ, ph)) .stay .left
      (tape ((q + 1 : ℕ) : ℤ)) none ?_ (by omega) (by omega) _ rfl).trans K code input Bd ?_
    · rw [hret]; simp only [retAct]; rw [if_neg (by rw [h0]; simp)]
    · rw [mi_stay input ih hih, Function.update_eq_self, Option.toList_none, List.append_nil]
      have : moveWork ((q + 1 : ℕ) : ℤ) .left = (q : ℤ) := by simp [moveWork]
      rw [this]
      exact ihq (by omega)
theorem encF_setBit' (B B1 : ℕ → ℕ → Bool) (L q r : ℕ) (hr : r < K) (b : Bool)
    (hB1 : ∀ r' i, B1 r' i = if r' = r ∧ i = q then b else B r' i) :
    Function.update (encF K B L) (q : ℤ) (setBit K r b (encF K B L q)) = encF K B1 L := by
  rw [encF_setBit K B L q r hr b]
  congr 1
  funext r' i
  rw [hB1]
  by_cases h : r' = r
  · subst h
    simp only [Function.update_self, Function.update_apply, true_and]
  · simp only [Function.update_of_ne h, h, false_and, if_false]
theorem skip_scan (ℓ : Fin code.length) (r : ℕ) (hr : r < K)
    (hmv : ∀ i g, vldB K g = true → bitB K r g = false →
      act K code (code.get ℓ) ℓ .main i g = mk K code (some (ℓ, .main)) .stay .right g none)
    (ih : ℕ) (hih : ih ≤ input.length) (B : ℕ → ℕ → Bool) (L : ℕ) (out : List Bool) (k : ℕ)
    (hkL : k ≤ L) (hkB : k ≤ Bd) :
    ∀ d q : ℕ, q + d = k → (∀ i, q ≤ i → i < k → B r i = false) →
      Reach K code input Bd ⟨some (ℓ, .main), ih, q, encF K B L, out⟩
        ⟨some (ℓ, .main), ih, k, encF K B L, out⟩ := by
  intro d
  induction d with
  | zero =>
    intro q hq _
    obtain rfl : q = k := by omega
    exact Reach.refl K code input Bd _
  | succ d ihd =>
    intro q hq hB
    refine (reach1 K code input Bd ℓ .main ih q (encF K B L) out (some (ℓ, .main)) .stay .right
      (encF K B L q) none ?_ (by omega) (by omega) _ rfl).trans K code input Bd ?_
    · apply hmv
      · rw [vldB_encF]; simp; omega
      · rw [bitB_encF K B L q r hr]; exact hB q le_rfl (by omega)
    · rw [mi_stay input ih hih, Function.update_eq_self, Option.toList_none, List.append_nil]
      have : moveWork (q : ℤ) .right = ((q + 1 : ℕ) : ℤ) := by simp [moveWork]
      rw [this]
      exact ihd (q + 1) (by omega) (fun i h1 h2 => hB i (by omega) h2)
theorem inc_scan (ℓ : Fin code.length) (r : ℕ) (hr : r < K)
    (hinc : ∀ i g, bitB K r g = true →
      act K code (code.get ℓ) ℓ .main i g =
        mk K code (some (ℓ, .main)) .stay .right (setBit K r false g) none)
    (ih : ℕ) (hih : ih ≤ input.length) (L : ℕ) (out : List Bool) (k : ℕ) (hkB : k ≤ Bd) :
    ∀ d q : ℕ, ∀ B B' : ℕ → ℕ → Bool, q + d = k → (∀ i, q ≤ i → i < k → B r i = true) →
      (∀ r' i, B' r' i = if r' = r ∧ q ≤ i ∧ i < k then false else B r' i) →
      Reach K code input Bd ⟨some (ℓ, .main), ih, q, encF K B L, out⟩
        ⟨some (ℓ, .main), ih, k, encF K B' L, out⟩ := by
  intro d
  induction d with
  | zero =>
    intro q B B' hq _ hB'
    obtain rfl : q = k := by omega
    have : B' = B := by
      funext r' i; rw [hB']; rw [if_neg (by omega)]
    rw [this]
    exact Reach.refl K code input Bd _
  | succ d ihd =>
    intro q B B' hq hB hB'
    have hB1 := encF_setBit' K B (fun r' i => if r' = r ∧ i = q then false else B r' i) L q r hr
      false (fun _ _ => rfl)
    refine (reach1 K code input Bd ℓ .main ih q (encF K B L) out (some (ℓ, .main)) .stay .right
      (setBit K r false (encF K B L q)) none ?_ (by omega) (by omega) _ rfl).trans K code input Bd ?_
    · apply hinc
      rw [bitB_encF K B L q r hr]; exact hB q le_rfl (by omega)
    · rw [mi_stay input ih hih, hB1, Option.toList_none, List.append_nil]
      have : moveWork (q : ℤ) .right = ((q + 1 : ℕ) : ℤ) := by simp [moveWork]
      rw [this]
      refine ihd (q + 1) _ B' (by omega) ?_ ?_
      · intro i h1 h2
        simp only
        rw [if_neg (by omega)]
        exact hB i (by omega) h2
      · intro r' i
        rw [hB' r' i]
        by_cases h : r' = r
        · subst h
          simp only [true_and]
          split_ifs <;> first | rfl | omega
        · simp only [h, false_and, if_false]
theorem fill_run (ℓ : Fin code.length) (r n : ℕ) (hr : r < K)
    (hfill : ∀ i g, act K code (code.get ℓ) ℓ .fill i g =
      if orgB K g = true then mk K code (goto code n .main) .stay .stay (setBit K r true g) none
      else mk K code (some (ℓ, .fill)) .stay .left (setBit K r true g) none)
    (ih : ℕ) (hih : ih ≤ input.length) (L : ℕ) (out : List Bool) :
    ∀ q : ℕ, q ≤ Bd → ∀ B B' : ℕ → ℕ → Bool,
      (∀ r' i, B' r' i = if r' = r ∧ i ≤ q then true else B r' i) →
      Reach K code input Bd ⟨some (ℓ, .fill), ih, q, encF K B L, out⟩
        ⟨goto code n .main, ih, 0, encF K B' L, out⟩ := by
  intro q
  induction q with
  | zero =>
    intro _ B B' hB'
    have hB1 := encF_setBit' K B B' L 0 r hr true (by
      intro r' i; rw [hB']; by_cases h : r' = r
      · subst h; simp only [true_and]; split_ifs <;> first | rfl | omega
      · simp only [h, false_and, if_false])
    refine reach1 K code input Bd ℓ .fill ih _ (encF K B L) out (goto code n .main) .stay .stay
      (setBit K r true (encF K B L ((0 : ℕ) : ℤ))) none ?_ (by simp) (by simp) _ ?_
    · rw [hfill, if_pos (by rw [orgB_encF]; simp)]
    · apply cfg_eq K code rfl (mi_stay input ih hih).symm (by simp [moveWork])
        (by rw [hB1]) (by simp)
  | succ q ihq =>
    intro hq B B' hB'
    have hB1 := encF_setBit' K B (fun r' i => if r' = r ∧ i = q + 1 then true else B r' i) L
      (q + 1) r hr true (fun _ _ => rfl)
    refine (reach1 K code input Bd ℓ .fill ih _ (encF K B L) out (some (ℓ, .fill)) .stay .left
      (setBit K r true (encF K B L ((q + 1 : ℕ) : ℤ))) none ?_ (by omega) (by omega) _ rfl).trans
      K code input Bd ?_
    · rw [hfill, if_neg (by rw [orgB_encF]; simp)]
    · rw [mi_stay input ih hih, hB1, Option.toList_none, List.append_nil]
      have : moveWork ((q + 1 : ℕ) : ℤ) .left = (q : ℤ) := by simp [moveWork]
      rw [this]
      refine ihq (by omega) _ B' ?_
      intro r' i
      rw [hB' r' i]
      by_cases h : r' = r
      · subst h
        simp only [true_and]
        split_ifs <;> first | rfl | omega
      · simp only [h, false_and, if_false]
theorem goto_of (b : ℕ) (ins : Instr) (hb : code[b]? = some ins) :
    ∃ ℓ : Fin code.length, goto code b .main = some (ℓ, .main) ∧ code.get ℓ = ins := by
  obtain ⟨h, e⟩ := List.getElem?_eq_some_iff.mp hb
  exact ⟨⟨b, h⟩, by simp [goto, h], by simp [e]⟩
theorem lt_of_pow2 {a b : ℕ} (h : 2 ^ a < 2 ^ b) : a < b := by
  by_contra hc
  have := Nat.pow_le_pow_right (show 2 > 0 by norm_num) (show b ≤ a by omega)
  omega
def bits (regs : ℕ → ℕ) : ℕ → ℕ → Bool := fun r q => (regs r).testBit q
theorem inc_run (b r n : ℕ) (hb : code[b]? = some (.inc r n)) (hr : r < K)
    (ih : ℕ) (hih : ih ≤ input.length) (out : List Bool) (regs : ℕ → ℕ) (L : ℕ) (hLB : L ≤ Bd)
    (hgood : ∀ r' < K, regs r' < 2 ^ L) (hW : regs r + 1 < 2 ^ Bd) :
    ∃ L', L' ≤ Bd ∧ (∀ r' < K, Function.update regs r (regs r + 1) r' < 2 ^ L') ∧
      Reach K code input Bd ⟨goto code b .main, ih, 0, encF K (bits regs) L, out⟩
        ⟨goto code n .main, ih, 0, encF K (bits (Function.update regs r (regs r + 1))) L', out⟩ := by
  obtain ⟨ℓ, hg, hℓ⟩ := goto_of code b _ hb
  rw [hg]
  obtain ⟨k, h1, h2, h3⟩ := inc_bits (regs r)
  have hkL : k ≤ L := by
    by_contra hc
    have := h1 L (by omega)
    rw [Nat.testBit_eq_false_of_lt (hgood r hr)] at this
    exact Bool.false_ne_true this
  have hkW : k < Bd := by
    have h4 : (regs r + 1).testBit k = true := by rw [h3 k]; simp
    have := Nat.ge_two_pow_of_testBit h4
    exact lt_of_pow2 (by omega)
  refine ⟨max L (k + 1), by omega, ?_, ?_⟩
  · intro r' hr'
    by_cases h : r' = r
    · subst h
      rw [Function.update_self]
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      rw [h3 i, if_neg (by omega), if_neg (by omega)]
      exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (hgood r' hr')
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
    · rw [Function.update_of_ne h]
      exact lt_of_lt_of_le (hgood r' hr') (Nat.pow_le_pow_right (by norm_num) (by omega))
  · let B1 : ℕ → ℕ → Bool := fun r' i => if r' = r ∧ i < k then false else bits regs r' i
    have s1 := inc_scan K code input Bd ℓ r hr
      (by intro i g hg; rw [hℓ]; simp only [act]; rw [if_pos hg]) ih hih L out k (by omega)
      k 0 (bits regs) B1 (by omega) (fun i _ hi => h1 i hi) (by intro r' i; simp [B1])
    have hset := encF_setVldBit K B1 L k r hr hkL
    have ha : act K code (code.get ℓ) ℓ .main input[ih]? (encF K B1 L k) =
        mk K code (some (ℓ, .ret)) .stay .stay (setVld K (setBit K r true (encF K B1 L k))) none := by
      rw [hℓ]; simp only [act]
      rw [if_neg (by rw [bitB_encF K B1 L k r hr]; simp [B1, bits, h2])]
    have s2 := reach1 K code input Bd ℓ .main ih k (encF K B1 L) out _ _ _ _ _ ha (by omega)
      (by omega)
      ⟨some (ℓ, .ret), ih, k, encF K (Function.update B1 r (Function.update (B1 r) k true))
        (max L (k + 1)), out⟩
      (cfg_eq K code rfl (mi_stay input ih hih).symm (by simp [moveWork]) hset.symm (by simp))
    have s3 := ret_run K code input Bd ℓ .ret n (by intro i g; rw [hℓ]; try rfl) ih hih
      (encF K (Function.update B1 r (Function.update (B1 r) k true)) (max L (k + 1))) out
      (fun p => orgB_encF K _ _ p) k (by omega)
    have hB2 : Function.update B1 r (Function.update (B1 r) k true) =
        bits (Function.update regs r (regs r + 1)) := by
      funext r' i
      by_cases h : r' = r
      · subst h
        simp only [Function.update_self, Function.update_apply, B1, bits, true_and]
        rw [h3 i]
        split_ifs <;> first | rfl | omega
      · simp only [Function.update_of_ne h, B1, bits, h, false_and, if_false]
    rw [← hB2]
    exact s1.trans K code input Bd (s2.trans K code input Bd s3)
theorem dec_run (b r n : ℕ) (hb : code[b]? = some (.dec r n)) (hr : r < K)
    (ih : ℕ) (hih : ih ≤ input.length) (out : List Bool) (regs : ℕ → ℕ) (L : ℕ) (hLB : L ≤ Bd)
    (hgood : ∀ r' < K, regs r' < 2 ^ L) :
    Reach K code input Bd ⟨goto code b .main, ih, 0, encF K (bits regs) L, out⟩
      ⟨goto code n .main, ih, 0, encF K (bits (Function.update regs r (regs r - 1))) L, out⟩ := by
  obtain ⟨ℓ, hg, hℓ⟩ := goto_of code b _ hb
  rw [hg]
  have hmv : ∀ i g, vldB K g = true → bitB K r g = false →
      act K code (code.get ℓ) ℓ .main i g = mk K code (some (ℓ, .main)) .stay .right g none := by
    intro i g h1 h2; rw [hℓ]; simp only [act]; rw [if_neg (by simp [h1]), if_neg (by simp [h2])]
  rcases Nat.eq_zero_or_pos (regs r) with hv | hv
  · have he : Function.update regs r (regs r - 1) = regs := by
      rw [show regs r - 1 = regs r by omega]; exact Function.update_eq_self r regs
    rw [he]
    have s1 := skip_scan K code input Bd ℓ r hr hmv ih hih (bits regs) L out L le_rfl hLB L 0
      (by omega) (by intro i _ _; simp [bits, hv])
    have ha : act K code (code.get ℓ) ℓ .main input[ih]? (encF K (bits regs) L L) =
        mk K code (some (ℓ, .ret)) .stay .stay (encF K (bits regs) L L) none := by
      rw [hℓ]; simp only [act]; rw [if_pos (by rw [vldB_encF]; simp)]
    have s2 := reach1 K code input Bd ℓ .main ih L (encF K (bits regs) L) out _ _ _ _ _ ha
      (by omega) (by omega) ⟨some (ℓ, .ret), ih, L, encF K (bits regs) L, out⟩
      (cfg_eq K code rfl (mi_stay input ih hih).symm (by simp [moveWork])
        (Function.update_eq_self _ _).symm (by simp))
    have s3 := ret_run K code input Bd ℓ .ret n (by intro i g; rw [hℓ]; try rfl) ih hih
      (encF K (bits regs) L) out (fun p => orgB_encF K _ L p) L hLB
    exact s1.trans K code input Bd (s2.trans K code input Bd s3)
  · obtain ⟨k, h1, h2, h3⟩ := dec_bits (regs r) hv
    have hkL : k < L := by
      have := Nat.ge_two_pow_of_testBit h2
      have := hgood r hr
      exact lt_of_pow2 (by omega)
    have s1 := skip_scan K code input Bd ℓ r hr hmv ih hih (bits regs) L out k (by omega)
      (by omega) k 0 (by omega) (fun i _ hi => h1 i hi)
    let B1 : ℕ → ℕ → Bool := fun r' i => if r' = r ∧ i = k then false else bits regs r' i
    have hset1 := encF_setBit' K (bits regs) B1 L k r hr false (fun _ _ => rfl)
    have ha2 : act K code (code.get ℓ) ℓ .main input[ih]? (encF K (bits regs) L k) =
        mk K code (some (ℓ, .pre)) .stay .stay (setBit K r false (encF K (bits regs) L k)) none := by
      rw [hℓ]; simp only [act]
      rw [if_neg (by rw [vldB_encF]; simp; omega), if_pos (by rw [bitB_encF K _ L k r hr]; exact h2)]
    have s2 := reach1 K code input Bd ℓ .main ih k (encF K (bits regs) L) out _ _ _ _ _ ha2
      (by omega) (by omega) ⟨some (ℓ, .pre), ih, k, encF K B1 L, out⟩
      (cfg_eq K code rfl (mi_stay input ih hih).symm (by simp [moveWork]) hset1.symm (by simp))
    refine s1.trans K code input Bd (s2.trans K code input Bd ?_)
    clear s1 s2 hset1 ha2
    rcases k with _ | k'
    · have ha3 : act K code (code.get ℓ) ℓ .pre input[ih]? (encF K B1 L ((0 : ℕ) : ℤ)) =
          mk K code (goto code n .main) .stay .stay (encF K B1 L ((0 : ℕ) : ℤ)) none := by
        rw [hℓ]; simp only [act]; rw [if_pos (by rw [orgB_encF]; simp)]
      have hBf : B1 = bits (Function.update regs r (regs r - 1)) := by
        funext r' i
        by_cases h : r' = r
        · subst h
          simp only [Function.update_self, B1, bits, true_and]
          rw [h3 i]
          split_ifs <;> first | rfl | omega
        · simp only [Function.update_of_ne h, B1, bits, h, false_and, if_false]
      rw [← hBf]
      exact reach1 K code input Bd ℓ .pre ih _ (encF K B1 L) out _ _ _ _ _ ha3
        (by omega) (by omega) _
        (cfg_eq K code rfl (mi_stay input ih hih).symm (by simp [moveWork])
          (Function.update_eq_self _ _).symm (by simp))
    · have ha3 : act K code (code.get ℓ) ℓ .pre input[ih]? (encF K B1 L ((k' + 1 : ℕ) : ℤ)) =
          mk K code (some (ℓ, .fill)) .stay .left (encF K B1 L ((k' + 1 : ℕ) : ℤ)) none := by
        rw [hℓ]; simp only [act]; rw [if_neg (by rw [orgB_encF]; simp)]
      have s3 := reach1 K code input Bd ℓ .pre ih _ (encF K B1 L) out _ _ _ _ _ ha3
        (by omega) (by omega) ⟨some (ℓ, .fill), ih, k', encF K B1 L, out⟩
        (cfg_eq K code rfl (mi_stay input ih hih).symm (by simp [moveWork])
          (Function.update_eq_self _ _).symm (by simp))
      have s4 := fill_run K code input Bd ℓ r n hr (by intro i g; rw [hℓ]; try rfl) ih hih L out
        k' (by omega) B1 (bits (Function.update regs r (regs r - 1))) (by
          intro r' i
          by_cases h : r' = r
          · subst h
            simp only [Function.update_self, B1, bits, true_and]
            rw [h3 i]
            split_ifs <;> first | rfl | omega
          · simp only [Function.update_of_ne h, B1, bits, h, false_and, if_false])
      exact s3.trans K code input Bd s4
theorem ifz_run (b r z nz : ℕ) (hb : code[b]? = some (.ifz r z nz)) (hr : r < K)
    (ih : ℕ) (hih : ih ≤ input.length) (out : List Bool) (regs : ℕ → ℕ) (L : ℕ) (hLB : L ≤ Bd)
    (hgood : ∀ r' < K, regs r' < 2 ^ L) :
    Reach K code input Bd ⟨goto code b .main, ih, 0, encF K (bits regs) L, out⟩
      ⟨goto code (if regs r = 0 then z else nz) .main, ih, 0, encF K (bits regs) L, out⟩ := by
  obtain ⟨ℓ, hg, hℓ⟩ := goto_of code b _ hb
  rw [hg]
  have hmv : ∀ i g, vldB K g = true → bitB K r g = false →
      act K code (code.get ℓ) ℓ .main i g = mk K code (some (ℓ, .main)) .stay .right g none := by
    intro i g h1 h2; rw [hℓ]; simp only [act]; rw [if_neg (by simp [h1]), if_neg (by simp [h2])]
  rcases Nat.eq_zero_or_pos (regs r) with hv | hv
  · rw [if_pos hv]
    have s1 := skip_scan K code input Bd ℓ r hr hmv ih hih (bits regs) L out L le_rfl hLB L 0
      (by omega) (by intro i _ _; simp [bits, hv])
    have ha : act K code (code.get ℓ) ℓ .main input[ih]? (encF K (bits regs) L L) =
        mk K code (some (ℓ, .retZ)) .stay .stay (encF K (bits regs) L L) none := by
      rw [hℓ]; simp only [act]; rw [if_pos (by rw [vldB_encF]; simp)]
    have s2 := reach1 K code input Bd ℓ .main ih L (encF K (bits regs) L) out _ _ _ _ _ ha
      (by omega) (by omega) ⟨some (ℓ, .retZ), ih, L, encF K (bits regs) L, out⟩
      (cfg_eq K code rfl (mi_stay input ih hih).symm (by simp [moveWork])
        (Function.update_eq_self _ _).symm (by simp))
    have s3 := ret_run K code input Bd ℓ .retZ z (by intro i g; rw [hℓ]; try rfl) ih hih
      (encF K (bits regs) L) out (fun p => orgB_encF K _ L p) L hLB
    exact s1.trans K code input Bd (s2.trans K code input Bd s3)
  · rw [if_neg (by omega)]
    obtain ⟨k, h1, h2, -⟩ := dec_bits (regs r) hv
    have hkL : k < L := by
      have := Nat.ge_two_pow_of_testBit h2
      have := hgood r hr
      exact lt_of_pow2 (by omega)
    have s1 := skip_scan K code input Bd ℓ r hr hmv ih hih (bits regs) L out k (by omega)
      (by omega) k 0 (by omega) (fun i _ hi => h1 i hi)
    have ha2 : act K code (code.get ℓ) ℓ .main input[ih]? (encF K (bits regs) L k) =
        mk K code (some (ℓ, .retNZ)) .stay .stay (encF K (bits regs) L k) none := by
      rw [hℓ]; simp only [act]
      rw [if_neg (by rw [vldB_encF]; simp; omega), if_pos (by rw [bitB_encF K _ L k r hr]; exact h2)]
    have s2 := reach1 K code input Bd ℓ .main ih k (encF K (bits regs) L) out _ _ _ _ _ ha2
      (by omega) (by omega) ⟨some (ℓ, .retNZ), ih, k, encF K (bits regs) L, out⟩
      (cfg_eq K code rfl (mi_stay input ih hih).symm (by simp [moveWork])
        (Function.update_eq_self _ _).symm (by simp))
    have s3 := ret_run K code input Bd ℓ .retNZ nz (by intro i g; rw [hℓ]; try rfl) ih hih
      (encF K (bits regs) L) out (fun p => orgB_encF K _ L p) k (by omega)
    exact s1.trans K code input Bd (s2.trans K code input Bd s3)
theorem simple_run (b : ℕ) (ins : Instr) (hb : code[b]? = some ins) (ih : ℕ) (tape : ℤ → Blk K)
    (out : List Bool) (next : Option (RQ code)) (im : HeadMove) (w : Blk K) (e : Option Bool)
    (ha : ∀ ℓ : Fin code.length, code.get ℓ = ins →
      act K code ins ℓ .main input[ih]? (tape 0) = mk K code next im .stay w e) :
    Reach K code input Bd ⟨goto code b .main, ih, 0, tape, out⟩
      ⟨next, moveInput ih input.length im, 0, Function.update tape 0 w, out ++ e.toList⟩ := by
  obtain ⟨ℓ, hg, hℓ⟩ := goto_of code b _ hb
  rw [hg]
  exact reach1 K code input Bd ℓ .main ih 0 tape out next im .stay w e (by rw [hℓ]; exact ha ℓ hℓ)
    le_rfl (by omega) _ rfl
end run
end CMR
end UC
end CommutativeRankNC.Approximation
namespace CommutativeRankNC.Approximation
namespace UC
namespace CMC
open CMB CMR Classical
def size : Cmd → ℕ
  | .skip => 1
  | .inc _ => 1
  | .dec _ => 1
  | .emit _ => 1
  | .seq c1 c2 => size c1 + size c2
  | .ifz _ c1 c2 => 1 + size c1 + size c2
  | .loop _ c => 1 + size c
def comp : Cmd → ℕ → ℕ → List Instr
  | .skip, _, k => [.jmp k]
  | .inc r, _, k => [.inc r k]
  | .dec r, _, k => [.dec r k]
  | .emit e, _, k => [.emit e k]
  | .seq c1 c2, b, k => comp c1 b (b + size c1) ++ comp c2 (b + size c1) k
  | .ifz r c1 c2, b, k =>
    [.ifz r (b + 1) (b + 1 + size c1)] ++ comp c1 (b + 1) k ++ comp c2 (b + 1 + size c1) k
  | .loop r c, b, k => [.ifz r k (b + 1)] ++ comp c (b + 1) b
theorem comp_length (c : Cmd) : ∀ b k, (comp c b k).length = size c := by
  induction c with
  | skip => intro b k; rfl
  | inc r => intro b k; rfl
  | dec r => intro b k; rfl
  | emit e => intro b k; rfl
  | seq c1 c2 h1 h2 => intro b k; simp [comp, size, h1, h2]
  | ifz r c1 c2 h1 h2 => intro b k; simp [comp, size, h1, h2]; omega
  | loop r c h => intro b k; simp [comp, size, h]; omega
def maxReg : Cmd → ℕ
  | .skip => 0
  | .inc r => r
  | .dec r => r
  | .emit _ => 0
  | .seq c1 c2 => max (maxReg c1) (maxReg c2)
  | .ifz r c1 c2 => max r (max (maxReg c1) (maxReg c2))
  | .loop r c => max r (maxReg c)
def Sub (code : List Instr) (b : ℕ) (l : List Instr) : Prop :=
  ∀ i (h : i < l.length), code[b + i]? = some l[i]
theorem Sub.left {code : List Instr} {b : ℕ} {l1 l2 : List Instr} (h : Sub code b (l1 ++ l2)) :
    Sub code b l1 := by
  intro i hi
  have := h i (by simp; omega)
  rw [this, List.getElem_append_left hi]
theorem Sub.right {code : List Instr} {b : ℕ} {l1 l2 : List Instr} (h : Sub code b (l1 ++ l2)) :
    Sub code (b + l1.length) l2 := by
  intro i hi
  have := h (l1.length + i) (by simp; omega)
  rw [← Nat.add_assoc] at this
  rw [this, List.getElem_append_right (by omega)]
  simp
theorem Sub.head {code : List Instr} {b : ℕ} {x : Instr} {l : List Instr}
    (h : Sub code b (x :: l)) : code[b]? = some x := by
  have := h 0 (by simp)
  simpa using this
section sim
variable (K : ℕ) (code : List Instr) (input : List Bool) (W : ℕ)
theorem sim (ih : ℕ) (hih : ih ≤ input.length) (c : Cmd) (s s' : CState) (hE : ExecB W c s s') :
    ∀ b k, Sub code b (comp c b k) → maxReg c < K →
    ∀ L, L ≤ W → (∀ r < K, s.regs r < 2 ^ L) →
    ∃ L', L' ≤ W ∧ (∀ r < K, s'.regs r < 2 ^ L') ∧
      Reach K code input W ⟨goto code b .main, ih, 0, encF K (bits s.regs) L, s.out⟩
        ⟨goto code k .main, ih, 0, encF K (bits s'.regs) L', s'.out⟩ := by
  induction hE with
  | skip s =>
    intro b k hs _ L hL hg
    refine ⟨L, hL, hg, ?_⟩
    refine (simple_run K code input W b (.jmp k) (Sub.head hs) ih _ s.out (goto code k .main)
      .stay (encF K (bits s.regs) L ((0 : ℕ) : ℤ)) none (fun ℓ _ => rfl)).congr K code input W ?_
    apply cfg_eq K code rfl (mi_stay input ih hih) rfl (by simp) (by simp)
  | inc r s h =>
    intro b k hs hm L hL hg
    exact inc_run K code input W b r k (Sub.head hs) (by simp [maxReg] at hm; omega) ih hih s.out
      s.regs L hL hg h
  | dec r s =>
    intro b k hs hm L hL hg
    refine ⟨L, hL, ?_, dec_run K code input W b r k (Sub.head hs) (by simp [maxReg] at hm; omega)
      ih hih s.out s.regs L hL hg⟩
    intro r' hr'
    by_cases h : r' = r
    · subst h; simp only [Function.update_self]; have := hg r' hr'; omega
    · simp only [Function.update_of_ne h]; exact hg r' hr'
  | emit e s =>
    intro b k hs _ L hL hg
    refine ⟨L, hL, hg, ?_⟩
    refine (simple_run K code input W b (.emit e k) (Sub.head hs) ih _ s.out (goto code k .main)
      .stay (encF K (bits s.regs) L ((0 : ℕ) : ℤ)) (some e) (fun ℓ _ => rfl)).congr K code input W ?_
    apply cfg_eq K code rfl (mi_stay input ih hih) rfl (by simp) (by simp)
  | seq c1 c2 s s1 s2 _ _ ih1 ih2 =>
    intro b k hs hm L hL hg
    simp only [comp] at hs
    have hs1 := hs.left
    have hs2 := hs.right
    rw [comp_length] at hs2
    simp only [maxReg] at hm
    obtain ⟨L1, hL1, hg1, r1⟩ := ih1 b (b + size c1) hs1 (by omega) L hL hg
    obtain ⟨L2, hL2, hg2, r2⟩ := ih2 (b + size c1) k hs2 (by omega) L1 hL1 hg1
    exact ⟨L2, hL2, hg2, r1.trans K code input W r2⟩
  | ifzZero r c1 c2 s s' hz _ ih1 =>
    intro b k hs hm L hL hg
    simp only [comp] at hs
    have h0 := hs.left.left
    have hs1 := hs.left.right
    simp only [List.length_singleton] at hs1
    simp only [maxReg] at hm
    have r0 := ifz_run K code input W b r (b + 1) (b + 1 + size c1) (Sub.head h0) (by omega) ih hih
      s.out s.regs L hL hg
    rw [if_pos hz] at r0
    obtain ⟨L1, hL1, hg1, r1⟩ := ih1 (b + 1) k hs1 (by omega) L hL hg
    exact ⟨L1, hL1, hg1, r0.trans K code input W r1⟩
  | ifzPos r c1 c2 s s' hz _ ih2 =>
    intro b k hs hm L hL hg
    simp only [comp] at hs
    have h0 := hs.left.left
    have hs2 := hs.right
    simp only [List.length_append, List.length_singleton, comp_length] at hs2
    simp only [maxReg] at hm
    have r0 := ifz_run K code input W b r (b + 1) (b + 1 + size c1) (Sub.head h0) (by omega) ih hih
      s.out s.regs L hL hg
    rw [if_neg hz] at r0
    obtain ⟨L1, hL1, hg1, r1⟩ := ih2 (b + 1 + size c1) k (by
      have e : b + (1 + size c1) = b + 1 + size c1 := by omega
      rw [e] at hs2; exact hs2) (by omega) L hL hg
    exact ⟨L1, hL1, hg1, r0.trans K code input W r1⟩
  | loopDone r c s hz =>
    intro b k hs hm L hL hg
    simp only [comp] at hs
    simp only [maxReg] at hm
    have r0 := ifz_run K code input W b r k (b + 1) (Sub.head hs.left) (by omega) ih hih
      s.out s.regs L hL hg
    rw [if_pos hz] at r0
    exact ⟨L, hL, hg, r0⟩
  | loopStep r c s s1 s2 hz _ _ ihc ihl =>
    intro b k hs hm L hL hg
    have hs0 := hs
    simp only [comp] at hs
    have hsc := hs.right
    simp only [List.length_singleton] at hsc
    have hm' := hm
    simp only [maxReg] at hm
    have r0 := ifz_run K code input W b r k (b + 1) (Sub.head hs.left) (by omega) ih hih
      s.out s.regs L hL hg
    rw [if_neg hz] at r0
    obtain ⟨L1, hL1, hg1, r1⟩ := ihc (b + 1) b hsc (by omega) L hL hg
    obtain ⟨L2, hL2, hg2, r2⟩ := ihl b k hs0 hm' L1 hL1 hg1
    exact ⟨L2, hL2, hg2, r0.trans K code input W (r1.trans K code input W r2)⟩
end sim
def preCode : List Instr := [.org 1, .rdin 2 3, .inc 0 1]
def fullCode (P : Cmd) : List Instr := preCode ++ comp P 3 (3 + size P) ++ [.halt]
theorem fullCode_sub (P : Cmd) : Sub (fullCode P) 3 (comp P 3 (3 + size P)) := by
  intro i hi
  have := comp_length P 3 (3 + size P)
  unfold fullCode
  rw [List.getElem?_append_left (by simp [preCode, comp_length]; omega),
    List.getElem?_append_right (by simp [preCode])]
  simp [preCode]
theorem fullCode_halt (P : Cmd) : (fullCode P)[3 + size P]? = some .halt := by
  unfold fullCode
  have h : (preCode ++ comp P 3 (3 + size P)).length = 3 + size P := by
    simp [preCode, comp_length]; omega
  rw [List.getElem?_append_right (by omega), h, Nat.sub_self]
  rfl
def cnt (i : ℕ) : ℕ → ℕ := fun r => if r = 0 then i else 0
theorem count_run (K : ℕ) (hK : 0 < K) (P : Cmd) (N W : ℕ) (hN : N < 2 ^ W) :
    ∀ d i, i + d = N → ∀ L, L ≤ W → (∀ r < K, cnt i r < 2 ^ L) →
    ∃ L', L' ≤ W ∧ (∀ r < K, cnt N r < 2 ^ L') ∧
      Reach K (fullCode P) (List.replicate N true) W
        ⟨goto (fullCode P) 1 .main, i, 0, encF K (bits (cnt i)) L, []⟩
        ⟨goto (fullCode P) 3 .main, N, 0, encF K (bits (cnt N)) L', []⟩ := by
  intro d
  induction d with
  | zero =>
    intro i hi L hL hg
    obtain rfl : i = N := by omega
    refine ⟨L, hL, hg, ?_⟩
    refine Reach.congr K _ _ W (simple_run K (fullCode P) (List.replicate i true) W 1 (.rdin 2 3)
      (by simp [fullCode, preCode]) i _ [] (goto (fullCode P) 3 .main) .stay
      (encF K (bits (cnt i)) L ((0 : ℕ) : ℤ)) none
      (fun ℓ _ => by simp only [act]; rw [if_neg (by simp)]; rfl)) ?_
    apply cfg_eq K _ rfl (by simp [moveInput]) rfl (by simp) (by simp)
  | succ d ihd =>
    intro i hi L hL hg
    have r0 := Reach.congr K _ _ W (simple_run K (fullCode P) (List.replicate N true) W 1
      (.rdin 2 3) (by simp [fullCode, preCode]) i (encF K (bits (cnt i)) L) []
      (goto (fullCode P) 2 .main) .right
      (encF K (bits (cnt i)) L ((0 : ℕ) : ℤ)) none
      (fun ℓ _ => by simp only [act]; rw [if_pos (by simp [List.getElem?_replicate]; omega)]; rfl))
      (b' := ⟨goto (fullCode P) 2 .main, i + 1, 0, encF K (bits (cnt i)) L, []⟩)
      (cfg_eq K _ rfl (by simp [moveInput]; omega) rfl (by simp) (by simp))
    obtain ⟨L1, hL1, hg1, r1⟩ := inc_run K (fullCode P) (List.replicate N true) W 2 0 1
      (by simp [fullCode, preCode]) hK (i + 1) (by simp; omega) [] (cnt i) L hL hg
      (by simp [cnt]; omega)
    have e : Function.update (cnt i) 0 (cnt i 0 + 1) = cnt (i + 1) := by
      funext r
      by_cases h : r = 0
      · subst h; simp [cnt]
      · simp [cnt, h, Function.update_of_ne h]
    rw [e] at r1 hg1
    obtain ⟨L2, hL2, hg2, r2⟩ := ihd (i + 1) (by omega) L1 hL1 hg1
    exact ⟨L2, hL2, hg2, r0.trans K _ _ W (r1.trans K _ _ W r2)⟩
theorem org_tape (K : ℕ) :
    Function.update (fun _ _ => false) ((0 : ℕ) : ℤ) (setOrg K (fun _ => false)) =
      encF K (bits (cnt 0)) 0 := by
  funext p j
  by_cases hp : p = 0
  · subst hp
    simp only [Nat.cast_zero, Function.update_self, setOrg]
    by_cases hj : j.val = 0
    · have : j = ⟨0, by omega⟩ := Fin.ext hj
      rw [this]
      simp [encF]
    · rw [Function.update_of_ne (fun h => hj (by rw [h]))]
      simp [encF, hj, bits, cnt]
  · rw [Function.update_of_ne (by simpa using hp)]
    simp [encF, bits, cnt, hp]
theorem cm_compile_main (P : Cmd) : ∃ (M : LogspaceMachine) (c : ℕ), 0 < c ∧
    ∀ (N W : ℕ) (s : CState), N < 2 ^ W → ExecB W P (initState N) s →
      GeneratesWithin M (List.replicate N true) s.out (c * (W + 1)) := by
  obtain ⟨K, hK⟩ : ∃ K, K = maxReg P + 1 := ⟨_, rfl⟩
  have hS : 2 ≤ K + 2 := by omega
  have hlen : 0 < (fullCode P).length := by simp [fullCode]
  refine ⟨toMachine (δ K (fullCode P)) hS (⟨0, hlen⟩, .main), K + 2, by omega, ?_⟩
  intro N W s hN hE
  have r0 := Reach.congr K _ _ W (simple_run K (fullCode P) (List.replicate N true) W 0 (.org 1)
    (by simp [fullCode, preCode]) 0 (fun _ _ => false) [] (goto (fullCode P) 1 .main) .stay
    (setOrg K (fun _ => false)) none (fun ℓ _ => rfl))
    (b' := ⟨goto (fullCode P) 1 .main, 0, 0, encF K (bits (cnt 0)) 0, []⟩)
    (cfg_eq K _ rfl (by simp [moveInput]) rfl (org_tape K) (by simp))
  obtain ⟨L1, hL1, hg1, r1⟩ := count_run K (by omega) P N W hN N 0 (by omega) 0 (by omega)
    (by intro r _; simp [cnt])
  obtain ⟨L2, hL2, hg2, r2⟩ := sim K (fullCode P) (List.replicate N true) W N (by simp) P
    (initState N) s hE 3 (3 + size P) (fullCode_sub P) (by omega) L1 hL1 hg1
  have r3 := Reach.congr K _ _ W (simple_run K (fullCode P) (List.replicate N true) W (3 + size P)
    .halt (fullCode_halt P) N (encF K (bits s.regs) L2) s.out none .stay
    (encF K (bits s.regs) L2 ((0 : ℕ) : ℤ)) none (fun ℓ _ => rfl))
    (b' := ⟨none, N, 0, encF K (bits s.regs) L2, s.out⟩)
    (cfg_eq K _ rfl (by simp [moveInput]) rfl (by simp) (by simp))
  have r1' : Reach K (fullCode P) (List.replicate N true) W
      ⟨goto (fullCode P) 1 .main, 0, 0, encF K (bits (cnt 0)) 0, []⟩
      ⟨goto (fullCode P) 3 .main, N, 0, encF K (bits (initState N).regs) L1, (initState N).out⟩ :=
    r1
  obtain ⟨t, ht, hb⟩ := r0.trans K _ _ W (r1'.trans K _ _ W (r2.trans K _ _ W r3))
  have hstart : (bstart (⟨0, hlen⟩, Phase.main) : BCfg (RQ (fullCode P)) (K + 2)) =
      ⟨goto (fullCode P) 0 .main, 0, 0, fun _ _ => false, []⟩ := by
    simp [bstart, goto, hlen]
  have := generates (δ K (fullCode P)) hS (⟨0, hlen⟩, .main) (List.replicate N true) W t
    (by rw [hstart, ht]) (by rw [hstart]; exact hb)
  rw [hstart, ht] at this
  exact this
end CMC
end UC
end CommutativeRankNC.Approximation
namespace CommutativeRankNC.Approximation
namespace UC
theorem cm_compile_proof (P : Cmd) : ∃ (M : LogspaceMachine) (c : ℕ), 0 < c ∧
    ∀ (N W : ℕ) (s : CState), N < 2 ^ W → ExecB W P (initState N) s →
      GeneratesWithin M (List.replicate N true) s.out (c * (W + 1)) :=
  CMC.cm_compile_main P
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation.UC
open KarpLiptonOM
theorem cm_compile (P : Cmd) : ∃ (M : LogspaceMachine) (c : ℕ), 0 < c ∧
    ∀ (N W : ℕ) (s : CState), N < 2 ^ W → ExecB W P (initState N) s →
      GeneratesWithin M (List.replicate N true) s.out (c * (W + 1))  :=
  @CommutativeRankNC.Approximation.UC.cm_compile_proof P
end CommutativeRankNC.Approximation.UC
end


