-- Prove2me | solution 1 for CatalyticNC2.l1_transducer_reader
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T12:12:17.896831+00:00
-- url     : https://prove2.me/submissions/5cbf13fb-ff3b-4917-bd53-b59813bbc34e

import Mathlib
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_bf.hex_73.Def_CatalyticMatching_General_Machine
import Definitions.hex_4f.hex_36.Def_CatalyticMatching_General_CatalyticSpace
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_95.hex_d5.Def_CatalyticNC2_Evaluates
import Definitions.hex_46.hex_c7.Def_CatalyticNC2_Virtual

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace TrRead
open CatalyticMatching.Impl CatalyticMatching.General CatalyticNC2

/-! ### Generic facts about the register language -/
section generic
variable {R : ℕ} {x : List Bool} {w : ℕ}

theorem sr_self (s : St R) (r : Fin R) (v : ℕ) : (setReg s r v).reg r = v := by simp [setReg]
theorem sr_ne (s : St R) {r q : Fin R} (v : ℕ) (h : q ≠ r) : (setReg s r v).reg q = s.reg q := by
  simp [setReg, h]
theorem sr_reg (s : St R) (r q : Fin R) (v : ℕ) :
    (setReg s r v).reg q = if q = r then v else s.reg q := by
  by_cases h : q = r
  · subst h; simp [setReg]
  · simp [setReg, Function.update_of_ne h, h]
@[simp] theorem sr_ih (s : St R) (r : Fin R) (v : ℕ) : (setReg s r v).ih = s.ih := rfl
@[simp] theorem sr_ch (s : St R) (r : Fin R) (v : ℕ) : (setReg s r v).ch = s.ch := rfl
@[simp] theorem sr_cat (s : St R) (r : Fin R) (v : ℕ) : (setReg s r v).cat = s.cat := rfl
@[simp] theorem sr_out (s : St R) (r : Fin R) (v : ℕ) : (setReg s r v).out = s.out := rfl
theorem sr_sr (s : St R) (r : Fin R) (a b : ℕ) : setReg (setReg s r a) r b = setReg s r b := by
  simp [setReg]
theorem sr_id (s : St R) (r : Fin R) : setReg s r (s.reg r) = s := by
  cases s; simp [setReg]

/-- Evaluator for loop-free programs. -/
def ev (x : List Bool) (w : ℕ) : Prog R → St R → St R
  | .skip, s => s
  | .op o, s => o.sem x w s
  | .seq p q, s => ev x w q (ev x w p s)
  | .ite c p q, s => if c.eval x s then ev x w p s else ev x w q s
  | .loop _ _, s => s

def cost : Prog R → ℕ
  | .skip => 0
  | .op _ => 1
  | .seq p q => cost p + cost q
  | .ite _ p q => max (cost p) (cost q) + 1
  | .loop _ _ => 0

def LF : Prog R → Prop
  | .skip => True
  | .op _ => True
  | .seq p q => LF p ∧ LF q
  | .ite _ p q => LF p ∧ LF q
  | .loop _ _ => False

theorem exec_ev : ∀ (P : Prog R), LF P → ∀ s, ∃ t, Exec x w P s (ev x w P s) t ∧ t ≤ cost P := by
  intro P
  induction P with
  | skip => intro _ s; exact ⟨0, .skip s, le_rfl⟩
  | op o => intro _ s; exact ⟨1, .op o s, le_rfl⟩
  | seq p q ihp ihq =>
    intro h s
    obtain ⟨t₁, e₁, h₁⟩ := ihp h.1 s
    obtain ⟨t₂, e₂, h₂⟩ := ihq h.2 (ev x w p s)
    exact ⟨t₁ + t₂, .seq e₁ e₂, by simp only [cost]; omega⟩
  | ite c p q ihp ihq =>
    intro h s
    cases hc : c.eval x s
    · obtain ⟨t, e, ht⟩ := ihq h.2 s
      refine ⟨t + 1, ?_, ?_⟩
      · simp only [ev, hc]; exact .iteF hc e
      · simp only [cost]; omega
    · obtain ⟨t, e, ht⟩ := ihp h.1 s
      refine ⟨t + 1, ?_, ?_⟩
      · simp only [ev, hc]; exact .iteT hc e
      · simp only [cost]; omega
  | loop c p _ => intro h; exact h.elim

theorem op_bdd (o : Op R) (s : St R) (h : ∀ r, s.reg r < 2 ^ w) :
    ∀ r, (o.sem x w s).reg r < 2 ^ w := by
  have hp : 0 < 2 ^ w := Nat.pos_of_ne_zero (by positivity)
  have key : ∀ (r : Fin R) (v : ℕ), v < 2 ^ w → ∀ q, (setReg s r v).reg q < 2 ^ w := by
    intro r v hv q
    rw [sr_reg]; split_ifs
    · exact hv
    · exact h q
  cases o with
  | inc r => exact key r _ (Nat.mod_lt _ hp)
  | dec r => exact key r _ (lt_of_le_of_lt (Nat.sub_le _ _) (h r))
  | clr r => exact key r _ hp
  | mov r t => exact key r _ (h t)
  | add r t => exact key r _ (Nat.mod_lt _ hp)
  | sub r t => exact key r _ (lt_of_le_of_lt (Nat.sub_le _ _) (h r))
  | shl r => exact key r _ (Nat.mod_lt _ hp)
  | shr r => exact key r _ (lt_of_le_of_lt (Nat.div_le_self _ _) (h r))
  | inL => exact h
  | inR => exact h
  | catL => exact h
  | catR => exact h
  | catW b => exact h
  | emit b => exact h

theorem exec_bdd {P : Prog R} {s s' : St R} {t : ℕ} (he : Exec x w P s s' t)
    (h : ∀ r, s.reg r < 2 ^ w) : ∀ r, s'.reg r < 2 ^ w := by
  induction he with
  | skip => exact h
  | op o s => exact op_bdd o s h
  | seq _ _ ih₁ ih₂ => exact ih₂ (ih₁ h)
  | iteT _ _ ih => exact ih h
  | iteF _ _ ih => exact ih h
  | loopF _ => exact h
  | loopT _ _ _ ih₁ ih₂ => exact ih₂ (ih₁ h)

theorem op_ih (o : Op R) (s : St R) (h : s.ih ≤ x.length + 1) :
    (o.sem x w s).ih ≤ x.length + 1 := by
  cases o <;> simp only [Op.sem, sr_ih] <;> (try split_ifs) <;> omega

theorem exec_ih {P : Prog R} {s s' : St R} {t : ℕ} (he : Exec x w P s s' t)
    (h : s.ih ≤ x.length + 1) : s'.ih ≤ x.length + 1 := by
  induction he with
  | skip => exact h
  | op o s => exact op_ih o s h
  | seq _ _ ih₁ ih₂ => exact ih₂ (ih₁ h)
  | iteT _ _ ih => exact ih h
  | iteF _ _ ih => exact ih h
  | loopF _ => exact h
  | loopT _ _ _ ih₁ ih₂ => exact ih₂ (ih₁ h)

/-- An operation that does not write register `z` and touches neither the catalytic tape
nor the output. -/
def OpSafe (z : Fin R) : Op R → Prop
  | .inc r => r ≠ z
  | .dec r => r ≠ z
  | .clr r => r ≠ z
  | .mov r _ => r ≠ z
  | .add r _ => r ≠ z
  | .sub r _ => r ≠ z
  | .shl r => r ≠ z
  | .shr r => r ≠ z
  | .inL => True
  | .inR => True
  | .catL => False
  | .catR => False
  | .catW _ => False
  | .emit _ => False

def Safe (z : Fin R) : Prog R → Prop
  | .skip => True
  | .op o => OpSafe z o
  | .seq p q => Safe z p ∧ Safe z q
  | .ite _ p q => Safe z p ∧ Safe z q
  | .loop _ p => Safe z p

def Fr (z : Fin R) (s s' : St R) : Prop :=
  s'.reg z = s.reg z ∧ s'.cat = s.cat ∧ s'.ch = s.ch ∧ s'.out = s.out

theorem Fr.refl (z : Fin R) (s : St R) : Fr z s s := ⟨rfl, rfl, rfl, rfl⟩
theorem Fr.trans {z : Fin R} {s s₁ s₂ : St R} (h₁ : Fr z s s₁) (h₂ : Fr z s₁ s₂) : Fr z s s₂ :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1, h₂.2.2.2.trans h₁.2.2.2⟩

theorem op_safe (z : Fin R) (o : Op R) (s : St R) (h : OpSafe z o) : Fr z s (o.sem x w s) := by
  cases o <;> first
    | exact False.elim h
    | exact ⟨sr_ne _ _ (Ne.symm h), rfl, rfl, rfl⟩
    | exact ⟨rfl, rfl, rfl, rfl⟩

theorem exec_safe {z : Fin R} {P : Prog R} {s s' : St R} {t : ℕ} (he : Exec x w P s s' t)
    (h : Safe z P) : Fr z s s' := by
  induction he with
  | skip => exact Fr.refl _ _
  | op o s => exact op_safe z o s h
  | seq _ _ ih₁ ih₂ => exact (ih₁ h.1).trans (ih₂ h.2)
  | iteT _ _ ih => exact ih h.1
  | iteF _ _ ih => exact ih h.2
  | loopF _ => exact Fr.refl _ _
  | loopT _ _ _ ih₁ ih₂ => exact (ih₁ h).trans (ih₂ h)

end generic

/-! ### Lifting a program on `N` registers to `R + N` registers -/
section lift
variable {R N : ℕ} {x : List Bool} {w : ℕ}

def liftC (R : ℕ) {N : ℕ} : Cond N → Cond (R + N)
  | .zero r => .zero (Fin.natAdd R r)
  | .lt r s => .lt (Fin.natAdd R r) (Fin.natAdd R s)
  | .odd r => .odd (Fin.natAdd R r)
  | .inSym v => .inSym v
  | .catSym v => .catSym v
  | .inOrigin => .inOrigin
  | .catOrigin => .catOrigin
  | .neg c => .neg (liftC R c)

def liftO (R : ℕ) {N : ℕ} : Op N → Op (R + N)
  | .inc r => .inc (Fin.natAdd R r)
  | .dec r => .dec (Fin.natAdd R r)
  | .clr r => .clr (Fin.natAdd R r)
  | .mov r s => .mov (Fin.natAdd R r) (Fin.natAdd R s)
  | .add r s => .add (Fin.natAdd R r) (Fin.natAdd R s)
  | .sub r s => .sub (Fin.natAdd R r) (Fin.natAdd R s)
  | .shl r => .shl (Fin.natAdd R r)
  | .shr r => .shr (Fin.natAdd R r)
  | .inL => .inL
  | .inR => .inR
  | .catL => .catL
  | .catR => .catR
  | .catW b => .catW b
  | .emit b => .emit b

def liftP (R : ℕ) {N : ℕ} : Prog N → Prog (R + N)
  | .skip => .skip
  | .op o => .op (liftO R o)
  | .seq p q => .seq (liftP R p) (liftP R q)
  | .ite c p q => .ite (liftC R c) (liftP R p) (liftP R q)
  | .loop c p => .loop (liftC R c) (liftP R p)

def comb (f : Fin R → ℕ) (s : St N) : St (R + N) :=
  ⟨Fin.append f s.reg, s.ih, s.ch, s.cat, s.out⟩

theorem comb_nat (f : Fin R → ℕ) (s : St N) (j : Fin N) :
    (comb f s).reg (Fin.natAdd R j) = s.reg j := Fin.append_right _ _ _
theorem comb_cast (f : Fin R → ℕ) (s : St N) (r : Fin R) :
    (comb f s).reg (Fin.castAdd N r) = f r := Fin.append_left _ _ _

theorem comb_setReg (f : Fin R → ℕ) (s : St N) (r : Fin N) (v : ℕ) :
    setReg (comb f s) (Fin.natAdd R r) v = comb f (setReg s r v) := by
  have : Function.update (Fin.append f s.reg) (Fin.natAdd R r) v
      = Fin.append f (Function.update s.reg r v) := by
    funext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · rw [Fin.append_left, Function.update_of_ne, Fin.append_left]
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    · rw [Fin.append_right]
      by_cases hb : b = r
      · subst hb; simp
      · rw [Function.update_of_ne hb, Function.update_of_ne, Fin.append_right]
        intro h
        apply hb
        have := congrArg Fin.val h
        simp at this
        exact Fin.ext this
  simp only [setReg, comb, this]

theorem liftC_eval (f : Fin R → ℕ) (c : Cond N) (s : St N) :
    (liftC R c).eval x (comb f s) = c.eval x s := by
  induction c with
  | zero r => simp only [liftC, Cond.eval, comb_nat]
  | lt r t => simp only [liftC, Cond.eval, comb_nat]
  | odd r => simp only [liftC, Cond.eval, comb_nat]
  | inSym v => rfl
  | catSym v => rfl
  | inOrigin => rfl
  | catOrigin => rfl
  | neg c ih => simp only [liftC, Cond.eval, ih]

theorem liftO_sem (f : Fin R → ℕ) (o : Op N) (s : St N) :
    (liftO R o).sem x w (comb f s) = comb f (o.sem x w s) := by
  cases o <;> first
    | rfl
    | simp only [liftO, Op.sem, comb_nat, comb_setReg]

theorem lift_exec (f : Fin R → ℕ) {P : Prog N} {s s' : St N} {t : ℕ}
    (h : Exec x w P s s' t) : Exec x w (liftP R P) (comb f s) (comb f s') t := by
  induction h with
  | skip s => exact .skip _
  | op o s => rw [← liftO_sem]; exact .op _ _
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | iteT hc _ ih => exact .iteT (by rw [liftC_eval]; exact hc) ih
  | iteF hc _ ih => exact .iteF (by rw [liftC_eval]; exact hc) ih
  | loopF hc => exact .loopF (by rw [liftC_eval]; exact hc)
  | loopT hc _ _ ih₁ ih₂ => exact .loopT (by rw [liftC_eval]; exact hc) ih₁ ih₂

theorem comb_proj (ŝ : St (R + N)) :
    comb (fun r => ŝ.reg (Fin.castAdd N r))
      ⟨fun j => ŝ.reg (Fin.natAdd R j), ŝ.ih, ŝ.ch, ŝ.cat, ŝ.out⟩ = ŝ := by
  obtain ⟨reg, ih, ch, cat, out⟩ := ŝ
  have : Fin.append (fun r => reg (Fin.castAdd N r)) (fun j => reg (Fin.natAdd R j)) = reg := by
    funext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · rw [Fin.append_left]
    · rw [Fin.append_right]
  simp only [comb, this]

end lift

/-! ### Two-stack encoding of the work tape -/
section tape

def TapeRep (work : ℕ → Bool) (h L Rt : ℕ) : Prop :=
  (∀ j, Rt.testBit j = work (h + j)) ∧
    (∀ j, L.testBit j = (decide (j < h) && work (h - 1 - j)))

theorem tb0 (m : ℕ) (b : Bool) : (2 * m + b.toNat).testBit 0 = b := by
  rw [Nat.testBit_zero]
  cases b
  · simp only [Bool.toNat_false, decide_eq_false_iff_not]; omega
  · simp only [Bool.toNat_true, decide_eq_true_eq]; omega

theorem tbS (m : ℕ) (b : Bool) (j : ℕ) : (2 * m + b.toNat).testBit (j + 1) = m.testBit j := by
  rw [Nat.testBit_add_one]
  congr 1
  cases b
  · simp only [Bool.toNat_false]; omega
  · simp only [Bool.toNat_true]; omega

theorem tape_odd {work : ℕ → Bool} {h L Rt : ℕ} (ht : TapeRep work h L Rt) :
    (Rt % 2 == 1) = work h := by
  have h0 := ht.1 0
  rw [Nat.testBit_zero, Nat.add_zero] at h0
  rw [← h0]
  by_cases hm : Rt % 2 = 1 <;> simp [hm]

theorem tape_oddL {work : ℕ → Bool} {h L Rt : ℕ} (ht : TapeRep work h L Rt) (hh : 0 < h) :
    (L % 2 == 1) = work (h - 1) := by
  have h0 := ht.2 0
  rw [Nat.testBit_zero] at h0
  simp only [hh, decide_true, Bool.true_and, Nat.sub_zero] at h0
  rw [← h0]
  by_cases hm : L % 2 = 1 <;> simp [hm]

theorem tape_write {work : ℕ → Bool} {h L Rt : ℕ} (ht : TapeRep work h L Rt) (b : Bool) :
    TapeRep (Function.update work h b) h L (2 * (Rt / 2) + b.toNat) := by
  constructor
  · intro j
    cases j with
    | zero => rw [tb0, Nat.add_zero, Function.update_self]
    | succ j =>
      rw [tbS, ← Nat.testBit_add_one, ht.1, Function.update_of_ne (by omega)]
  · intro j
    rw [ht.2]
    by_cases hj : j < h
    · rw [Function.update_of_ne (by omega)]
    · simp [hj]

theorem tape_right {work : ℕ → Bool} {h L Rt : ℕ} (ht : TapeRep work h L Rt) :
    TapeRep work (h + 1) (2 * L + (work h).toNat) (Rt / 2) := by
  constructor
  · intro j
    rw [← Nat.testBit_add_one, ht.1]
    congr 1; omega
  · intro j
    cases j with
    | zero => rw [tb0]; simp
    | succ j =>
      rw [tbS, ht.2]
      by_cases hj : j < h
      · simp only [hj, Nat.add_lt_add_iff_right, decide_true, Bool.true_and]
        congr 1; omega
      · simp [hj]

theorem tape_left {work : ℕ → Bool} {h L Rt : ℕ} (ht : TapeRep work h L Rt) (hh : 0 < h) :
    TapeRep work (h - 1) (L / 2) (2 * Rt + (work (h - 1)).toNat) := by
  constructor
  · intro j
    cases j with
    | zero => rw [tb0, Nat.add_zero]
    | succ j =>
      rw [tbS, ht.1]
      congr 1; omega
  · intro j
    rw [← Nat.testBit_add_one, ht.2]
    by_cases hj : j + 1 < h
    · have e : h - 1 - (j + 1) = h - 1 - 1 - j := by omega
      have hj' : j < h - 1 := by omega
      simp [hj, hj', e]
    · have hj' : ¬ j < h - 1 := by omega
      simp [hj, hj']

theorem tape_bounds {work : ℕ → Bool} {h L Rt S : ℕ} (ht : TapeRep work h L Rt)
    (hbl : ∀ j, S ≤ j → work j = false) : Rt < 2 ^ (S - h) ∧ L < 2 ^ h := by
  constructor
  · apply Nat.lt_pow_two_of_testBit
    intro i hi
    rw [ht.1]
    exact hbl _ (by omega)
  · apply Nat.lt_pow_two_of_testBit
    intro i hi
    rw [ht.2]
    have : ¬ i < h := by omega
    simp [this]

theorem tape_init : TapeRep (fun _ => false) 0 0 0 := by
  constructor <;> intro j <;> simp

end tape

/-! ### The simulating program (7 registers)

Registers: `0` position (read only), `1` result, `2` state code (`0` = halted),
`3` left stack, `4` right stack, `5` work head, `6` countdown to the wanted output symbol. -/
section prog
variable {x : List Bool} {w : ℕ}

def incs (r : Fin 7) : ℕ → Prog 7
  | 0 => .skip
  | n + 1 => .seq (.op (.inc r)) (incs r n)

def setK (r : Fin 7) (n : ℕ) : Prog 7 := .seq (.op (.clr r)) (incs r n)

def wr (b : Bool) : Prog 7 :=
  .seq (.op (.shr 4)) (.seq (.op (.shl 4)) (if b then .op (.inc 4) else .skip))

def mvW : Move → Prog 7
  | .stay => .skip
  | .right => .seq (.op (.shl 3)) (.seq (.ite (.odd 4) (.op (.inc 3)) .skip)
      (.seq (.op (.shr 4)) (.op (.inc 5))))
  | .left => .ite (.zero 5) .skip (.seq (.op (.shl 4)) (.seq (.ite (.odd 3) (.op (.inc 4)) .skip)
      (.seq (.op (.shr 3)) (.op (.dec 5)))))

def mvI : Move → Prog 7
  | .stay => .skip
  | .left => .op .inL
  | .right => .op .inR

def em : Option Bool → Prog 7
  | none => .skip
  | some b => .ite (.zero 6) .skip
      (.seq (.op (.dec 6)) (.ite (.zero 6) (setK 1 (symCode (some b))) .skip))

def code {n : ℕ} : Option (Fin n) → ℕ
  | none => 0
  | some i => i.val + 1

def act {n : ℕ} (a : Instruction n) : Prog 7 :=
  .seq (wr a.workWrite) (.seq (mvW a.workMove) (.seq (mvI a.inputMove)
    (.seq (em a.emit) (setK 2 (code a.next)))))

def br3 (P : Option Bool → Prog 7) : Prog 7 :=
  .ite (.inSym none) (P none) (.ite (.inSym (some false)) (P (some false)) (P (some true)))

def brB (c : Cond 7) (P : Bool → Prog 7) : Prog 7 := .ite c (P true) (P false)

def body (U : Machine) (i : Fin U.states) : Prog 7 :=
  br3 fun a => brB (.odd 4) fun b => brB .inOrigin fun io => brB (.zero 5) fun wo =>
    act (U.table i a b none io wo true)

def bodyN (U : Machine) (j : ℕ) : Prog 7 :=
  if h : j < U.states then body U ⟨j, h⟩ else .skip

def disp (bd : ℕ → Prog 7) : ℕ → ℕ → Prog 7
  | _, 0 => .skip
  | j, n + 1 => .seq (.op (.dec 2)) (.ite (.zero 2) (bd j) (disp bd (j + 1) n))

def stepP (U : Machine) : Prog 7 := disp (bodyN U) 0 U.states

def rewind : Prog 7 := .loop (.neg .inOrigin) (.op .inL)

def initQ (U : Machine) : Prog 7 :=
  .seq (setK 2 (U.start.val + 1)) (.seq (.op (.clr 3)) (.seq (.op (.clr 4)) (.seq (.op (.clr 5))
    (.seq (.op (.mov 6 0)) (.op (.clr 1))))))

def mainP (U : Machine) : Prog 7 :=
  .seq rewind (.seq (initQ U) (.loop (.neg (.zero 2)) (stepP U)))

/-! Structural facts: loop-freeness, safety, cost. -/

def Ok (K : ℕ) (P : Prog 7) : Prop := LF P ∧ Safe 0 P ∧ cost P ≤ K

theorem Ok.mono {K K' : ℕ} {P : Prog 7} (h : Ok K P) (hK : K ≤ K') : Ok K' P :=
  ⟨h.1, h.2.1, h.2.2.trans hK⟩
theorem ok_skip : Ok 0 (.skip : Prog 7) := ⟨trivial, trivial, le_rfl⟩
theorem ok_op {o : Op 7} (h : OpSafe 0 o) : Ok 1 (.op o) := ⟨trivial, h, le_rfl⟩
theorem ok_seq {a b : ℕ} {P Q : Prog 7} (hP : Ok a P) (hQ : Ok b Q) : Ok (a + b) (.seq P Q) :=
  ⟨⟨hP.1, hQ.1⟩, ⟨hP.2.1, hQ.2.1⟩, Nat.add_le_add hP.2.2 hQ.2.2⟩
theorem ok_ite {a : ℕ} {c : Cond 7} {P Q : Prog 7} (hP : Ok a P) (hQ : Ok a Q) :
    Ok (a + 1) (.ite c P Q) :=
  ⟨⟨hP.1, hQ.1⟩, ⟨hP.2.1, hQ.2.1⟩, Nat.add_le_add_right (max_le hP.2.2 hQ.2.2) 1⟩

theorem ok_incs (r : Fin 7) (hr : r ≠ 0) : ∀ n, Ok n (incs r n)
  | 0 => ok_skip
  | n + 1 => (ok_seq (ok_op (o := .inc r) hr) (ok_incs r hr n)).mono (by omega)

theorem ok_setK (r : Fin 7) (hr : r ≠ 0) (n : ℕ) : Ok (n + 1) (setK r n) :=
  (ok_seq (ok_op (o := .clr r) hr) (ok_incs r hr n)).mono (by omega)

theorem ok_wr (b : Bool) : Ok 3 (wr b) := by
  have h4 : (4 : Fin 7) ≠ 0 := by decide
  refine ok_seq (a := 1) (b := 2) (ok_op (o := .shr 4) h4)
    (ok_seq (a := 1) (b := 1) (ok_op (o := .shl 4) h4) ?_)
  cases b
  · exact ok_skip.mono (by omega)
  · exact ok_op (o := .inc 4) h4

theorem ok_mvW (m : Move) : Ok 6 (mvW m) := by
  have h3 : (3 : Fin 7) ≠ 0 := by decide
  have h4 : (4 : Fin 7) ≠ 0 := by decide
  have h5 : (5 : Fin 7) ≠ 0 := by decide
  cases m
  · exact ok_ite (a := 5) (ok_skip.mono (by omega))
      (ok_seq (a := 1) (b := 4) (ok_op (o := .shl 4) h4)
        (ok_seq (a := 2) (b := 2)
          (ok_ite (a := 1) (ok_op (o := .inc 4) h4) (ok_skip.mono (by omega)))
          (ok_seq (a := 1) (b := 1) (ok_op (o := .shr 3) h3) (ok_op (o := .dec 5) h5))))
  · exact ok_skip.mono (by omega)
  · exact (ok_seq (a := 1) (b := 4) (ok_op (o := .shl 3) h3)
        (ok_seq (a := 2) (b := 2)
          (ok_ite (a := 1) (ok_op (o := .inc 3) h3) (ok_skip.mono (by omega)))
          (ok_seq (a := 1) (b := 1) (ok_op (o := .shr 4) h4) (ok_op (o := .inc 5) h5)))).mono
      (by omega)

theorem ok_mvI (m : Move) : Ok 1 (mvI m) := by
  cases m
  · exact ok_op (o := .inL) trivial
  · exact ok_skip.mono (by omega)
  · exact ok_op (o := .inR) trivial

theorem symCode_le (v : Option Bool) : symCode v ≤ 2 := by
  rcases v with _ | _ | _ <;> simp [symCode]

theorem ok_em (e : Option Bool) : Ok 6 (em e) := by
  have h1 : (1 : Fin 7) ≠ 0 := by decide
  have h6 : (6 : Fin 7) ≠ 0 := by decide
  cases e with
  | none => exact ok_skip.mono (by omega)
  | some b =>
    exact ok_ite (a := 5) (ok_skip.mono (by omega))
      (ok_seq (a := 1) (b := 4) (ok_op (o := .dec 6) h6)
        (ok_ite (a := 3) ((ok_setK 1 h1 _).mono (by have := symCode_le (some b); omega))
          (ok_skip.mono (by omega))))

theorem code_le {n : ℕ} (v : Option (Fin n)) : code v ≤ n := by
  cases v with
  | none => exact Nat.zero_le _
  | some i => exact i.isLt

theorem ok_act {n : ℕ} (a : Instruction n) : Ok (n + 17) (act a) :=
  (ok_seq (ok_wr a.workWrite) (ok_seq (ok_mvW a.workMove) (ok_seq (ok_mvI a.inputMove)
    (ok_seq (ok_em a.emit) (ok_setK 2 (by decide) (code a.next)))))).mono
    (by have := code_le a.next; omega)

theorem ok_br3 {K : ℕ} {P : Option Bool → Prog 7} (h : ∀ a, Ok K (P a)) : Ok (K + 2) (br3 P) :=
  (ok_ite (a := K + 1) ((h none).mono (by omega)) (ok_ite (h _) (h _)))

theorem ok_brB {K : ℕ} {c : Cond 7} {P : Bool → Prog 7} (h : ∀ a, Ok K (P a)) :
    Ok (K + 1) (brB c P) := ok_ite (h _) (h _)

theorem ok_body (U : Machine) (i : Fin U.states) : Ok (U.states + 22) (body U i) :=
  ok_br3 fun _ => ok_brB fun _ => ok_brB fun _ => ok_brB fun _ => ok_act _

theorem ok_bodyN (U : Machine) (j : ℕ) : Ok (U.states + 22) (bodyN U j) := by
  unfold bodyN
  split_ifs with h
  · exact ok_body U _
  · exact ok_skip.mono (by omega)

theorem ok_disp {K : ℕ} {bd : ℕ → Prog 7} (h : ∀ j, Ok K (bd j)) :
    ∀ n j, Ok (2 * n + K) (disp bd j n)
  | 0, _ => ok_skip.mono (by omega)
  | n + 1, j =>
    (ok_seq (a := 1) (ok_op (o := .dec 2) (show (2 : Fin 7) ≠ 0 by decide))
      (ok_ite (a := 2 * n + K) ((h j).mono (by omega)) (ok_disp h n (j + 1)))).mono (by omega)

theorem ok_stepP (U : Machine) : Ok (3 * U.states + 22) (stepP U) :=
  (ok_disp (ok_bodyN U) U.states 0).mono (by omega)

theorem ok_initQ (U : Machine) : Ok (U.states + 6) (initQ U) :=
  (ok_seq (ok_setK 2 (by decide) _) (ok_seq (ok_op (o := .clr 3) (show (3 : Fin 7) ≠ 0 by decide))
    (ok_seq (ok_op (o := .clr 4) (show (4 : Fin 7) ≠ 0 by decide)) (ok_seq (ok_op (o := .clr 5) (show (5 : Fin 7) ≠ 0 by decide))
      (ok_seq (ok_op (o := .mov 6 0) (show (6 : Fin 7) ≠ 0 by decide)) (ok_op (o := .clr 1) (show (1 : Fin 7) ≠ 0 by decide))))))).mono
    (by have := U.start.isLt; omega)

theorem safe_mainP (U : Machine) : Safe 0 (mainP U) :=
  ⟨trivial, (ok_initQ U).2.1, (ok_stepP U).2.1⟩

/-! Evaluation lemmas. -/

theorem ev_incs (r : Fin 7) : ∀ (n : ℕ) (s : St 7), s.reg r + n < 2 ^ w →
    ev x w (incs r n) s = setReg s r (s.reg r + n)
  | 0, s, _ => by simp only [incs, ev, Nat.add_zero, sr_id]
  | n + 1, s, h => by
    have h1 : (s.reg r + 1) % 2 ^ w = s.reg r + 1 := Nat.mod_eq_of_lt (by omega)
    simp only [incs, ev, Op.sem, h1]
    rw [ev_incs r n _ (by rw [sr_self]; omega), sr_self, sr_sr]
    congr 1; omega

theorem ev_setK (r : Fin 7) (n : ℕ) (s : St 7) (h : n < 2 ^ w) :
    ev x w (setK r n) s = setReg s r n := by
  simp only [setK, ev, Op.sem]
  rw [ev_incs r n _ (by rw [sr_self]; omega), sr_self, sr_sr, Nat.zero_add]

theorem ev_br3 (P : Option Bool → Prog 7) (s : St 7) :
    ev x w (br3 P) s = ev x w (P (inSymAt x s)) s := by
  rcases h : inSymAt x s with _ | _ | _ <;> simp [br3, ev, Cond.eval, h]

theorem ev_brB (c : Cond 7) (P : Bool → Prog 7) (s : St 7) :
    ev x w (brB c P) s = ev x w (P (c.eval x s)) s := by
  cases h : c.eval x s <;> simp [brB, ev, h]

theorem ev_disp (bd : ℕ → Prog 7) (i0 : ℕ) : ∀ (n j : ℕ) (s : St 7), j ≤ i0 → i0 < j + n →
    s.reg 2 = i0 - j + 1 → ev x w (disp bd j n) s = ev x w (bd i0) (setReg s 2 0)
  | 0, j, s, h1, h2, _ => by omega
  | n + 1, j, s, h1, h2, h3 => by
    simp only [disp, ev, Op.sem, Cond.eval, sr_self, h3, Nat.add_sub_cancel]
    by_cases hj : i0 = j
    · subst hj; simp
    · have hne : i0 - j ≠ 0 := by omega
      simp only [beq_iff_eq, hne, if_false]
      rw [ev_disp bd i0 n (j + 1) _ (by omega) (by omega) (by rw [sr_self]; omega), sr_sr]

end prog

/-! ### Invariants of the simulation -/
section inv
variable {x : List Bool}

theorem symAt_nil (p : ℕ) : symAt [] p = none := by
  unfold symAt; split_ifs <;> simp

theorem symAt_append_le {l l' : List Bool} {p : ℕ} (h : p ≤ l.length) :
    symAt (l ++ l') p = symAt l p := by
  unfold symAt
  by_cases hp : p = 0
  · simp [hp]
  · simp only [hp, if_false]
    exact List.getElem?_append_left (by omega)

theorem symAt_concat (l : List Bool) (b : Bool) : symAt (l ++ [b]) (l.length + 1) = some b := by
  unfold symAt; simp

theorem symAt_gt {l : List Bool} {p : ℕ} (h : l.length < p) : symAt l p = none := by
  unfold symAt
  have hp : p ≠ 0 := by omega
  simp only [hp, if_false]
  rw [List.getElem?_eq_none_iff]; omega

structure Inv0 (p ih h : ℕ) (work : ℕ → Bool) (out : List Bool) (s : St 7) : Prop where
  ih : s.ih = ih
  hd : s.reg 5 = h
  tape : TapeRep work h (s.reg 3) (s.reg 4)
  cnt : s.reg 6 = p - out.length
  res : s.reg 1 = symCode (symAt out p)

theorem Inv0.set2 {p ih h : ℕ} {work : ℕ → Bool} {out : List Bool} {s : St 7}
    (hI : Inv0 p ih h work out s) (v : ℕ) : Inv0 p ih h work out (setReg s 2 v) := by
  refine ⟨hI.ih, ?_, ?_, ?_, ?_⟩
  · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hI.hd
  · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hI.tape
  · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hI.cnt
  · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hI.res

theorem pow4 {S W : ℕ} (hW : S + 2 ≤ W) : 4 * 2 ^ S ≤ 2 ^ W :=
  calc 4 * 2 ^ S = 2 ^ (S + 2) := by ring
    _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW

theorem inv_wr {S W p ih h : ℕ} {work : ℕ → Bool} {out : List Bool} {s : St 7} (b : Bool)
    (hI : Inv0 p ih h work out s) (hbl : ∀ j, S ≤ j → work j = false) (hW : S + 2 ≤ W) :
    Inv0 p ih h (Function.update work h b) out (ev x W (wr b) s) := by
  obtain ⟨hR, hL⟩ := tape_bounds hI.tape hbl
  have h1 : 2 ^ (S - h) ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
  have h2 := pow4 hW
  have m1 : 2 * (s.reg 4 / 2) % 2 ^ W = 2 * (s.reg 4 / 2) := Nat.mod_eq_of_lt (by omega)
  have m2 : (2 * (s.reg 4 / 2) + 1) % 2 ^ W = 2 * (s.reg 4 / 2) + 1 :=
    Nat.mod_eq_of_lt (by omega)
  have e : ev x W (wr b) s = setReg s 4 (2 * (s.reg 4 / 2) + b.toNat) := by
    cases b
    · simp only [wr, ev, Op.sem, sr_self, sr_sr, m1, Bool.false_eq_true, ↓reduceIte,
        Bool.toNat_false, Nat.add_zero]
    · simp only [wr, ev, Op.sem, sr_self, sr_sr, m1, m2, ↓reduceIte, Bool.toNat_true]
  rw [e]
  refine ⟨hI.ih, ?_, ?_, ?_, ?_⟩
  · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hI.hd
  · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact tape_write hI.tape b
  · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hI.cnt
  · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hI.res

theorem inv_mvW {S W p ih h : ℕ} {work : ℕ → Bool} {out : List Bool} {s : St 7} (m : Move)
    (hI : Inv0 p ih h work out s) (hbl : ∀ j, S ≤ j → work j = false) (hh : h < S)
    (hW : S + 2 ≤ W) : Inv0 p ih (m.apply h) work out (ev x W (mvW m) s) := by
  obtain ⟨hR, hL⟩ := tape_bounds hI.tape hbl
  have h1 : 2 ^ (S - h) ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
  have h2 := pow4 hW
  have h3 : 2 * 2 ^ h ≤ 2 ^ S := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hh
  have h4 : S < 2 ^ S := Nat.lt_two_pow_self
  cases m with
  | stay => exact hI
  | right =>
    have hodd := tape_odd hI.tape
    have tr := tape_right hI.tape
    have m1 : 2 * s.reg 3 % 2 ^ W = 2 * s.reg 3 := Nat.mod_eq_of_lt (by omega)
    have m2 : (2 * s.reg 3 + 1) % 2 ^ W = 2 * s.reg 3 + 1 := Nat.mod_eq_of_lt (by omega)
    have m3 : (h + 1) % 2 ^ W = h + 1 := Nat.mod_eq_of_lt (by omega)
    have e : ev x W (mvW .right) s =
        setReg (setReg (setReg s 3 (2 * s.reg 3 + (work h).toNat)) 4 (s.reg 4 / 2)) 5 (h + 1) := by
      cases hw : work h <;> rw [hw] at hodd
      · simp only [mvW, ev, Op.sem, Cond.eval, sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          hodd, m1, m2, m3, sr_sr, hI.hd, Bool.false_eq_true, Bool.toNat_false, Nat.add_zero]
      · simp only [mvW, ev, Op.sem, Cond.eval, sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          hodd, m1, m2, m3, sr_sr, hI.hd, Bool.toNat_true]
    rw [e]
    refine ⟨hI.ih, ?_, ?_, ?_, ?_⟩
    · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; rfl
    · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact tr
    · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hI.cnt
    · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hI.res
  | left =>
    by_cases h0 : h = 0
    · have e : ev x W (mvW .left) s = s := by
        simp only [mvW, ev, Cond.eval, hI.hd, h0, beq_self_eq_true, ↓reduceIte]
      rw [e]
      subst h0
      exact hI
    · have hpos : 0 < h := Nat.pos_of_ne_zero h0
      have hodd := tape_oddL hI.tape hpos
      have tl := tape_left hI.tape hpos
      have hz : (h == 0) = false := by simpa using h0
      have m1 : 2 * s.reg 4 % 2 ^ W = 2 * s.reg 4 := Nat.mod_eq_of_lt (by omega)
      have m2 : (2 * s.reg 4 + 1) % 2 ^ W = 2 * s.reg 4 + 1 := Nat.mod_eq_of_lt (by omega)
      have e : ev x W (mvW .left) s =
          setReg (setReg (setReg s 4 (2 * s.reg 4 + (work (h - 1)).toNat)) 3 (s.reg 3 / 2)) 5
            (h - 1) := by
        cases hw : work (h - 1) <;> rw [hw] at hodd
        · simp only [mvW, ev, Op.sem, Cond.eval, sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte,
            hz, hodd, m1, m2, sr_sr, hI.hd, Bool.false_eq_true, Bool.toNat_false, Nat.add_zero]
        · simp only [mvW, ev, Op.sem, Cond.eval, sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte,
            hz, hodd, m1, m2, sr_sr, hI.hd, Bool.false_eq_true, Bool.toNat_true]
      rw [e]
      refine ⟨hI.ih, ?_, ?_, ?_, ?_⟩
      · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; rfl
      · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact tl
      · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hI.cnt
      · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hI.res

theorem inv_mvI {W p ih h : ℕ} {work : ℕ → Bool} {out : List Bool} {s : St 7} (m : Move)
    (hI : Inv0 p ih h work out s) (hleg : m.apply ih ≤ x.length + 1) :
    Inv0 p (m.apply ih) h work out (ev x W (mvI m) s) := by
  cases m with
  | stay => exact hI
  | left =>
    refine ⟨?_, hI.hd, hI.tape, hI.cnt, hI.res⟩
    show s.ih - 1 = ih - 1
    rw [hI.ih]
  | right =>
    have hl : ih + 1 ≤ x.length + 1 := hleg
    refine ⟨?_, hI.hd, hI.tape, hI.cnt, hI.res⟩
    show (if s.ih ≤ x.length then s.ih + 1 else s.ih) = ih + 1
    rw [hI.ih, if_pos (by omega)]

theorem ev_em_some {W : ℕ} (hW : 2 < 2 ^ W) (b : Bool) (s : St 7) :
    ev x W (em (some b)) s = if s.reg 6 = 0 then s else
      if s.reg 6 - 1 = 0 then setReg (setReg s 6 (s.reg 6 - 1)) 1 (symCode (some b))
      else setReg s 6 (s.reg 6 - 1) := by
  simp only [em, ev, Cond.eval, Op.sem, sr_self, beq_iff_eq,
    ev_setK _ _ _ (lt_of_le_of_lt (symCode_le (some b)) hW)]

theorem inv_em {W p ih h : ℕ} {work : ℕ → Bool} {out : List Bool} {s : St 7} (e : Option Bool)
    (hI : Inv0 p ih h work out s) (hW : 2 < 2 ^ W) :
    Inv0 p ih h work (out ++ e.toList) (ev x W (em e) s) := by
  cases e with
  | none =>
    have : out ++ (none : Option Bool).toList = out := by simp
    rw [this]; exact hI
  | some b =>
    have hl : (out ++ (some b).toList).length = out.length + 1 := by simp
    have hc := hI.cnt
    rw [ev_em_some hW]
    by_cases hd : p ≤ out.length
    · rw [if_pos (by omega)]
      exact ⟨hI.ih, hI.hd, hI.tape, by rw [hl]; omega,
        by rw [symAt_append_le hd]; exact hI.res⟩
    · rw [if_neg (by omega)]
      by_cases hp : p = out.length + 1
      · rw [if_pos (by omega)]
        refine ⟨hI.ih, ?_, ?_, ?_, ?_⟩
        · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hI.hd
        · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hI.tape
        · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; rw [hl]; omega
        · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]
          rw [hp]; exact (congrArg symCode (symAt_concat out b)).symm
      · rw [if_neg (by omega)]
        refine ⟨hI.ih, ?_, ?_, ?_, ?_⟩
        · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hI.hd
        · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hI.tape
        · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; rw [hl]; omega
        · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]
          rw [hI.res, symAt_gt (l := out) (by omega), symAt_gt (by rw [hl]; omega)]

theorem inv_act {n S W p ih h : ℕ} {work : ℕ → Bool} {out : List Bool} {s : St 7}
    (a : Instruction n) (hI : Inv0 p ih h work out s) (hbl : ∀ j, S ≤ j → work j = false)
    (hh : h < S) (hW : S + 2 ≤ W) (hn : n + 1 < 2 ^ W)
    (hleg : a.inputMove.apply ih ≤ x.length + 1) :
    Inv0 p (a.inputMove.apply ih) (a.workMove.apply h) (Function.update work h a.workWrite)
        (out ++ a.emit.toList) (ev x W (act a) s) ∧
      (ev x W (act a) s).reg 2 = code a.next := by
  have hbl' : ∀ j, S ≤ j → Function.update work h a.workWrite j = false := fun j hj => by
    rw [Function.update_of_ne (by omega)]; exact hbl j hj
  have h2W : 2 < 2 ^ W := by
    have := pow4 hW
    have := Nat.one_le_two_pow (n := S)
    omega
  have h1 := inv_wr (x := x) a.workWrite hI hbl hW
  have h2 := inv_mvW (x := x) a.workMove h1 hbl' hh hW
  have h3 := inv_mvI (W := W) a.inputMove h2 hleg
  have h4 := inv_em (x := x) a.emit h3 h2W
  have hk : code a.next < 2 ^ W := by have := code_le a.next; omega
  simp only [act, ev]
  rw [ev_setK _ _ _ hk]
  exact ⟨h4.set2 _, sr_self _ _ _⟩

end inv

/-! ### The machine side -/
section machine

def MInv (S : ℕ) {U : Machine} (c : Configuration U) : Prop :=
  c.catalyst = [] ∧ c.catalystHead = 0 ∧ ∀ j, S ≤ j → c.work j = false

theorem cfg_aux {U : Machine} {x : List Bool} (a : Instruction U.states) (ih wh : ℕ)
    (wk : ℕ → Bool) (out : List Bool) (c' : Configuration U)
    (hs : (if a.inputMove.apply ih ≤ x.length + 1 ∧
          a.catalystMove.apply 0 ≤ ([] : List Bool).length ∧
          (a.catalystWrite.isSome → 0 < ([] : List Bool).length) then
        some (⟨a.next, a.inputMove.apply ih, a.workMove.apply wh, a.catalystMove.apply 0,
          Function.update wk wh a.workWrite,
          (match a.catalystWrite with
            | none => ([] : List Bool)
            | some b => ([] : List Bool).set 0 b),
          out ++ a.emit.toList⟩ : Configuration U)
      else none) = some c') :
    a.inputMove.apply ih ≤ x.length + 1 ∧
      c' = ⟨a.next, a.inputMove.apply ih, a.workMove.apply wh, 0,
        Function.update wk wh a.workWrite, [], out ++ a.emit.toList⟩ := by
  obtain ⟨nx, ww, cw, im, wm, cm, e⟩ := a
  split_ifs at hs with hl
  obtain ⟨h1, h2, h3⟩ := hl
  refine ⟨h1, ?_⟩
  have h2' : cm.apply 0 = 0 := Nat.le_zero.mp h2
  cases cw with
  | some b => exact absurd (h3 rfl) (by simp)
  | none =>
    rw [← Option.some.inj hs]
    simp only [h2']

theorem step_char {U : Machine} {x : List Bool} {c c' : Configuration U} {q : Fin U.states}
    (hq : c.state = some q) (hc : c.catalyst = []) (hh : c.catalystHead = 0)
    (hs : U.step x c = some c') :
    ∃ a : Instruction U.states,
      a = U.table q (if c.inputHead = 0 then none else x[c.inputHead - 1]?)
        (c.work c.workHead) none (c.inputHead == 0) (c.workHead == 0) true ∧
      a.inputMove.apply c.inputHead ≤ x.length + 1 ∧
      c' = ⟨a.next, a.inputMove.apply c.inputHead, a.workMove.apply c.workHead, 0,
        Function.update c.work c.workHead a.workWrite, [], c.output ++ a.emit.toList⟩ := by
  obtain ⟨st, ih, wh, chd, wk, cat, out⟩ := c
  simp only at hq hc hh
  subst hq hc hh
  exact ⟨_, rfl, cfg_aux (U.table q (if ih = 0 then none else x[ih - 1]?) (wk wh) none
    (ih == 0) (wh == 0) true) ih wh wk out c' hs⟩

theorem step_halted {U : Machine} {x : List Bool} {c : Configuration U} (h : c.state = none) :
    U.step x c = some c := by
  simp [Machine.step, h]

theorem run_succ' (U : Machine) (x τ : List Bool) (t : ℕ) :
    U.run x τ (t + 1) = (U.run x τ t).bind (U.step x) := rfl

theorem run_prefix {U : Machine} {x τ : List Bool} : ∀ {t : ℕ} {c : Configuration U},
    U.run x τ t = some c → ∀ s, s ≤ t → ∃ c', U.run x τ s = some c'
  | 0, c, h, s, hs => by
    have : s = 0 := by omega
    subst this; exact ⟨c, h⟩
  | t + 1, c, h, s, hs => by
    rcases Nat.lt_or_ge s (t + 1) with h1 | h1
    · rw [run_succ'] at h
      cases hr : U.run x τ t with
      | none => rw [hr] at h; exact absurd h (by simp)
      | some c0 => exact run_prefix hr s (by omega)
    · have : s = t + 1 := by omega
      subst this; exact ⟨c, h⟩

theorem run_halted {U : Machine} {x τ : List Bool} {i : ℕ} {c : Configuration U}
    (hr : U.run x τ i = some c) (hn : c.state = none) : ∀ m, U.run x τ (i + m) = some c
  | 0 => hr
  | m + 1 => by
    show (U.run x τ (i + m)).bind (U.step x) = some c
    rw [run_halted hr hn m]
    exact step_halted hn

theorem run_minv {U : Machine} {x : List Bool} {t S : ℕ} (hwb : U.workBound x [] t S) :
    ∀ i, i ≤ t → ∀ c, U.run x [] i = some c → MInv S c
  | 0, _, c, h => by
    have : c = U.initial [] := (Option.some.inj h).symm
    subst this; exact ⟨rfl, rfl, fun _ _ => rfl⟩
  | i + 1, hi, c, h => by
    rw [run_succ'] at h
    cases hr : U.run x [] i with
    | none => rw [hr] at h; exact absurd h (by simp)
    | some c0 =>
      rw [hr] at h
      have hs : U.step x c0 = some c := h
      have hm := run_minv hwb i (by omega) c0 hr
      have hh := hwb i (by omega) c0 hr
      cases hst : c0.state with
      | none =>
        rw [step_halted hst] at hs
        rw [← Option.some.inj hs]; exact hm
      | some q =>
        obtain ⟨a, _, _, rfl⟩ := step_char hst hm.1 hm.2.1 hs
        refine ⟨rfl, rfl, fun j hj => ?_⟩
        show Function.update c0.work c0.workHead a.workWrite j = false
        rw [Function.update_of_ne (by omega)]; exact hm.2.2 j hj

end machine

/-! ### The simulation -/
section sim

def Sim (p : ℕ) {U : Machine} (c : Configuration U) (s : St 7) : Prop :=
  Inv0 p c.inputHead c.workHead c.work c.output s ∧ s.reg 2 = code c.state

theorem sim_step {U : Machine} {w : List Bool} {W S p : ℕ} {c c' : Configuration U} {s : St 7}
    {q : Fin U.states} (hq : c.state = some q) (hm : MInv S c) (hh : c.workHead < S)
    (hs : U.step w c = some c') (hW : S + 2 ≤ W) (hW2 : U.states + 1 < 2 ^ W)
    (hsim : Sim p c s) : Sim p c' (ev w W (stepP U) s) := by
  obtain ⟨a, ha, hleg, rfl⟩ := step_char hq hm.1 hm.2.1 hs
  obtain ⟨hI, hq2⟩ := hsim
  rw [hq] at hq2
  have hI0 : Inv0 p c.inputHead c.workHead c.work c.output (setReg s 2 0) := hI.set2 0
  have e0 : ev w W (stepP U) s = ev w W (act a) (setReg s 2 0) := by
    unfold stepP
    rw [ev_disp (bodyN U) q.val U.states 0 s (Nat.zero_le _) (by omega) (by rw [hq2]; rfl)]
    have hb : bodyN U q.val = body U q := by unfold bodyN; rw [dif_pos q.isLt]
    rw [hb]
    unfold body
    simp only [ev_br3, ev_brB]
    have e1 : inSymAt w (setReg s 2 0)
        = (if c.inputHead = 0 then none else w[c.inputHead - 1]?) := by
      unfold inSymAt; rw [hI0.ih]
    have e2 : (Cond.odd 4).eval w (setReg s 2 0) = c.work c.workHead := tape_odd hI0.tape
    have e3 : (Cond.inOrigin : Cond 7).eval w (setReg s 2 0) = (c.inputHead == 0) := by
      simp only [Cond.eval]; rw [hI0.ih]
    have e4 : (Cond.zero 5).eval w (setReg s 2 0) = (c.workHead == 0) := by
      simp only [Cond.eval]; rw [hI0.hd]
    rw [e1, e2, e3, e4, ← ha]
  rw [e0]
  exact inv_act a hI0 hm.2.2 hh hW hW2 hleg

theorem loop_sim {U : Machine} {w : List Bool} {W S p t : ℕ} {cT : Configuration U}
    (hT : U.run w [] t = some cT) (hTn : cT.state = none) (hwb : U.workBound w [] t S)
    (hW : S + 2 ≤ W) (hW2 : U.states + 1 < 2 ^ W) :
    ∀ (n i : ℕ) (c : Configuration U) (s : St 7), i + n = t → U.run w [] i = some c →
      Sim p c s →
      ∃ s' T, Exec w W (.loop (.neg (.zero 2)) (stepP U)) s s' T ∧ Sim p cT s' ∧
        T ≤ (n + 1) * (3 * U.states + 23) := by
  intro n
  induction n with
  | zero =>
    intro i c s hi hr hsim
    have : i = t := by omega
    subst this
    have hc : c = cT := Option.some.inj (hr.symm.trans hT)
    subst hc
    refine ⟨s, 1, .loopF ?_, hsim, by omega⟩
    simp [Cond.eval, hsim.2, hTn, code]
  | succ n ih =>
    intro i c s hi hr hsim
    cases hst : c.state with
    | none =>
      have hc : c = cT := by
        have := run_halted hr hst (n + 1)
        rw [hi, hT] at this
        exact (Option.some.inj this).symm
      subst hc
      refine ⟨s, 1, .loopF ?_, hsim, ?_⟩
      · simp [Cond.eval, hsim.2, hst, code]
      · have : 1 * 1 ≤ (n + 1 + 1) * (3 * U.states + 23) :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
    | some q =>
      obtain ⟨c', hr'⟩ := run_prefix hT (i + 1) (by omega)
      have hs : U.step w c = some c' := by
        have := hr'
        rw [run_succ', hr] at this
        exact this
      have hsim' := sim_step hst (run_minv hwb i (by omega) c hr) (hwb i (by omega) c hr) hs
        hW hW2 hsim
      obtain ⟨t1, e1, ht1⟩ := exec_ev (x := w) (w := W) (stepP U) (ok_stepP U).1 s
      obtain ⟨s', T, e2, hs', hT'⟩ := ih (i + 1) c' _ (by omega) hr' hsim'
      refine ⟨s', t1 + T + 1, .loopT ?_ e1 e2, hs', ?_⟩
      · simp [Cond.eval, hsim.2, hst, code]
      · have := (ok_stepP U).2.2
        have e : (n + 1 + 1) * (3 * U.states + 23)
            = (n + 1) * (3 * U.states + 23) + (3 * U.states + 23) := by ring
        omega

theorem rewind_exec {x : List Bool} {w : ℕ} : ∀ (n : ℕ) (s : St 7), s.ih = n →
    Exec x w rewind s { s with ih := 0 } (2 * n + 1)
  | 0, s, h => by
    have : ({ s with ih := 0 } : St 7) = s := by cases s; simp_all
    rw [this]
    exact .loopF (by simp [Cond.eval, h])
  | n + 1, s, h => by
    have e1 : Exec x w (.op .inL) s { s with ih := n } 1 := by
      have := Exec.op (x := x) (w := w) (.inL : Op 7) s
      simpa [Op.sem, h] using this
    have e2 := rewind_exec (x := x) (w := w) n { s with ih := n } rfl
    have e3 : 2 * (n + 1) + 1 = 1 + (2 * n + 1) + 1 := by omega
    rw [e3]
    exact Exec.loopT (by simp [Cond.eval, h]) e1 e2

theorem init_sim {x : List Bool} (U : Machine) {W : ℕ} (hW2 : U.states + 1 < 2 ^ W) (s : St 7)
    (hih : s.ih = 0) : Sim (s.reg 0) (U.initial []) (ev x W (initQ U) s) := by
  have hk : U.start.val + 1 < 2 ^ W := by have := U.start.isLt; omega
  have e : ev x W (initQ U) s = setReg (setReg (setReg (setReg (setReg (setReg s 2
      (U.start.val + 1)) 3 0) 4 0) 5 0) 6 (s.reg 0)) 1 0 := by
    simp only [initQ, ev, Op.sem, ev_setK _ _ _ hk, sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  rw [e]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact hih
  · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; rfl
  · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact tape_init
  · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; rfl
  · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    show 0 = symCode (symAt [] (s.reg 0))
    rw [symAt_nil]; rfl
  · simp only [sr_reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]; rfl

theorem core (U : Machine) {w y : List Bool} {S T W : ℕ} (hE : Evaluates U w [] y S T)
    (hW : S + 2 ≤ W) (hW2 : U.states + 1 < 2 ^ W) (s : St 7) (hih : s.ih ≤ w.length + 1) :
    ∃ s' t, Exec w W (mainP U) s s' t ∧ s'.reg 1 = symCode (symAt y (s.reg 0)) ∧
      t ≤ 2 * (w.length + 1) + 1 + (U.states + 6) + (T + 1) * (3 * U.states + 23) := by
  obtain ⟨t, htT, cT, hrun, hnone, -, hout, hwb⟩ := hE
  have e1 := rewind_exec (x := w) (w := W) s.ih s rfl
  obtain ⟨t2, e2, ht2⟩ := exec_ev (x := w) (w := W) (initQ U) (ok_initQ U).1 { s with ih := 0 }
  have hsim : Sim (s.reg 0) (U.initial []) (ev w W (initQ U) { s with ih := 0 }) :=
    init_sim U hW2 { s with ih := 0 } rfl
  obtain ⟨s', T', e3, hs', hT'⟩ := loop_sim (p := s.reg 0) hrun hnone hwb hW hW2 t 0
    (U.initial []) _ (by omega) rfl hsim
  refine ⟨s', _, .seq e1 (.seq e2 e3), ?_, ?_⟩
  · rw [hs'.1.res, hout]
  · have h1 := (ok_initQ U).2.2
    have h2 : (t + 1) * (3 * U.states + 23) ≤ (T + 1) * (3 * U.states + 23) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

theorem final_arith (n k A : ℕ) (hn : 2 ≤ n) :
    2 * n + A + (n ^ k + 1) * A ≤ n ^ (k + 1 + (2 * A + 2)) := by
  have hP : n ≤ n ^ (k + 1) := Nat.le_self_pow (by omega) n
  have hk : n ^ k * 2 ≤ n ^ (k + 1) := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hn
  have hA : 2 * A + 2 ≤ n ^ (2 * A + 2) :=
    (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hn _)
  have p1 : n ^ k * 2 * A ≤ n ^ (k + 1) * A := Nat.mul_le_mul_right _ hk
  have p2 : 2 * A ≤ n ^ (k + 1) * A := Nat.mul_le_mul_right _ (hn.trans hP)
  have h1 : 2 * n + A + (n ^ k + 1) * A ≤ (2 * A + 2) * n ^ (k + 1) := by nlinarith
  calc 2 * n + A + (n ^ k + 1) * A ≤ (2 * A + 2) * n ^ (k + 1) := h1
    _ ≤ n ^ (2 * A + 2) * n ^ (k + 1) := Nat.mul_le_mul_right _ hA
    _ = n ^ (k + 1 + (2 * A + 2)) := by rw [← pow_add]; congr 1; omega

theorem reader (U : Machine) (k R : ℕ) (w y : List Bool)
    (hE : Evaluates U w [] y (k * logBudget w.length) ((w.length + 2) ^ k)) (W : ℕ)
    (hW : (k + (U.states + 2)) * logBudget w.length ≤ W) :
    ReaderOK R 5 (liftP R (mainP U)) w y W
      ((w.length + 2) ^ (k + 1 + (2 * (3 * U.states + 23) + 2))) := by
  intro ŝ hs hp hih
  have hlb : 1 ≤ logBudget w.length := by unfold logBudget; omega
  have hW0 : k * logBudget w.length + (U.states + 2) ≤ W := by
    have : (U.states + 2) * 1 ≤ (U.states + 2) * logBudget w.length :=
      Nat.mul_le_mul_left _ hlb
    rw [Nat.add_mul] at hW
    omega
  have hW1 : k * logBudget w.length + 2 ≤ W := by omega
  have hW2 : U.states + 1 < 2 ^ W :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨f, s, rfl⟩ : ∃ (f : Fin R → ℕ) (s : St 7), comb f s = ŝ := ⟨_, _, comb_proj ŝ⟩
  have hs' : ∀ j : Fin 7, s.reg j < 2 ^ W := fun j =>
    lt_of_eq_of_lt (comb_nat f s j).symm (hs j)
  have hih' : s.ih ≤ w.length + 1 := hih
  obtain ⟨s', t, he, hres, ht⟩ := core U hE hW1 hW2 s hih'
  have hfr := exec_safe he (safe_mainP U)
  have hb := exec_bdd he hs'
  have hi := exec_ih he hih'
  refine ⟨comb f s', t, lift_exec f he, ⟨?_, ?_, ?_, ?_, hfr.2.1, hfr.2.2.1, hfr.2.2.2, hi⟩, ?_⟩
  · intro r
    exact (comb_cast f s' r).trans (comb_cast f s r).symm
  · exact (comb_nat f s' 0).trans (hfr.1.trans (comb_nat f s 0).symm)
  · exact (comb_nat f s' 1).trans (hres.trans
      (congrArg (fun v => symCode (symAt y v)) (comb_nat f s 0).symm))
  · intro j
    exact lt_of_eq_of_lt (comb_nat f s' j) (hb j)
  · refine le_trans ht (le_trans ?_
      (final_arith (w.length + 2) k (3 * U.states + 23) (by omega)))
    omega

end sim

end TrRead

theorem solution (U : CatalyticMatching.General.Machine) (k R : ℕ) :
    ∃ (E c q : ℕ) (Rd : CatalyticMatching.Impl.Prog (R + (E + 2))),
      ∀ (w y : List Bool),
        CatalyticNC2.Evaluates U w [] y (k * CatalyticMatching.General.logBudget w.length)
          ((w.length + 2) ^ k) →
        ∀ W : ℕ, c * CatalyticMatching.General.logBudget w.length ≤ W →
          CatalyticNC2.ReaderOK R E Rd w y W ((w.length + 2) ^ q) :=
  ⟨5, k + (U.states + 2), k + 1 + (2 * (3 * U.states + 23) + 2), TrRead.liftP R (TrRead.mainP U),
    fun w y hE W hW => TrRead.reader U k R w y hE W hW⟩
