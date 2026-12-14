-- Prove2me | solution 1 for TCS7167Packing.machine_transfer
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T07:18:52.161565+00:00
-- url     : https://prove2.me/submissions/f979ae2b-3741-4874-8e8d-d7be14429953

import Definitions.hex_35.hex_7c.Def_AtlasBitStacks
import Definitions.hex_49.hex_fc.Def_TCS7167_RowFormat

namespace AtlasLengthPrefix
open Atlas500.B

private abbrev State (M : TM) := Fin (M.states + 1)
private abbrev Tape (M : TM) := Fin (M.tapes + 1)
private abbrev Cell (M : TM) := Fin (M.symbols + 3)

private def liftQ {M : TM} (q : State M) : Fin (M.states + 2 + 1) :=
  ⟨q.val + 2, by have := q.isLt; omega⟩

private def liftAction {M : TM} :
    Action (State M) (Cell M) (Tape M) →
    Action (Fin (M.states + 2 + 1)) (Cell M) (Tape M)
  | .halt => .halt
  | .step q wr mv out => .step (liftQ q) wr mv out

private def onInput {M : TM} (mv : Move) (i : Tape M) : Move :=
  if i = 0 then mv else .stay

/-- Two fresh states read the input without altering any tape, emit its unary
length and a delimiter, and rewind before transferring control. -/
def wrap (M : TM) : TM where
  states := M.states + 2
  symbols := M.symbols
  tapes := M.tapes
  table q read coin :=
    if q.val = 0 then
      if read 0 = 0 then .step 1 read (onInput (M := M) .left) (some false)
      else .step 0 read (onInput (M := M) .right) (some true)
    else if q.val = 1 then
      if read 0 = 0 then .step (liftQ (M := M) 0) read (onInput (M := M) .right) none
      else .step 1 read (onInput (M := M) .left) none
    else liftAction (M.table ⟨q.val-2, by have := q.isLt; omega⟩ read coin)

private def lifted {M : TM} (s : Config M) (rev : Word) : Config (wrap M) where
  q := liftQ s.q
  head := s.head
  cells := s.cells
  revOutput := s.revOutput ++ rev

private theorem relay (M : TM) (t : ℕ) (r : ℕ → Bool) (s : Config M) (rev : Word) :
    sim (wrap M) t r (lifted s rev) =
      (sim M t r s).map (fun w => rev.reverse ++ w) := by
  induction t generalizing r s with
  | zero => rfl
  | succ t ih =>
    unfold sim
    simp only [lifted, wrap, liftQ, Nat.add_eq_zero_iff, and_false, Nat.reduceEqDiff,
      ↓reduceIte, Nat.add_sub_cancel]
    cases h : M.table s.q (fun i => s.cells i (s.head i)) (r 0) with
    | halt => simp [liftAction, List.reverse_append]
    | step q wr mv out =>
      simp only [liftAction]
      rw [← List.append_assoc]
      exact ih (fun j => r (j+1)) ⟨q, (fun i => match mv i with
        | .left => s.head i - 1 | .stay => s.head i | .right => s.head i + 1),
        (fun i j => if j = s.head i then wr i else s.cells i j), out.toList ++ s.revOutput⟩

private def pos {M : TM} (j : ℤ) (i : Tape M) : ℤ := if i = 0 then j else 0
private def scanCfg (M : TM) (w : Word) (q : Fin (M.states+2+1)) (j : ℤ) (rev : Word) :
    Config (wrap M) := ⟨q, pos (M := M) j, (initial M w).cells, rev⟩

private theorem sameWrite {M : TM} (cells : Tape M → ℤ → Cell M) (head : Tape M → ℤ) :
    (fun i j => if j = head i then cells i (head i) else cells i j) = cells := by
  funext i j
  split <;> simp_all

private theorem seek_right {M : TM} (j : ℤ) :
    (fun i : Tape M => match onInput (M := M) .right i with
      | .left => pos j i - 1 | .stay => pos j i | .right => pos j i + 1) = pos (M := M) (j+1) := by
  funext i
  by_cases h : i = 0 <;> simp [onInput, pos, h]

private theorem seek_left {M : TM} (j : ℤ) :
    (fun i : Tape M => match onInput (M := M) .left i with
      | .left => pos j i - 1 | .stay => pos j i | .right => pos j i + 1) = pos (M := M) (j-1) := by
  funext i
  by_cases h : i = 0 <;> simp [onInput, pos, h]

private theorem activeCell (M : TM) (w : Word) (j : ℕ) (hj : j < w.length) :
    (initial M w).cells 0 (pos (M := M) j 0) ≠ 0 := by
  simp [initial, pos, List.getElem?_eq_getElem hj]
  cases w[j] <;> intro h <;> have hv := congrArg Fin.val h <;> simp [Nat.mod_eq_of_lt (by omega : 2 < M.symbols+3)] at hv

private theorem scanOne (M : TM) (w : Word) (j t : ℕ) (rev : Word) (hj : j < w.length) :
    sim (wrap M) (t+1) (fun _ => false) (scanCfg M w 0 j rev) =
    sim (wrap M) t (fun _ => false) (scanCfg M w 0 (j+1 : ℤ) (true :: rev)) := by
  simp only [sim, scanCfg, wrap, Fin.val_zero, ↓reduceIte, activeCell M w j hj,
    Option.toList_some, List.singleton_append]
  apply congrArg (sim (wrap M) t (fun _ => false))
  congr 1
  · exact seek_right (M := M) j
  · exact sameWrite (M := M) (initial M w).cells _

private theorem scanEnd (M : TM) (w : Word) (t : ℕ) (rev : Word) :
    sim (wrap M) (t+1) (fun _ => false) (scanCfg M w 0 w.length rev) =
    sim (wrap M) t (fun _ => false) (scanCfg M w 1 ((w.length:ℤ)-1) (false :: rev)) := by
  have hz : (initial M w).cells 0 (pos (M := M) w.length 0) = 0 := by simp [initial, pos]
  simp only [sim, scanCfg, wrap, Fin.val_zero, ↓reduceIte, hz, Option.toList_some, List.singleton_append]
  apply congrArg (sim (wrap M) t (fun _ => false))
  congr 1
  · exact seek_left (M := M) w.length
  · exact sameWrite (M := M) (initial M w).cells _

private theorem rewindOne (M : TM) (w : Word) (j t : ℕ) (rev : Word) (hj : j < w.length) :
    sim (wrap M) (t+1) (fun _ => false) (scanCfg M w 1 j rev) =
    sim (wrap M) t (fun _ => false) (scanCfg M w 1 ((j:ℤ)-1) rev) := by
  have h1 : ((1 : Fin (M.states+2+1)):ℕ) = 1 := by simp
  simp only [sim, scanCfg, wrap, h1, Nat.one_ne_zero, ↓reduceIte, activeCell M w j hj,
    Option.toList_none, List.nil_append]
  apply congrArg (sim (wrap M) t (fun _ => false))
  congr 1
  · exact seek_left (M := M) j
  · exact sameWrite (M := M) (initial M w).cells _

private theorem rewindEnd (M : TM) (w : Word) (t : ℕ) (rev : Word) :
    sim (wrap M) (t+1) (fun _ => false) (scanCfg M w 1 (-1) rev) =
    sim (wrap M) t (fun _ => false) (lifted (initial M w) rev) := by
  have h1 : ((1 : Fin (M.states+2+1)):ℕ) = 1 := by simp
  have hz : (initial M w).cells 0 (pos (M := M) (-1) 0) = 0 := by simp [initial, pos]
  simp only [sim, scanCfg, wrap, h1, Nat.one_ne_zero, ↓reduceIte, hz,
    Option.toList_none, List.nil_append]
  apply congrArg (sim (wrap M) t (fun _ => false))
  change Config.mk _ _ _ _ = Config.mk _ _ _ _
  congr 1
  · exact (seek_right (M := M) (-1)).trans (by funext i; simp [pos, initial])
  · exact sameWrite (M := M) (initial M w).cells _

private theorem rewind (M : TM) (w : Word) (j t : ℕ) (rev : Word) (hj : j ≤ w.length) :
    sim (wrap M) (t+1+j) (fun _ => false) (scanCfg M w 1 ((j:ℤ)-1) rev) =
    sim (wrap M) t (fun _ => false) (lifted (initial M w) rev) := by
  induction j with
  | zero => simpa using rewindEnd M w t rev
  | succ j ih =>
    rw [Nat.cast_succ, add_sub_cancel_right]
    exact (rewindOne M w j (t+1+j) rev (by omega)).trans (ih (by omega))

private theorem scan (M : TM) (w : Word) (j left t : ℕ) (rev : Word) (hj : j+left = w.length) :
    sim (wrap M) (t+left) (fun _ => false) (scanCfg M w 0 j rev) =
    sim (wrap M) t (fun _ => false)
      (scanCfg M w 0 w.length (List.replicate left true ++ rev)) := by
  induction left generalizing j rev with
  | zero => simpa using congrArg (fun (a : ℕ) => sim (wrap M) t (fun _ => false)
      (scanCfg M w 0 a rev)) hj
  | succ left ih =>
    rw [← Nat.add_assoc, scanOne M w j (t+left) rev (by omega)]
    simpa [List.replicate_succ', List.append_assoc] using
      ih (j+1) (true::rev) (by omega)

/-- Exact overhead, including the empty input case and timeouts. -/
theorem wrap_det (M : TM) (w : Word) (t : ℕ) :
    det (wrap M) w (t + 2*(w.length+1)) =
      (det M w t).map (fun y => List.replicate w.length true ++ false :: y) := by
  let n := w.length
  have hi : initial (wrap M) w = scanCfg M w 0 0 [] := by
    unfold initial scanCfg
    congr 1
    funext i
    simp [pos]
  unfold det
  rw [hi, show t+2*(w.length+1) = (t+1+w.length+1)+w.length by omega]
  rw [show (0:ℤ) = (↑(0:ℕ):ℤ) by rfl,
    scan M w 0 w.length (t+1+w.length+1) [] (by omega)]
  rw [scanEnd, rewind M w w.length t _ le_rfl, relay]
  simp [List.reverse_cons, List.append_assoc]

private theorem sim_more (M : TM) (t u : ℕ) (htu : t ≤ u) (r : ℕ → Bool)
    (s : Config M) (y : Word) (h : sim M t r s = some y) : sim M u r s = some y := by
  induction t generalizing u r s with
  | zero => simp [sim] at h
  | succ t ih =>
    cases u with
    | zero => omega
    | succ u =>
      simp only [sim] at h ⊢
      split at h
      · exact h
      · exact ih u (by omega) _ _ h

theorem fp_length_prefix (f : Word → Word) (hf : FP f) :
    FP (fun w => List.replicate w.length true ++ false :: f w) := by
  obtain ⟨M,B,k,hM⟩ := hf
  refine ⟨wrap M, B+2, k+1, fun w => ?_⟩
  have enough : polyBound B k w.length + 2*(w.length+1) ≤ polyBound (B+2) (k+1) w.length := by
    unfold polyBound
    rw [pow_succ, Nat.add_mul]
    have hpow : 1 ≤ (w.length+1)^k := Nat.one_le_pow _ _ (by omega)
    nlinarith [Nat.mul_le_mul_left (B*(w.length+1)^k) (Nat.le_add_left 1 w.length),
      Nat.mul_le_mul_right (w.length+1) hpow]
  apply sim_more _ _ _ enough
  change det (wrap M) w _ = _
  rw [wrap_det, hM]
  rfl

end AtlasLengthPrefix

namespace AtlasBitStacks
open Atlas500.B

private abbrev Phase (Q : Type) (t : ℕ) := Q ⊕ (Q × (Fin (t+1) → Option Bool))

private noncomputable def code {Q : Type} [Fintype Q] {t : ℕ} (q : Q) :
    Phase Q t ≃ Fin (Fintype.card (Phase Q t) - 1 + 1) := by
  classical
  haveI : Nonempty (Phase Q t) := ⟨Sum.inl q⟩
  let e : Phase Q t ≃ Fin (Fintype.card (Phase Q t) - 1 + 1) := (Fintype.equivFin (Phase Q t)).trans (finCongr (by have := Fintype.card_pos (α := Phase Q t); omega))
  exact e.trans (Equiv.swap (e (Sum.inl q)) 0)

private theorem start_code {Q : Type} [Fintype Q] {t : ℕ} (q : Q) :
    code (t := t) q (Sum.inl q) = 0 := by simp [code]

private def letter : Option Bool → Fin 3
  | none => 0
  | some false => 1
  | some true => 2

private def decode (b : Fin 3) : Option Bool :=
  if b = 0 then none else some (b = 2)

private theorem decode_letter (b : Option Bool) : decode (letter b) = b := by
  cases b with
  | none => rfl
  | some b => cases b <;> rfl

private def dir : Edit → Move
  | .keep => .stay
  | .pop => .right
  | .push _ => .left

private def pending : Edit → Option Bool
  | .push b => some b
  | _ => none

private def resultCell (b : Option Bool) (old : Fin 3) : Fin 3 :=
  match b with
  | none => old
  | some x => letter (some x)

noncomputable def compile {Q : Type} [Fintype Q] {t : ℕ} (P : Program Q t) : TM where
  states := Fintype.card (Phase Q t) - 1
  tapes := t
  symbols := 0
  table := fun state read _ =>
    match (code P.start).symm state with
    | .inl q =>
      match P.table q (fun i => decode (read i)) with
      | none => .halt
      | some (next,cmd,out) =>
        .step (code P.start (.inr (next, fun i => pending (cmd i))))
          read (fun i => dir (cmd i)) out
    | .inr (q,writes) =>
      .step (code P.start (.inl q)) (fun i => resultCell (writes i) (read i))
        (fun _ => .stay) none

private def offset (p : ℤ) : Edit → ℤ
  | .keep => p
  | .pop => p+1
  | .push _ => p-1

/-- A stack is read starting at its head and continuing to the right. Cells
strictly to its left are unrestricted, so a push can reuse any such cell. -/
private def Represents (w : Word) (p : ℤ) (cells : ℤ → Fin 3) : Prop :=
  ∀ j : ℕ, cells (p+j) = letter (w[j]?)

private theorem edit_correct (w : Word) (p : ℤ) (c : ℤ → Fin 3)
    (h : Represents w p c) (e : Edit) :
    let p' := offset p e
    Represents (e.apply w) p' (fun x =>
      if x = p' then resultCell (pending e) (c p') else c x) := by
  intro p' j
  cases e with
  | keep =>
    simp only [p', offset, Edit.apply, pending, resultCell]
    split
    · rename_i he
      simpa [he] using h j
    · exact h j
  | pop =>
    simp only [p', offset, Edit.apply, pending, resultCell, List.getElem?_tail]
    have ha : p + 1 + ↑j = p + ↑(j+1) := by omega
    rw [ha]
    split
    · rename_i he
      rw [← he]; exact h (j+1)
    · exact h _
  | push b =>
    cases j with
    | zero => simp [p', offset, Edit.apply, pending, resultCell]
    | succ j =>
      have he : p - 1 + ↑(j+1) ≠ p-1 := by omega
      simpa only [p', offset, Edit.apply, List.getElem?_cons_succ, if_neg (by omega : p + (j:ℤ) ≠ p-1),
        show p-1+↑(j+1) = p+↑j by omega] using h j

private def changeCfg {M : TM} (s : Config M) (q : Fin (M.states+1))
    (wr : Fin (M.tapes+1) → Fin (M.symbols+3)) (mv : Fin (M.tapes+1) → Move)
    (out : Option Bool) : Config M :=
  ⟨q, fun i => match mv i with
    | .left => s.head i - 1 | .stay => s.head i | .right => s.head i + 1,
   fun i j => if j = s.head i then wr i else s.cells i j, out.toList ++ s.revOutput⟩

private theorem step_sim {M : TM} (s : Config M) (fuel : ℕ) {q wr mv out}
    (h : M.table s.q (fun i => s.cells i (s.head i)) false = .step q wr mv out) :
    sim M (fuel+1) (fun _ => false) s =
    sim M fuel (fun _ => false) (changeCfg s q wr mv out) := by
  rw [sim, h]
  rfl

private theorem simulate {Q : Type} [Fintype Q] {t : ℕ} (P : Program Q t) (fuel : ℕ)
    (q : Q) (bank : Bank t) (s : Config (compile P)) (hq : s.q = code P.start (.inl q))
    (hbank : ∀ i, Represents (bank i) (s.head i) (s.cells i)) :
    sim (compile P) (2*fuel) (fun _ => false) s = run P fuel q bank s.revOutput := by
  induction fuel generalizing q bank s with
  | zero => rfl
  | succ fuel ih =>
    have hread : (fun i : Fin (t+1) => decode (s.cells i (s.head i))) = fun i => (bank i)[0]? := by
      funext i
      rw [show s.cells i (s.head i) = letter ((bank i)[0]?) by change @Eq (Fin 3) _ _; simpa using hbank i 0, decode_letter]
    rw [show 2*(fuel+1) = (2*fuel+1)+1 by omega]
    cases ht : P.table q (fun i => (bank i)[0]?) with
    | none =>
      have hh : (compile P).table s.q (fun i => s.cells i (s.head i)) false = .halt := by
        simp only [compile, hq, Equiv.symm_apply_apply, hread, ht]
      simp only [sim, hh, run, ht]
    | some inst =>
      obtain ⟨next,cmd,out⟩ := inst
      let mid := changeCfg s (code P.start (.inr (next, fun i => pending (cmd i))))
        (fun i => s.cells i (s.head i)) (fun i => dir (cmd i)) out
      have first : sim (compile P) (2*fuel+1+1) (fun _ => false) s =
          sim (compile P) (2*fuel+1) (fun _ => false) mid := by
        apply step_sim
        simp only [compile, hq, Equiv.symm_apply_apply, hread, ht]
      let finalCfg := changeCfg mid (code P.start (.inl next))
        (fun i => resultCell (pending (cmd i)) (mid.cells i (mid.head i))) (fun _ => .stay) none
      have second : sim (compile P) (2*fuel+1) (fun _ => false) mid =
          sim (compile P) (2*fuel) (fun _ => false) finalCfg := by
        apply step_sim
        simp only [compile, mid, changeCfg, Equiv.symm_apply_apply]
      rw [first, second, run, ht]
      apply ih (s := finalCfg) (hq := rfl)
      intro i
      have hhead : mid.head i = offset (s.head i) (cmd i) := by simp only [mid, changeCfg]; cases cmd i <;> rfl
      have hc (j : ℤ) : mid.cells i j = s.cells i j := by simp [mid, changeCfg]; rintro rfl; rfl
      change Represents _ (mid.head i) (fun j => if j = mid.head i then
        resultCell (pending (cmd i)) (mid.cells i (mid.head i)) else mid.cells i j)
      simp only [hc, hhead]
      exact edit_correct _ _ _ (hbank i) _

theorem compile_det {Q : Type} [Fintype Q] {t : ℕ} (P : Program Q t) (fuel : ℕ) (w : Word) :
    det (compile P) w (2*fuel) = run P fuel P.start (input t w) [] := by
  apply simulate (s := initial (compile P) w)
  · exact (start_code _).symm
  · intro i j
    change (if i = 0 ∧ (0:ℤ)+↑j ≥ 0 then
        match w[((0:ℤ)+↑j).toNat]? with | none => 0 | some false => 1 | some true => 2
      else 0) = letter ((input t w i)[j]?)
    by_cases hi : i = 0
    · simp [hi, input]
      cases w[j]? with
      | none => rfl
      | some b => cases b <;> rfl
    · simp [hi, input, letter]

theorem fp_of_program {Q : Type} [Fintype Q] {t : ℕ} (P : Program Q t) (B k : ℕ)
    (f : Word → Word) (h : ∀ w, run P (polyBound B k w.length) P.start (input t w) [] = some (f w)) :
    FP f := by
  refine ⟨compile P, 2*B, k, fun w => ?_⟩
  simpa only [polyBound, Nat.mul_assoc] using (compile_det P (polyBound B k w.length) w).trans (h w)

end AtlasBitStacks

namespace AtlasBitStacks
open Atlas500.B

private def pack {p q : ℕ} {α : Type} (a : Fin (p+1) → α) (b : Fin (q+1) → α) (c : α) :
    Fin ((p+1)+(q+1)+1) → α := Fin.append (Fin.append a b) (fun _ => c)

private def lhs {p q : ℕ} {α : Type} (x : Fin ((p+1)+(q+1)+1) → α) (i : Fin (p+1)) :=
  x (Fin.castAdd 1 (Fin.castAdd (q+1) i))
private def rhs {p q : ℕ} {α : Type} (x : Fin ((p+1)+(q+1)+1) → α) (i : Fin (q+1)) :=
  x (Fin.castAdd 1 (Fin.natAdd (p+1) i))
private def buf {p q : ℕ} {α : Type} (x : Fin ((p+1)+(q+1)+1) → α) :=
  x (Fin.natAdd ((p+1)+(q+1)) 0)

private theorem observe {p q : ℕ} {α β : Type} (a : Fin (p+1) → α) (b : Fin (q+1) → α) (c : α)
    (f : α → β) : (fun i => f (pack a b c i)) = pack (fun i => f (a i)) (fun i => f (b i)) (f c) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun h => ?_) (fun h => ?_) j <;> simp [pack]
  · simp [pack]

private theorem effect {p q : ℕ} (a : Bank p) (b : Bank q) (c : Word)
    (u : Fin (p+1) → Edit) (v : Fin (q+1) → Edit) (e : Edit) :
    (fun i => (pack u v e i).apply (pack a b c i)) =
    pack (fun i => (u i).apply (a i)) (fun i => (v i).apply (b i)) (e.apply c) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun h => ?_) (fun h => ?_) j <;> simp [pack]
  · simp [pack]

private theorem keep (w : Word) : Edit.keep.apply w = w := rfl
private theorem pop (b : Bool) (w : Word) : Edit.pop.apply (b::w) = w := rfl

private abbrev Phase' (A B : Type) := A ⊕ (Unit ⊕ B)

private def emitToStack : Option Bool → Edit
  | none => .keep
  | some v => .push v

private def joinPrograms {A B : Type} {p q : ℕ} (P : Program A p) (Q : Program B q) :
    Program (Phase' A B) (p+1+(q+1)) where
  start := .inl P.start
  table pc top :=
    match pc with
    | .inl a =>
      match P.table a (lhs top) with
      | none => some (.inr (.inl ()), pack (p := p) (q := q) (fun _ => .keep) (fun _ => .keep) .keep, none)
      | some (a',ed,o) => some (.inl a', pack ed (fun _ => .keep) (emitToStack o), none)
    | .inr (.inl _) =>
      match buf top with
      | none => some (.inr (.inr Q.start), pack (p := p) (q := q) (fun _ => .keep) (fun _ => .keep) .keep, none)
      | some v => some (.inr (.inl ()), pack (p := p) (q := q) (fun _ => .keep)
        (fun i => if i = 0 then .push v else .keep) .pop, none)
    | .inr (.inr b) =>
      match Q.table b (rhs top) with
      | none => none
      | some (b',ed,o) => some (.inr (.inr b'), pack (fun _ => .keep) ed .keep, o)

private theorem lpack {p q : ℕ} {α : Type} (a : Fin (p+1) → α) (b : Fin (q+1) → α) (c : α) :
    lhs (pack a b c) = a := by funext i; simp [lhs,pack]

private theorem rpack {p q : ℕ} {α : Type} (a : Fin (p+1) → α) (b : Fin (q+1) → α) (c : α) :
    rhs (pack a b c) = b := by funext i; simp [rhs,pack]

private theorem bpack {p q : ℕ} {α : Type} (a : Fin (p+1) → α) (b : Fin (q+1) → α) (c : α) :
    buf (pack a b c) = c := by simp [buf,pack]

private theorem right_run {A B : Type} {p q : ℕ} (P : Program A p) (Q : Program B q)
    (fuel : ℕ) (current : B) (a : Bank p) (b : Bank q) (rev : Word) :
    run (joinPrograms P Q) fuel (.inr (.inr current)) (pack a b []) rev = run Q fuel current b rev := by
  induction fuel generalizing current b rev with
  | zero => rfl
  | succ fuel ih =>
    simp only [run]
    rw [observe a b [] (fun w : Word => w[0]?)]
    simp only [joinPrograms, rpack]
    cases h : Q.table current (fun i => (b i)[0]?) with
    | none => rfl
    | some instr =>
      obtain ⟨b',ed,out⟩ := instr
      simp only [effect (p := p) (q := q), keep]
      exact ih _ _ _

private theorem transfer {A B : Type} {p q : ℕ} (P : Program A p) (Q : Program B q)
    (fuel : ℕ) (a : Bank p) (w stash : Word) :
    run (joinPrograms P Q) (fuel+1+stash.length) (.inr (.inl ())) (pack a (input q w) stash) [] =
      run Q fuel Q.start (input q (stash.reverse ++ w)) [] := by
  induction stash generalizing w with
  | nil =>
    simp only [List.length_nil,Nat.add_zero,run,observe a (input q w) [] (fun w : Word => w[0]?),
      joinPrograms,bpack,List.getElem?_nil,effect (p := p) (q := q),keep,Option.toList_none,List.nil_append,List.reverse_nil]
    exact right_run P Q _ _ _ _ _
  | cons b stash ih =>
    rw [List.length_cons, ← Nat.add_assoc (fuel+1) stash.length 1,run,observe _ _ _ (fun w : Word => w[0]?)]
    simp only [joinPrograms,bpack,List.getElem?_cons_zero,effect (p := p) (q := q),keep,pop,Option.toList_none,List.nil_append]
    have hb : (fun i : Fin (q+1) => (if i = 0 then Edit.push b else .keep).apply (input q w i)) =
        input q (b::w) := by funext i; by_cases h : i = 0 <;> simp [input,h,Edit.apply]
    rw [hb]
    change run (joinPrograms P Q) _ (.inr (.inl ())) (pack a (input q (b::w)) stash) [] = _
    simpa [List.reverse_cons, List.append_assoc] using ih (b::w)

private theorem run_more {A : Type} {p : ℕ} (P : Program A p) (f g : ℕ) (hfg : f ≤ g)
    (a : A) (st : Bank p) (rev ans : Word) (h : run P f a st rev = some ans) :
    run P g a st rev = some ans := by
  induction f generalizing g a st rev with
  | zero => simp [run] at h
  | succ f ih =>
    cases g with
    | zero => omega
    | succ g =>
      simp only [run] at h ⊢
      split at h
      · exact h
      · exact ih g (by omega) _ _ _ h

private theorem left_run {A B : Type} {p q : ℕ} (P : Program A p) (Q : Program B q)
    (fuel : ℕ) (qt : ℕ) (a : A) (st : Bank p) (rev y ans : Word)
    (hP : run P fuel a st rev = some y)
    (hQ : run Q qt Q.start (input q y) [] = some ans) :
    run (joinPrograms P Q) (qt+1+y.length+fuel) (.inl a) (pack st (input q []) rev) [] = some ans := by
  induction fuel generalizing a st rev with
  | zero => simp [run] at hP
  | succ fuel ih =>
    rw [← Nat.add_assoc (qt+1+y.length) fuel 1,run,observe _ _ _ (fun w : Word => w[0]?)]
    simp only [joinPrograms,lpack]
    rw [run] at hP
    cases ht : P.table a (fun i => (st i)[0]?) with
    | none =>
      simp only [ht,Option.some.injEq] at hP
      subst y
      simp only [effect (p := p) (q := q),keep, Option.toList_none,List.nil_append]
      apply run_more (f := qt+1+rev.length) (hfg := by simp)
      exact (transfer P Q qt st [] rev).trans (by simpa using hQ)
    | some instr =>
      obtain ⟨a',ed,out⟩ := instr
      simp only [ht] at hP
      simp only [effect (p := p) (q := q),keep, Option.toList_none,List.nil_append]
      have ho : (emitToStack out).apply rev = out.toList ++ rev := by cases out <;> rfl
      rw [ho]
      exact ih _ _ _ hP

private theorem run_length {A : Type} {p : ℕ} (P : Program A p) (fuel : ℕ) (q : A) (st : Bank p)
    (rev y : Word) (h : run P fuel q st rev = some y) : y.length ≤ rev.length + fuel := by
  induction fuel generalizing q st rev with
  | zero => simp [run] at h
  | succ fuel ih =>
    rw [run] at h
    split at h
    · simp only [Option.some.injEq] at h; subst y; simp
    · rename_i next cmd out ht
      have h' := ih _ _ _ h
      cases out <;> simp_all <;> omega

private theorem initial_packed (p q : ℕ) (w : Word) :
    input (p+1+(q+1)) w = pack (input p w) (input q []) [] := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun h => ?_) (fun h => ?_) j
    · have he : Fin.castAdd 1 (Fin.castAdd (q+1) h) = 0 ↔ h = 0 := by
        simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_zero]
      simp [pack, input, he]
    · simp [pack,input]; intro hbad; have := congrArg Fin.val hbad; simp at this
  · simp [pack,input]; intro hbad; have := congrArg Fin.val hbad; simp at this

theorem fp_after_stack_formatter {B : Type} [Fintype B] {q : ℕ} (Q : Program B q)
    (f g : Word → Word) (hf : StackFP f) (C d : ℕ)
    (hg : ∀ y, run Q (polyBound C d y.length) Q.start (input q y) [] = some (g y)) :
    FP (fun w => g (f w)) := by
  obtain ⟨n,p,D,k,P,hP⟩ := hf
  apply fp_of_program (joinPrograms P Q) (C*(D+1)^d+1+2*D) (k*d+k)
  intro w
  let X := w.length+1
  let cost := D*X^k
  have hlen : (f w).length ≤ cost := by simpa [cost,X,polyBound] using run_length P _ _ _ _ _ (hP w)
  have h1 : 1 ≤ X^k := Nat.one_le_pow _ _ (by dsimp [X]; omega)
  have hbound : (f w).length+1 ≤ (D+1)*X^k := by dsimp [cost] at hlen; rw [Nat.add_mul]; omega
  have h := left_run P Q _ _ _ _ _ _ _ (hP w) (hg (f w))
  rw [initial_packed]
  apply run_more _ _ _ _ _ _ _ _ h
  change C*((f w).length+1)^d + 1 + (f w).length + cost ≤ (C*(D+1)^d+1+2*D)*X^(k*d+k)
  have hd : 1 ≤ X^(k*d) := Nat.one_le_pow _ _ (by dsimp [X]; omega)
  have h2 := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hbound d)
  rw [mul_pow, ← pow_mul] at h2
  rw [pow_add]
  dsimp [cost] at *
  nlinarith [Nat.mul_le_mul_left (C*(D+1)^d*X^(k*d)) h1,
    Nat.mul_le_mul_left (D*X^k) hd, Nat.mul_le_mul_left (X^(k*d)) h1]

end AtlasBitStacks

namespace TCS7167BitEvaluator
open Atlas500.B TCS7167PackedSubsetSum

/-- Add two little-endian rows. Discard the outgoing carry at the fixed
width. The published encoding always supplies rows of equal length. -/
def addRow : Word → Word → Bool → Word
  | a :: as, b :: bs, c =>
    (a ^^ b ^^ c) :: addRow as bs ((a && b) || ((a ^^ b) && c))
  | _, _, _ => []

def number : Word → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * number bs

theorem length_add (a b : Word) (c : Bool) (h : a.length = b.length) :
    (addRow a b c).length = a.length := by
  induction a generalizing b c with
  | nil => simp [addRow]
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys => simp only [addRow, List.length_cons]; rw [ih _ _ (by simpa using h)]

private theorem carry_identity (a b c : Bool) :
    (a ^^ b ^^ c).toNat + 2 * ((a && b) || ((a ^^ b) && c)).toNat =
      a.toNat + b.toNat + c.toNat := by
  cases a <;> cases b <;> cases c <;> rfl

/-- The truncated carry is the only discrepancy from ordinary addition. -/
theorem add_exact (a b : Word) (c : Bool) (h : a.length = b.length) :
    ∃ overflow : Bool, number (addRow a b c) + 2^a.length * overflow.toNat =
      number a + number b + c.toNat := by
  induction a generalizing b c with
  | nil => cases b <;> simp_all [number, addRow]
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      obtain ⟨e, he⟩ := ih ys ((x && y) || ((x ^^ y) && c)) (by simpa using h)
      refine ⟨e, ?_⟩
      simp only [number, addRow, List.length_cons, pow_succ]
      nlinarith [carry_identity x y c]

/-- Consume the selector and weights streams. The accumulator keeps the
same width and each selected row triggers one carry pass. -/
def process (m : ℕ) : Word → Word → Word → Word
  | [], _, acc => acc
  | selected :: xs, rows, acc =>
    process m xs (rows.drop m)
      (if selected then addRow (rows.take m) acc false else acc)

def payload (w : Word) : Word :=
  let k := level w.length
  let n := items k
  let m := width k
  let rows := (w.drop n).take (n*m)
  rows ++ process m (w.take n) rows (List.replicate m false)

private theorem sum_digits {m : ℕ} (x : Cube m) :
    number (List.ofFn x) = ∑ j : Fin m, (x j).toNat * 2^j.val := by
  induction m with
  | zero => simp [number]
  | succ m ih =>
    rw [List.ofFn_succ, number, Fin.sum_univ_succ, ih, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, Nat.mul_one, Fin.val_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]; ring

private theorem fin_to_residue {q : ℕ} [NeZero q] (t : Fin q) :
    (ZMod.finEquiv q t) = ((t.val : ℕ) : ZMod q) := by
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q =>
    apply Fin.ext
    change t.val = t.val % (q+1)
    exact (Nat.mod_eq_of_lt t.isLt).symm

private theorem residueBits_number (k : ℕ) (x : Cube (width k)) :
    residueBits k x = ((number (List.ofFn x) : ℕ) : Residue k) := by
  rw [sum_digits]
  change ZMod.finEquiv _ (finFunctionFinEquiv (fun j => finTwoEquiv.symm (x j))) = _
  rw [fin_to_residue, finFunctionFinEquiv_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  cases hx : x j <;> rfl

private theorem zero_number (m : ℕ) : number (List.replicate m false) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, number, ih]

private theorem add_mod {m : ℕ} {u v : Word} (hu : u.length = m) (hv : v.length = m) :
    (number (addRow u v false) : ZMod (2^m)) = (number u : ZMod (2^m)) + number v := by
  obtain ⟨carry, hc⟩ := add_exact u v false (hu.trans hv.symm)
  simp only [hu, Bool.toNat_false, Nat.add_zero] at hc
  have h := congrArg (fun a : ℕ => (a : ZMod (2^m))) hc
  simpa [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self] using h

private theorem process_spec {m n : ℕ} (xs : Cube n) (rows : Fin n → Cube m)
    (acc : Word) (ha : acc.length = m) :
    let result := process m (List.ofFn xs) (List.ofFn (fun i => List.ofFn (rows i))).flatten acc
    result.length = m ∧ (number result : ZMod (2^m)) = number acc +
      ∑ i, (if xs i then (number (List.ofFn (rows i)) : ZMod (2^m)) else 0) := by
  induction n generalizing acc with
  | zero => simpa [process] using ha
  | succ n ih =>
    simp only [List.ofFn_succ (f := xs), List.ofFn_succ (f := fun i => List.ofFn (rows i)),
      List.flatten_cons, process, Fin.sum_univ_succ]
    have takeRow (v : Word) : (List.ofFn (rows 0) ++ v).take m = List.ofFn (rows 0) :=
      List.take_left' List.length_ofFn
    have dropRow (v : Word) : (List.ofFn (rows 0) ++ v).drop m = v :=
      List.drop_left' List.length_ofFn
    simp only [takeRow, dropRow]
    split
    · rename_i h
      obtain ⟨hlen,hval⟩ := ih (fun i => xs i.succ) (fun i => rows i.succ)
        (addRow (List.ofFn (rows 0)) acc false) (by rw [length_add]; all_goals simp [ha])
      refine ⟨hlen, ?_⟩
      rw [hval, add_mod List.length_ofFn ha]
      ac_rfl
    · rename_i h
      simpa [h] using ih (fun i => xs i.succ) (fun i => rows i.succ) acc ha

private theorem encode_sum (k : ℕ) (r : Residue k) (bs : Word)
    (hl : bs.length = width k) (hv : (number bs : Residue k) = r) :
    List.ofFn ((residueBits k).symm r) = bs := by
  obtain ⟨x,hx⟩ : ∃ x : Cube (width k), List.ofFn x = bs :=
    ⟨fun i => bs.get (Fin.cast hl.symm i), by
      apply List.ext_getElem (by simpa using hl.symm)
      intro i h _
      simp⟩
  rw [← hx] at hv ⊢
  rw [← residueBits_number] at hv
  rw [← hv, Equiv.symm_apply_apply]

private theorem public_output (k : ℕ) (a : Weights k) (r : Residue k) :
    List.ofFn ((publicBits k).symm (a,r)) =
    List.ofFn ((weightBits k).symm a) ++ List.ofFn ((residueBits k).symm r) := by
  let u := (publicBits k).symm (a,r)
  have h := (publicBits k).apply_symm_apply (a,r)
  have ha := congrArg (fun v => (weightBits k).symm v.1) h
  have hr := congrArg (fun v => (residueBits k).symm v.2) h
  change (weightBits k).symm (weightBits k _) = _ at ha
  change (residueBits k).symm (residueBits k _) = _ at hr
  rw [Equiv.symm_apply_apply] at ha hr
  rw [← ha, ← hr, List.ofFn_add]
  rfl

private theorem row_values (k : ℕ) (raw : Cube (items k * width k)) :
    let rows := fun (i : Fin (items k)) (j : Fin (width k)) =>
      raw (finProdFinEquiv (i,j))
    List.ofFn raw = (List.ofFn fun i => List.ofFn (rows i)).flatten ∧
      ∀ i, weightBits k raw i = (number (List.ofFn (rows i)) : Residue k) := by
  intro rows
  constructor
  · rw [List.ofFn_mul]
    congr 1
    congr 1
    funext i
    congr 1
    funext j
    apply congrArg raw
    apply Fin.ext
    change i.val * width k + j.val = j.val + width k * i.val
    ring
  · intro i
    exact residueBits_number k (rows i)

private theorem fields (w : Word) :
    let k := level w.length
    let ax := (layout w.length w.get).1
    w.take (items k) = List.ofFn ax.2 ∧
    (w.drop (items k)).take (items k * width k) = List.ofFn ((weightBits k).symm ax.1) := by
  intro k ax
  have fit : budget k ≤ w.length :=
    Nat.findGreatest_spec (P := fun j => budget j ≤ w.length) (Nat.zero_le _) (by simp [budget, items,width])
  change items k + items k * width k ≤ w.length at fit
  constructor
  · apply List.ext_getElem (by simp only [List.length_take, List.length_ofFn]; dsimp [k] at *; omega)
    intro i h _
    simp only [List.getElem_take, List.getElem_ofFn]
    rfl
  · apply List.ext_getElem (by simp only [List.length_take, List.length_drop, List.length_ofFn]; dsimp [k] at *; omega)
    intro i h _
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    change _ = ((weightBits k).symm (weightBits k _) _) 
    rw [Equiv.symm_apply_apply]
    rfl

/-- The exact published word function, including all padding and zero-width
cases, is computed by the selector-controlled bit-serial evaluator. -/
theorem candidate_eq (w : Word) :
    candidate w = List.replicate w.length true ++ false :: payload w := by
  let k := level w.length
  let ax := (layout w.length w.get).1
  let raw := (weightBits k).symm ax.1
  let rows := fun (i : Fin (items k)) (j : Fin (width k)) => raw (finProdFinEquiv (i,j))
  obtain ⟨hsel, hraw⟩ := fields w
  change w.take (items k) = List.ofFn ax.2 at hsel
  change (w.drop (items k)).take (items k * width k) = List.ofFn raw at hraw
  let result := process (width k) (List.ofFn ax.2) (List.ofFn raw) (List.replicate (width k) false)
  obtain ⟨flatten, vals⟩ := row_values k raw
  have spec := process_spec ax.2 rows (List.replicate (width k) false) (by simp)
  change _ = (List.ofFn fun i => List.ofFn (rows i)).flatten at flatten
  rw [← flatten] at spec
  obtain ⟨hlen, hval⟩ := spec
  have vs (i : Fin (items k)) : ax.1 i = (number (List.ofFn (rows i)) : Residue k) := by
    simpa only [raw, Equiv.apply_symm_apply] using vals i
  have hv : (number result : Residue k) = value ax.1 ax.2 := by
    simpa only [value, vs, zero_number, Nat.cast_zero, zero_add] using hval
  change List.replicate w.length true ++ false :: List.ofFn ((publicBits k).symm (ax.1, value ax.1 ax.2)) = _
  rw [public_output, encode_sum k _ result hlen hv]
  unfold payload
  change _ = List.replicate w.length true ++ false ::
    ((w.drop (items k)).take (items k * width k) ++ process (width k) (w.take (items k))
      ((w.drop (items k)).take (items k * width k)) (List.replicate (width k) false))
  rw [hsel, hraw]

end TCS7167BitEvaluator

namespace TCS7167RowMachine
open Atlas500.B AtlasBitStacks TCS7167BitEvaluator

/-- Header is one true bit per accumulator cell, then false. Each row
starts with its selector, followed by (true, digit) pairs and a false stop. -/
inductive PC where
  | header | start | flag (selected carry : Bool) | digit (selected carry : Bool)
  | rewind | flush
  deriving DecidableEq, Fintype

private def ops (input acc tmp : Edit) (i : Fin 3) : Edit :=
  if i = 0 then input else if i = 1 then acc else tmp

private def bank (input acc tmp : Word) (i : Fin 3) : Word :=
  if i = 0 then input else if i = 1 then acc else tmp

def program : Program PC 2 where
  start := .header
  table q top :=
    match q with
    | .header => match top 0 with
      | none => none
      | some true => some (.header, ops .pop (.push false) .keep, none)
      | some false => some (.start, ops .pop .keep .keep, none)
    | .start => match top 0 with
      | none => some (.flush, ops .keep .keep .keep, none)
      | some s => some (.flag s false, ops .pop .keep .keep, none)
    | .flag s c => match top 0 with
      | none => none
      | some false => some (.rewind, ops .pop .keep .keep, none)
      | some true => some (.digit s c, ops .pop .keep .keep, none)
    | .digit s c => match top 0 with
      | none => none
      | some b =>
        let a := (top 1).getD false
        let v := if s then b ^^ a ^^ c else a
        let nextCarry := s && ((b && a) || ((b ^^ a) && c))
        some (.flag s nextCarry, ops .pop .pop (.push v), some b)
    | .rewind => match top 2 with
      | none => some (.start, ops .keep .keep .keep, none)
      | some b => some (.rewind, ops .keep (.push b) .pop, none)
    | .flush => match top 1 with
      | none => none
      | some b => some (.flush, ops .keep .pop .keep, some b)

/-- A polynomial clock on all words, including malformed packets. -/
private def rank : PC → ℕ
  | .rewind => 2
  | .start => 1
  | _ => 0

private def measure (q : PC) (st : Bank 2) :=
  6*(st 0).length + (st 1).length + 2*(st 2).length + rank q

private theorem decrease {q q' : PC} {st : Bank 2} {edits out}
    (h : program.table q (fun i => (st i)[0]?) = some (q',edits,out)) :
    measure q' (fun i => (edits i).apply (st i)) < measure q st := by
  cases h0 : st 0 <;> cases h1 : st 1 <;> cases h2 : st 2 <;> cases q <;>
    simp [program, h0, h1, h2] at h <;>
    (repeat' split at h)
  all_goals try simp only [Option.some.injEq, Prod.mk.injEq] at h
  all_goals obtain ⟨rfl,rfl,rfl⟩ := h
  all_goals simp [ops, measure, Edit.apply, rank, h0, h1, h2] <;> omega

private theorem run_mono {Q : Type} {t : ℕ} (P : Program Q t) (f g : ℕ)
    (hfg : f ≤ g) (q : Q) (st : Bank t) (rev ans : Word)
    (h : run P f q st rev = some ans) : run P g q st rev = some ans := by
  induction f generalizing g q st rev with
  | zero => simp [run] at h
  | succ f ih =>
    cases g with
    | zero => omega
    | succ g =>
      simp only [run] at h ⊢
      split at h
      · exact h
      · exact ih g (by omega) _ _ _ h

private theorem halts (fuel : ℕ) (q : PC) (st : Bank 2) (rev : Word)
    (enough : measure q st < fuel) : ∃ ans, run program fuel q st rev = some ans := by
  induction fuel generalizing q st rev with
  | zero => omega
  | succ fuel ih =>
    rw [run]
    cases he : program.table q (fun i => (st i)[0]?) with
    | none => exact ⟨_,rfl⟩
    | some inst =>
      obtain ⟨next,edits,out⟩ := inst
      exact ih _ _ _ (by have := decrease he; omega)

private def eval (q : PC) (st : Bank 2) (rev : Word) : Word :=
  (run program (measure q st+1) q st rev).getD []

private theorem eval_at (f : ℕ) (q : PC) (st : Bank 2) (rev : Word)
    (hf : measure q st < f) : run program f q st rev = some (eval q st rev) := by
  obtain ⟨ans,ha⟩ := halts (measure q st+1) q st rev (by omega)
  simpa [eval,ha] using run_mono program _ f (by omega) _ _ _ _ ha

private theorem eval_step {q q' : PC} {st : Bank 2} {edits out} (rev : Word)
    (h : program.table q (fun i => (st i)[0]?) = some (q',edits,out)) :
    eval q st rev = eval q' (fun i => (edits i).apply (st i)) (out.toList ++ rev) := by
  conv_lhs => unfold eval
  simp only [run, h]
  rw [eval_at _ _ _ _ (decrease h)]
  rfl

private theorem eval_halt {q : PC} {st : Bank 2} (rev : Word)
    (h : program.table q (fun i => (st i)[0]?) = none) : eval q st rev = rev.reverse := by
  simp [eval, run, h]

def transduce (w : Word) := eval .header (input 2 w) []

theorem transduce_clock (w : Word) : run program (polyBound 6 1 w.length) program.start (input 2 w) [] = some (transduce w) := by
  exact eval_at _ _ _ _ (by simp [measure, rank, program, input, polyBound])

theorem transduce_fp : FP transduce := fp_of_program program 6 1 transduce transduce_clock

private theorem bank_step (q q' : PC) (x a b rev : Word) (u v z : Edit) (o : Option Bool)
    (h : program.table q (fun i => (bank x a b i)[0]?) = some (q',ops u v z,o)) :
    eval q (bank x a b) rev = eval q' (bank (u.apply x) (v.apply a) (z.apply b)) (o.toList ++ rev) := by
  rw [eval_step rev h]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem header_ok (m : ℕ) (tail acc rev : Word) :
    eval .header (bank (List.replicate m true ++ false :: tail) acc []) rev =
    eval .start (bank tail (List.replicate m false ++ acc) []) rev := by
  induction m generalizing acc with
  | zero =>
    exact bank_step .header .start _ _ _ _ .pop .keep .keep none rfl
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append]
    refine (bank_step .header .header _ _ _ _ .pop (.push false) .keep none rfl).trans ?_
    simpa [Edit.apply, List.replicate_succ' (n := m), List.append_assoc] using ih (false::acc)

private theorem rewind_ok (x acc tmp rev : Word) :
    eval .rewind (bank x acc tmp) rev = eval .start (bank x (tmp.reverse ++ acc) []) rev := by
  induction tmp generalizing acc with
  | nil => exact bank_step .rewind .start _ _ _ _ .keep .keep .keep none rfl
  | cons b tmp ih =>
    refine (bank_step .rewind .rewind _ _ _ _ .keep (.push b) .pop none rfl).trans ?_
    simpa [Edit.apply, List.reverse_cons, List.append_assoc] using ih (b::acc)

private theorem flush_ok (acc rev : Word) :
    eval .flush (bank [] acc []) rev = rev.reverse ++ acc := by
  induction acc generalizing rev with
  | nil => simpa using eval_halt (q := .flush) (st := bank [] [] []) rev rfl
  | cons b tail ih =>
    refine (bank_step .flush .flush _ _ _ _ .keep .pop .keep (some b) rfl).trans ?_
    simpa [Edit.apply, List.reverse_cons, List.append_assoc] using ih (b::rev)

private theorem digits_ok (s c : Bool) (row acc rest tmp rev : Word) (hl : row.length = acc.length) :
    eval (.flag s c) (bank (digits row ++ rest) acc tmp) rev =
    eval .start (bank rest (tmp.reverse ++ (if s then addRow row acc c else acc)) [])
      (row.reverse ++ rev) := by
  induction row generalizing c acc tmp rev with
  | nil =>
    cases acc with
    | nil =>
      refine (bank_step (.flag s c) .rewind _ _ _ _ .pop .keep .keep none rfl).trans ?_
      simpa [Edit.apply, digits, addRow] using rewind_ok rest [] tmp rev
    | cons => simp at hl
  | cons b row ih =>
    cases acc with
    | nil => simp at hl
    | cons a acc =>
      let new := if s then b ^^ a ^^ c else a
      let carry := s && ((b && a) || ((b ^^ a) && c))
      refine (bank_step (.flag s c) (.digit s c) _ _ _ _ .pop .keep .keep none rfl).trans ?_
      refine (bank_step (.digit s c) (.flag s carry) _ _ _ _ .pop .pop (.push new) (some b) rfl).trans ?_
      have step := ih carry acc (new::tmp) (b::rev) (by simpa using hl)
      cases s <;> simpa [Edit.apply, digits, new, carry, addRow, List.reverse_cons, List.append_assoc] using step

def foldRows : List (Bool × Word) → Word → Word
  | [], acc => acc
  | (s,row)::xs, acc => foldRows xs (if s then addRow row acc false else acc)

private theorem rows_ok (m : ℕ) (rows : List (Bool × Word)) (acc rev : Word)
    (ha : acc.length = m) (hrows : ∀ p ∈ rows, p.2.length = m) :
    eval .start (bank (packets rows) acc []) rev =
    rev.reverse ++ (rows.map Prod.snd).flatten ++ foldRows rows acc := by
  induction rows generalizing acc rev with
  | nil =>
    refine (bank_step .start .flush _ _ _ _ .keep .keep .keep none rfl).trans ?_
    simpa [Edit.apply, packets, foldRows] using flush_ok acc rev
  | cons pair rows ih =>
    obtain ⟨s,row⟩ := pair
    have hr : row.length = m := hrows _ List.mem_cons_self
    have hl : (if s then addRow row acc false else acc).length = m := by
      split
      · exact (by rw [TCS7167BitEvaluator.length_add row acc false (hr.trans ha.symm), hr])
      · exact ha
    refine (bank_step .start (.flag s false) _ _ _ _ .pop .keep .keep none rfl).trans ?_
    rw [show Edit.pop.apply (packets ((s,row)::rows)) = digits row ++ packets rows by rfl]
    simp only [Edit.apply, Option.toList_none, List.nil_append]
    rw [digits_ok _ _ _ _ _ _ _ (hr.trans ha.symm)]
    simpa [foldRows, List.reverse_append, List.append_assoc] using
      ih _ (row.reverse ++ rev) hl (fun p hp => hrows p (List.mem_cons_of_mem _ hp))

theorem transduce_encode (m : ℕ) (rows : List (Bool × Word))
    (hw : ∀ p ∈ rows, p.2.length = m) :
    transduce (encode m rows) = (rows.map Prod.snd).flatten ++ foldRows rows (List.replicate m false) := by
  have hb (w : Word) : input 2 w = bank w [] [] := by funext i; fin_cases i <;> rfl
  unfold transduce encode
  rw [hb, header_ok]
  simpa using rows_ok m rows (List.replicate m false) [] (by simp) hw

end TCS7167RowMachine

namespace TCS7167Packing
open Atlas500.B AtlasBitStacks TCS7167BitEvaluator TCS7167RowMachine TCS7167PackedSubsetSum

private theorem wellFormed (m : ℕ) (xs data : Word) (h : data.length = xs.length*m) :
    (∀ p ∈ pairRows m xs data, p.2.length = m) ∧
    ((pairRows m xs data).map Prod.snd).flatten = data := by
  induction xs generalizing data with
  | nil => simpa [pairRows] using (List.length_eq_zero_iff.mp (by simpa using h : data.length = 0)).symm
  | cons b xs ih =>
    simp only [List.length_cons,Nat.succ_mul] at h
    have ht : (data.drop m).length = xs.length*m := by simp [h]
    obtain ⟨hw,hf⟩ := ih _ ht
    constructor
    · intro p hp
      rcases List.mem_cons.mp hp with he | he
      · subst p; simp [h]
      · exact hw p he
    · simp [pairRows, hf]

private theorem folded (m : ℕ) (xs data acc : Word) :
    foldRows (pairRows m xs data) acc = process m xs data acc := by
  induction xs generalizing data acc with
  | nil => rfl
  | cons b xs ih => simp [pairRows,foldRows,process,ih]

private theorem formatFacts (w : Word) :
    let n := items (level w.length)
    let m := width (level w.length)
    ((w.drop n).take (n*m)).length = (w.take n).length*m := by
  intro n m
  have hf : budget (level w.length) ≤ w.length := Nat.findGreatest_spec
    (P := fun j => budget j ≤ w.length) (Nat.zero_le _) (by simp [budget,items,width])
  change n+n*m ≤ w.length at hf
  simp only [List.length_take, List.length_drop]
  rw [Nat.min_eq_left (by omega),Nat.min_eq_left (by omega)]

theorem payload_via_machine (w : Word) : transduce (formatInput w) = payload w := by
  have ⟨hw,hf⟩ := wellFormed _ _ _ (formatFacts w)
  unfold formatInput
  rw [transduce_encode _ _ hw, hf, folded]
  rfl

/-- The exact published evaluator follows from a polynomial-clock stack
implementation of the input formatter alone. -/
theorem candidate_fp_of_format (h : StackFP formatInput) : FP candidate := by
  have hp : FP payload := by
    have hh := fp_after_stack_formatter program formatInput transduce h 6 1 transduce_clock
    simpa only [payload_via_machine] using hh
  have he : candidate = fun w => List.replicate w.length true ++ false :: payload w := funext candidate_eq
  rw [he]
  exact AtlasLengthPrefix.fp_length_prefix _ hp

end TCS7167Packing

theorem solution : AtlasBitStacks.StackFP TCS7167Packing.formatInput → Atlas500.B.FP TCS7167PackedSubsetSum.candidate := TCS7167Packing.candidate_fp_of_format
