-- Prove2me | solution 1 for ssc_tm_framed_segment
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:05.073025+00:00
-- url     : https://prove2.me/submissions/5fdd1d81-be34-44ed-bdac-606ac6173af6

import Definitions.hex_a1.hex_8b.Def_SscTapeInterval
private def applyInstruction {q : ℕ} (s : Fin (q+1)) (action : Turing.TM0.Stmt Ssc.Symbol) (z : Ssc.Cfg q × ℤ) : Ssc.Cfg q × ℤ :=
  match action with
  | .write b => (⟨s,z.1.Tape.write b⟩,z.2)
  | .move .left => (⟨s,z.1.Tape.move .left⟩,z.2-1)
  | .move .right => (⟨s,z.1.Tape.move .right⟩,z.2+1)

private theorem stepKnown {q : ℕ} (M : Ssc.Machine q) (z : Ssc.Cfg q × ℤ) (s : Fin (q+1))
    (action : Turing.TM0.Stmt Ssc.Symbol) (known : M z.1.q z.1.Tape.head=some (s,action)) :
    Ssc.advance M z=some (applyInstruction s action z) := by
  rcases z with ⟨⟨k,T⟩,pos⟩
  change M k T.head=_ at known
  cases action with
  | move d => cases d <;> simp [Ssc.advance,Turing.TM0.step,Ssc.displacement,known,applyInstruction,Int.sub_eq_add_neg]
  | write b => simp [Ssc.advance,Turing.TM0.step,Ssc.displacement,known,applyInstruction]

private theorem cellAction {q : ℕ} (s : Fin (q+1)) (a : Turing.TM0.Stmt Ssc.Symbol) (z : Ssc.Cfg q × ℤ) (i : ℤ) :
    Ssc.cell (applyInstruction s a z) i = match a with
      | .move _ => Ssc.cell z i
      | .write b => if i=z.2 then b else Ssc.cell z i := by
  cases a with
  | write b => simp [Ssc.cell,applyInstruction,Turing.Tape.write_nth,sub_eq_zero]
  | move d =>
    cases d <;> simp only [Ssc.cell,applyInstruction,Turing.Tape.move_left_nth,Turing.Tape.move_right_nth] <;> congr 1 <;> omega

private theorem headEq {q : ℕ} {x w : Ssc.Cfg q × ℤ} {lo hi base : ℤ} (h : Ssc.SameInterval base lo hi x w)
    (loc : lo≤x.2 ∧ x.2≤hi) : w.1.Tape.head=x.1.Tape.head := by
  have eq := h.2.2 x.2 loc.1 loc.2
  simpa [Ssc.cell,h.2.1,Turing.Tape.nth_zero] using eq

private theorem actKeeps {q : ℕ} {x w : Ssc.Cfg q × ℤ} {lo hi base : ℤ} (h : Ssc.SameInterval base lo hi x w)
    (s : Fin (q+1)) (a : Turing.TM0.Stmt Ssc.Symbol) : Ssc.SameInterval base lo hi (applyInstruction s a x) (applyInstruction s a w) := by
  refine ⟨?_,?_,?_⟩
  · cases a with
    | write _ => rfl
    | move d => cases d <;> rfl
  · have pos := h.2.1
    cases a with
    | write _ => exact pos
    | move d => cases d <;> dsimp [applyInstruction] <;> omega
  · intro i low high
    rw [cellAction,cellAction]
    cases a with
    | move _ => exact h.2.2 i low high
    | write b =>
      by_cases hit : i=x.2
      · simp [hit,h.2.1]
      · simpa [hit,h.2.1] using h.2.2 i low high

theorem solution {q t : ℕ} (M : Ssc.Machine q) {base lo hi : ℤ} {x y : Ssc.Cfg q × ℤ}
    (run : Ssc.Segment M lo hi x t y) (start : Ssc.Cfg q × ℤ) (agrees : Ssc.SameInterval base lo hi x start) :
    ∃ finish : Ssc.Cfg q × ℤ, Ssc.Segment M (lo+base) (hi+base) start t finish ∧
      Ssc.SameInterval base lo hi y finish ∧
      ∀ i : ℤ, (i < lo + base ∨ hi + base < i) → Ssc.cell finish i=Ssc.cell start i := by
  induction run generalizing start with
  | stop x bound =>
    exact ⟨start,.stop _ (by rw [agrees.2.1]; omega),agrees,fun _ _ => rfl⟩
  | @cons x y w t bound step tail ih =>
    cases action : M x.1.q x.1.Tape.head with
    | none =>
      simp [Ssc.advance,Turing.TM0.step,action] at step
    | some instr =>
      obtain ⟨s,a⟩ := instr
      have yEq := Option.some.inj ((stepKnown M x s a action).symm.trans step)
      subst y
      let next := applyInstruction s a start
      have agreeNext := actKeeps agrees s a
      have known : M start.1.q start.1.Tape.head=some (s,a) := by rw [agrees.1,headEq agrees bound,action]
      obtain ⟨finish,rest,eq,keep⟩ := ih next agreeNext
      refine ⟨finish,.cons (by rw [agrees.2.1]; omega) (stepKnown M start s a known) rest,eq,?_⟩
      intro i outside
      rw [keep i outside]
      unfold next
      rw [cellAction]
      cases a with
      | move _ => rfl
      | write b =>
        have miss : i≠start.2 := by rw [agrees.2.1]; omega
        exact if_neg miss
