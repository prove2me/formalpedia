-- Prove2me | solution 1 for ExactPatternStream.ImplementationProof.counted_public_pattern_outcomes
-- status  : ACCEPTED   (prove)
-- author  : @cecece
-- created : 2026-12-02T21:49:59.291207+00:00
-- url     : https://prove2.me/submissions/7441a677-327d-41cd-82ba-3efa60616490

import Definitions.hex_e0.hex_6e.Def_DynBrooks_Machine
import Definitions.hex_c2.hex_9e.Def_ExactPatternStream_Build
import Definitions.hex_98.hex_87.Def_ExactPatternStream_Candidates
import Definitions.hex_6e.hex_4c.Def_ExactPatternStream_Counters
import Definitions.hex_d9.hex_68.Def_ExactPatternStream_HashFamily
import Definitions.hex_b5.hex_ec.Def_ExactPatternStream_LinearMaps
import Definitions.hex_35.hex_14.Def_ExactPatternStream_Pad
import Definitions.hex_aa.hex_a9.Def_ExactPatternStream_ParseTree
import Definitions.hex_b1.hex_0e.Def_ExactPatternStream_SeededHash
import Definitions.hex_6f.hex_92.Def_ExactPatternStream_StreamRun
import Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation
import Definitions.hex_37.hex_0d.Def_ExactPatternStream_Strings
import Init.Data.BitVec.Lemmas
import Init.Data.List.Find
import Init.Data.List.Lemmas
import Init.Data.Nat.Bitwise.Lemmas
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.BitVec
import Mathlib.Data.FinEnum
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Option
import Mathlib.Data.List.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.PeriodicityLemma
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Logic.Function.Iterate
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.NumberTheory.Bertrand
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Std.Tactic
import Theorems.hex_1e.hex_79.Thm_ExactPatternStream_ImplementationProof_first_last_text_from_change
import Theorems.hex_02.hex_d0.Thm_ExactPatternStream_ImplementationProof_public_pattern_loop_layout
import Theorems.hex_d6.hex_81.Thm_ExactPatternStream_ImplementationProof_public_trained_first_read
import Theorems.hex_6e.hex_d2.Thm_ExactPatternStream_ImplementationProof_seeded_no_change_exit

/- Stage.Run -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

variable {w : ℕ} (Q : Program) (ω : ℕ → BitVec w)

@[simp] theorem run_zero (c : Config w) : run Q ω c 0 = c := rfl

theorem run_succ (c : Config w) (t : ℕ) :
    run Q ω c (t+1) = step Q ω (run Q ω c t) := Function.iterate_succ_apply' _ _ _

theorem run_add (c : Config w) (a b : ℕ) : run Q ω c (a+b) = run Q ω (run Q ω c a) b := by
  rw [Nat.add_comm, run, Function.iterate_add_apply]
  rfl

theorem step_of_completed {c : Config w} (h : IsCompleted Q c) : step Q ω c = c := by
  obtain ⟨⟨a, ha⟩, hin⟩ := h
  simp [step, ha, hin]

theorem run_of_completed {c : Config w} (h : IsCompleted Q c) (t : ℕ) : run Q ω c t = c := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run_succ, ih, step_of_completed Q ω h]

theorem completed_unique (c : Config w) {a b : ℕ}
    (ha : IsCompleted Q (run Q ω c a)) (hb : IsCompleted Q (run Q ω c b)) :
    run Q ω c a = run Q ω c b := by
  have h (u v : ℕ) (hu : IsCompleted Q (run Q ω c u)) (huv : u ≤ v) :
      run Q ω c v = run Q ω c u := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le huv
    rw [run_add, run_of_completed Q ω hu]
  rcases le_total a b with hab | hba
  · exact (h a b ha hab).symm
  · exact h b a hb hba

theorem complete_iff (c d : Config w) :
    complete Q ω c = some d ↔ IsCompleted Q d ∧ ∃ t, run Q ω c t = d := by
  classical
  unfold complete
  split
  · rename_i h
    constructor
    · intro he
      have hd := Option.some.inj he
      exact ⟨hd ▸ Nat.find_spec h, Nat.find h, hd⟩
    · rintro ⟨hd,t,ht⟩
      congr 1
      exact (completed_unique Q ω c (Nat.find_spec h) (ht ▸ hd)).trans ht
  · rename_i h
    constructor
    · intro hnone; contradiction
    · rintro ⟨hd,t,ht⟩
      exact (h ⟨t, ht ▸ hd⟩).elim

end ExactPatternStream.MachineProof
end

/- Stage.Assembler -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem Reach.trans {w : ℕ} {Q : Program} {ω : ℕ → BitVec w} {a b c : Config w}
    (h : Reach Q ω a b) (k : Reach Q ω b c) : Reach Q ω a c := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := k
  exact ⟨u+v, run_add Q ω a u v⟩

theorem Reach.complete {w : ℕ} {Q : Program} {ω : ℕ → BitVec w} {a b : Config w}
    (h : Reach Q ω a b) (hb : IsCompleted Q b) : DynBrooks.complete Q ω a = some b :=
  (complete_iff Q ω a b).2 ⟨hb,h⟩

end ExactPatternStream.MachineProof
end

/- Stage.ResourceBounds -/
section
namespace ExactPatternStream.MainProof
open ExactPatternStream

theorem ell_pos (n : ℕ) : 1 ≤ ell n := le_max_left _ _

theorem lt_pow_ell (n : ℕ) : n < 2^ell n := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) (n+1)
  exact h.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))

theorem words_fit_signed {n k cw : ℕ} (hn : 3≤ n) (hcw : k+2≤ cw) {a : ℕ}
    (ha : a ≤ max n (n^k)) : 2*a < 2^(cw*ell n) := by
  let u := 2^ell n
  have hnu : n< u := lt_pow_ell n
  have hu : 2< u := by omega
  have hmax : max n (n^k) ≤ u^(k+1) := by
    apply max_le
    · exact hnu.le.trans (Nat.le_self_pow (by omega) u)
    · exact (Nat.pow_le_pow_left hnu.le _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  calc
    2*a ≤ 2*u^(k+1) := Nat.mul_le_mul_left _ (ha.trans hmax)
    _ < u*u^(k+1) := Nat.mul_lt_mul_of_pos_right hu (Nat.pow_pos (by omega))
    _ = (2:ℕ)^((k+2)*ell n) := by rw [Nat.mul_comm (k+2), Nat.pow_mul, Nat.pow_succ' (m:=2^ell n) (n:=k+1)]
    _ ≤ 2^(cw*ell n) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hcw)

end ExactPatternStream.MainProof
end

/- Stage.StreamingTrigger -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream

private theorem lemma92StreamingTrigger_suffix_succ (u a : Label) (first : Bool) (S : List Label) (k : ℕ) :
    ActiveSuffix u first (S++[a]) (k+1) ↔ a=u ∧ ActiveSuffix u first S k := by
  have rep : List.replicate (k+1) u=List.replicate k u++[u] := List.replicate_succ'
  constructor
  · rintro ⟨U,he,hb⟩
    rw [rep,←List.append_assoc] at he
    have endp:=congrArg List.getLast? he
    have hu : a=u := by simpa using endp
    subst a
    exact ⟨rfl,U,List.append_cancel_right he,hb⟩
  · rintro ⟨rfl,U,he,hb⟩
    exact ⟨U,by rw [rep,←List.append_assoc,he],hb⟩

private theorem lemma92StreamingTrigger_eligible_succ (u a : Label) (c k : ℕ) (q : TriggerState c) (h : k < c) :
    eligible u (triggerRead u c q a) (k+1) ↔ a=u ∧ eligible u q k := by
  by_cases e : a=u
  · subst a
    change _ ↔ u=u ∧ _
    simp only [eligible,triggerRead,if_pos rfl,true_and]
    have hle : k+1 ≤ min (q.1.val+1) (c+1) ↔ k≤ q.1.val := by omega
    have hlt : k+1 < min (q.1.val+1) (c+1) ↔ k < q.1.val := by omega
    change (k+1 ≤ min (q.1.val+1) (c+1) ∧ (if k+1 < min (q.1.val+1) (c+1) then _ else _)=true) ↔ _
    by_cases small : k < q.1.val
    · simp [h,h.le,hle,small,hlt.mpr small]
    · simp [h,h.le,hle,small,mt hlt.mp small]
  · simp [eligible,triggerRead,e]

theorem trigger_suffix (u : Label) (c : ℕ) (first : Bool) (S : List Label) :
    ∀ k ≤ c, eligible u (S.foldl (triggerRead u c) (triggerStart c first)) k ↔ ActiveSuffix u first S k := by
  induction S using List.reverseRecOn with
  | nil =>
    intro k hk; cases k <;> simp [eligible,triggerStart,ActiveSuffix,boundary]
  | append_singleton S a ih =>
    intro k hk
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
    cases k with
    | zero =>
      have act : ActiveSuffix u first (S++[a]) 0 ↔ alphaOf a=true := by simp [ActiveSuffix,boundary]
      rw [act]
      by_cases e : a=u
      · subst a; simp [eligible,triggerRead]
      · simp [eligible,triggerRead,e]
    | succ k => rw [lemma92StreamingTrigger_eligible_succ _ _ _ _ _ (by omega),lemma92StreamingTrigger_suffix_succ,ih k (by omega)]

end ExactPatternStream.ImplementationProof
end

/- Stage.PackedCharge -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks MachineProof

theorem step_written_mono {w : ℕ} (Q : Program) (ω : ℕ → BitVec w) (c : Config w) :
    c.written ⊆ (step Q ω c).written := by
  cases h : Q[c.pc]? with
  | none => simp [step,h]
  | some I =>
    cases I <;> simp only [step,h,Config.assign]
    all_goals first | exact Finset.subset_insert _ _ | exact Finset.Subset.refl _ | split <;> simp [Config.assign]

theorem run_written_mono {w : ℕ} (Q : Program) (ω : ℕ → BitVec w) (c : Config w)
    {s t : ℕ} (h : s≤ t) : (run Q ω c s).written ⊆ (run Q ω c t).written := by
  induction t with
  | zero => have := Nat.eq_zero_of_le_zero h; subst s; rfl
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hh
    · exact Finset.Subset.refl _
    · rw [run_succ]; exact (ih (by omega)).trans (step_written_mono Q ω _)

end ExactPatternStream.PackedRAM
end

/- Stage.StraightLine -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem inline_append (pre Q next : Program) (i : ℕ) (hi : i< Q.length) :
    (pre++Q++next)[pre.length+i]?=Q[i]? := by
  rw [List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left hi]

end ExactPatternStream.MachineProof
end

/- Stage.RegisterCircuit -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem reg_circuit {w : ℕ} (Q : Program) (ω : ℕ→BitVec w) (s : List Assignment) (c : Config w)
    (code : ∀ i< s.length,Q[c.pc+i]?=(s[i]?.map Assignment.instr)) :
    let d:=run Q ω c s.length
    d.pc=c.pc+s.length ∧ d.mem=regEval s c.mem ∧ d.input=c.input ∧ d.output=c.output ∧
      d.coinPos=c.coinPos ∧ d.written=c.written∪regCells s := by
  induction s generalizing c with
  | nil => simp [run,regEval,regCells]
  | cons a xs ih =>
    have inst : Q[c.pc]?=some a.instr := by simpa using code 0 (by simp)
    let d:=c.assign a.dst (a.op.eval (c.mem a.left) (c.mem a.right))
    have one : step Q ω c=d := by
      obtain ⟨op,k,u,v⟩:=a
      cases op <;> simp [step,inst,Assignment.instr,RegOp.eval,d] at *
    have tail : ∀ i< xs.length,Q[d.pc+i]?=(xs[i]?.map Assignment.instr) := by
      intro i hi
      simpa [d,Config.assign,Nat.add_assoc,Nat.add_comm, Nat.add_left_comm] using code (i+1) (by simpa)
    have rest:=ih d tail
    dsimp only at rest ⊢
    rw [List.length_cons,show xs.length+1=1+xs.length by omega,run_add]
    rw [show run Q ω c 1=d from one]
    obtain ⟨pc,mem,inp,out,cur,wr⟩:=rest
    refine ⟨by rw [pc]; dsimp [d,Config.assign]; omega,mem,inp,out,cur,?_⟩
    rw [wr]
    simp [d,Config.assign,regCells,Finset.union_insert]

end ExactPatternStream.MachineProof
end

/- Stage.SeedVector -/
section
namespace ExactPatternStream.ImplementationProof
open MeasureTheory
open scoped ENNReal
namespace TapeDraw
variable {w : ℕ} {S : Type*} [Fintype S] [Inhabited S]

theorem ae_success (a : TapeDraw w S) : ∀ᵐ ω ∂DynBrooks.coinMeasure w, ω∈a.successes Set.univ := by
  let : IsProbabilityMeasure (DynBrooks.coinMeasure w) := by unfold DynBrooks.coinMeasure; infer_instance
  apply (mem_ae_iff_prob_eq_one (a.successes_law Set.univ).1).mpr
  rw [(a.successes_law Set.univ).2]
  simp [unifProb,Fintype.card_ne_zero]

end TapeDraw
end ExactPatternStream.ImplementationProof
end

/- Stage.PartialCompletion -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks MeasureTheory
open scoped ENNReal

private theorem lemma92PartialCompletion_step_output_prefix {w : ℕ} (Q : Program) (ω : ℕ → BitVec w) (c : Config w) :
    c.output <+: (step Q ω c).output := by
  cases hi : Q[c.pc]? with
  | none => simp [step,hi]
  | some I =>
    cases I <;> simp only [step,hi,Config.assign] <;>
      first | exact List.prefix_refl _ | exact ⟨_,rfl⟩ | split <;> simp [Config.assign]

private theorem lemma92PartialCompletion_complete_output_prefix {w : ℕ} (Q : Program) (ω : ℕ → BitVec w) (c d : Config w)
    (h : complete Q ω c=some d) : c.output <+: d.output := by
  obtain ⟨hd,t,rfl⟩ := (complete_iff Q ω c d).mp h
  clear h hd
  induction t with
  | zero => exact List.prefix_refl _
  | succ t ih => rw [run_succ]; exact ih.trans (lemma92PartialCompletion_step_output_prefix Q ω _)

theorem stream_output_prefix {w σ : ℕ} (Q : Program) (P T : List (Fin σ)) (ω : ℕ → BitVec w)
    {j l : ℕ} (hjl : j≤ l) {c d : Config w}
    (hc : streamState Q P T ω j=some c) (hd : streamState Q P T ω l=some d) :
    c.output <+: d.output := by
  induction l generalizing d with
  | zero => have := Nat.eq_zero_of_le_zero hjl; subst j; rw [hc] at hd; cases hd; rfl
  | succ l ih =>
    rcases Nat.eq_or_lt_of_le hjl with rfl | hj
    · rw [hc] at hd; cases hd; rfl
    · rw [streamState] at hd
      cases hpre : streamState Q P T ω l with
      | none => simp [hpre] at hd
      | some pre =>
        simp only [hpre,Option.bind_some] at hd
        exact (ih (by omega) hpre).trans (lemma92PartialCompletion_complete_output_prefix Q ω (feed pre [(streamWords P T).getD l 0]) d hd)

end ExactPatternStream.MachineProof
end

/- Stage.TriggerCircuit -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof

theorem eqWord_correct {w : ℕ} (x y : BitVec w) : eqWord x y=bitWord w (decide (x=y)) := by
  by_cases e : x=y
  · subst y; simp [eqWord,bitWord]
  · have nz : x ^^^ y ≠ 0#w := mt BitVec.xor_eq_zero_iff.mp e
    simp [eqWord,bitWord,BitVec.udiv_self,nz,e]

private theorem lemma92TriggerCircuit_trigger_eval {w : ℕ} (m : ℕ→BitVec w) (one : m 8=1) :
    let z:=regEval triggerOps m
    let u:=eqWord (m 0) (m 1)
    let v:=eqWord (m 0) (m 2)
    let same:=eqWord (m 4) (m 3)
    let sat:=eqWord (m 4) (m 3+1)
    z 4=u*((m 4+1)-sat) ∧ z 5=u*m 5+(1-u)*m 7 ∧ z 14=v*(same*m 5+sat*m 6) := by
  let cmp := fun (x y : BitVec w) => m 8 - (x ^^^ y)/(x ^^^ y)
  let u := cmp (m 0) (m 1)
  let v := cmp (m 0) (m 2)
  let same := cmp (m 4) (m 3)
  let sat := cmp (m 4) (m 3+m 8)
  have h4 : regEval triggerOps m 4 = u*((m 4+m 8)-sat) := rfl
  have h5 : regEval triggerOps m 5 = u*m 5+(m 8-u)*m 7 := rfl
  have h14 : regEval triggerOps m 14 = v*(same*m 5+sat*m 6) := rfl
  simpa only [u,v,same,sat,cmp,one,eqWord] using And.intro h4 (And.intro h5 h14)

theorem trigger_registers {w c : ℕ} (mem : ℕ→BitVec w) (q : TriggerState c) (u v a : Label)
    (eu : mem 0=mem 1 ↔ a=u) (ev : mem 0=mem 2 ↔ a=v)
    (cnt : mem 3=BitVec.ofNat w c) (runlen : mem 4=BitVec.ofNat w q.1.val)
    (old : mem 5=bitWord w q.2) (au : mem 6=bitWord w (alphaOf u))
    (aa : mem 7=bitWord w (alphaOf a)) (unit : mem 8=1) (fit : c+1<2^w) :
    let z:=regEval triggerOps mem
    let next:=triggerRead u c q a
    z 4=BitVec.ofNat w next.1.val ∧ z 5=bitWord w next.2 ∧ z 14=bitWord w (triggerHit u v c q a) := by
  obtain ⟨n,b,hit⟩:=lemma92TriggerCircuit_trigger_eval mem unit
  dsimp only at n b hit ⊢
  have le:=q.1.isLt
  have unitCap : mem 3+1=BitVec.ofNat w (c+1) := by rw [cnt,BitVec.ofNat_add];rfl
  have word_inj (i j : ℕ) (hi : i<2^w) (hj : j<2^w) : BitVec.ofNat w i=BitVec.ofNat w j ↔ i=j := by
    constructor
    · intro h
      have eqn:=congrArg BitVec.toNat h
      simpa [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using eqn
    · rintro rfl; rfl
  have equal : mem 4=mem 3 ↔ q.1.val=c := by rw [cnt,runlen]; exact word_inj _ _ (by omega) (by omega)
  have capped : mem 4=mem 3+1 ↔ q.1.val=c+1 := by rw [unitCap,runlen]; exact word_inj _ _ (by omega) fit
  have transition : triggerRead u c q a =
      if decide (a=u) then (⟨min (q.1.val+1) (c+1),by omega⟩,q.2) else (0,alphaOf a) := by
    simp [triggerRead]
  rw [n,b,hit]
  simp only [eqWord_correct,eu,ev,equal,capped]
  simp only [old,au,aa,runlen,transition,triggerHit]
  rcases lt_trichotomy q.1.val c with lt|eq|gt
  · have neq : q.1.val ≠ c := by omega
    have ns : q.1.val ≠ c+1 := by omega
    have minEq : min (q.1.val+1) (c+1)=q.1.val+1 := by omega
    cases hu : decide (a=u) <;> cases hv : decide (a=v) <;>
      simp [bitWord,lt.not_ge,lt.not_gt,neq,ns,minEq,BitVec.ofNat_add]
  · cases hu : decide (a=u) <;> cases hv : decide (a=v) <;>
      simp [bitWord,eq,BitVec.ofNat_add]
  · have eq : q.1.val=c+1 := by omega
    cases hu : decide (a=u) <;> cases hv : decide (a=v) <;>
      simp [bitWord,eq,BitVec.ofNat_add,Nat.min_eq_right (by omega : c+1 ≤ c+1+1)]

theorem trigger_block {w c : ℕ} (Q : Program) (ω : ℕ→BitVec w) (d : Config w)
    (code : ∀ i< triggerOps.length,Q[d.pc+i]?=triggerOps[i]?.map Assignment.instr)
    (q : TriggerState c) (u v a : Label)
    (eu : d.mem 0=d.mem 1 ↔ a=u) (ev : d.mem 0=d.mem 2 ↔ a=v)
    (cnt : d.mem 3=BitVec.ofNat w c) (runlen : d.mem 4=BitVec.ofNat w q.1.val)
    (old : d.mem 5=bitWord w q.2) (au : d.mem 6=bitWord w (alphaOf u))
    (aa : d.mem 7=bitWord w (alphaOf a)) (unit : d.mem 8=1) (fit : c+1<2^w) :
    let last:=run Q ω d triggerOps.length
    let next:=triggerRead u c q a
    last.pc=d.pc+triggerOps.length ∧ last.input=d.input ∧ last.output=d.output ∧
    last.coinPos=d.coinPos ∧ last.written=d.written∪regCells triggerOps ∧
    last.mem 4=BitVec.ofNat w next.1.val ∧ last.mem 5=bitWord w next.2 ∧
      last.mem 14=bitWord w (triggerHit u v c q a) := by
  obtain ⟨pc,mem,inp,out,coin,wr⟩:=reg_circuit Q ω triggerOps d code
  dsimp only
  refine ⟨pc,inp,out,coin,wr,?_⟩
  rw [mem]
  exact trigger_registers d.mem q u v a eu ev cnt runlen old au aa unit fit

end ExactPatternStream.MachineProof
end

/- Stage.OnlineReportRun -/
section
namespace ExactPatternStream.OnlineReport
open ImplementationProof CompletenessProof

theorem startScan_correct (s : List Label) (A : List Bool) (u : Label) (c : ℕ)
    (first : Bool) (j : ℕ) (hj : j ≤ s.length)
    (ann : ∀ k ≤ s.length,A.getD k false=boundary first (s.take k)) :
    startScan u c ((s.take j).foldl (triggerRead u c) (triggerStart c first))=true ↔
      ∃ k, k+c=j ∧ A.getD k false=true ∧ slice s k (k+c)=List.replicate c u := by
  have e (q : TriggerState c) : startScan u c q = true ↔ eligible u q c := by
    simp [startScan,eligible]
  rw [e,trigger_suffix _ _ _ _ _ le_rfl]
  constructor
  · rintro ⟨U,hU,hact⟩
    have hlen := congrArg List.length hU
    have fit : U.length+c=j := by simpa [List.length_take_of_le hj] using hlen.symm
    have pre : s.take U.length=U := by
      have h := congrArg (List.take U.length) hU
      simpa [List.take_take,Nat.min_eq_left (show U.length≤ j by omega)] using h
    refine ⟨U.length,fit,(ann _ (by omega)).trans (by simpa only [pre] using hact),?_⟩
    have h := congrArg (List.drop U.length) hU
    simpa [slice,fit,List.drop_take] using h
  · rintro ⟨k,fit,on,word⟩
    have kfit : k ≤ s.length := by omega
    refine ⟨s.take k,?_,(ann k kfit).symm.trans on⟩
    rw [←word]
    have joined := List.take_append_drop k (s.take j)
    simpa [List.take_take,List.drop_take,slice,fit,Nat.min_eq_left (show k≤ j by omega)] using joined.symm

end ExactPatternStream.OnlineReport
end

/- Stage.BareLatch -/
section
namespace ExactPatternStream.OnlineReport
open ImplementationProof

theorem bare_digest_le {p c : ℕ} (a : ZMod p) (pat : ℕ × ZMod p) (u : Label)
    (r : BareLatch p c) (e : LevelEvent LeafItem Label) (fit : r.digest.1 ≤ pat.1) :
    (bareStep a pat u r e).digest.1 ≤ pat.1 := by
  cases e with
  | done => exact Nat.zero_le _
  | leaf i =>
    change (readItem a pat.1 r.digest i).1 ≤ pat.1
    cases i with
    | one x =>
      simp only [readItem]
      split <;> omega
    | padding n =>
      dsimp [readItem]
      have room : min n (pat.1-r.digest.1) ≤ pat.1-r.digest.1 := Nat.min_le_right _ _
      omega

end ExactPatternStream.OnlineReport
end

/- Stage.ReportCompletionRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof OnlineReport

theorem regEval_preserves {w : ℕ} (ops : List Assignment) (mem : ℕ → BitVec w)
    (i : ℕ) (outside : i ∉ regCells ops) : regEval ops mem i = mem i := by
  induction ops generalizing mem with
  | nil => rfl
  | cons a ops ih =>
    simp only [regCells,List.map_cons,List.toFinset_cons,Finset.mem_insert,not_or] at outside
    rw [show regEval (a::ops) mem = regEval ops (a.apply mem) from rfl,
      ih _ outside.2]
    exact Function.update_of_ne outside.1 _ _

private theorem lemma92ReportCompletionRAM_word_mul {w : ℕ} (a b : Bool) :
    bitWord w a * bitWord w b = bitWord w (a && b) := by
  cases a <;> cases b <;> simp [bitWord]

private theorem lemma92ReportCompletionRAM_word_or {w : ℕ} (a b : Bool) :
    bitWord w a ||| bitWord w b = bitWord w (a || b) := by
  cases a <;> cases b <;> simp [bitWord]

theorem scan_eligibility_cases {c : ℕ} (u : Label) (q : TriggerState c) :
    startScan u c q =
      ((decide (q.1.val = c) && q.2) || (decide (q.1.val = c+1) && alphaOf u)) := by
  have bound := q.1.isLt
  rcases lt_trichotomy q.1.val c with lt | eq | gt
  · have diff : q.1.val ≠ c+1 := by omega
    simp [startScan,lt.not_ge,lt.ne,diff]
  · simp [startScan,eq]
  · have eq : q.1.val = c+1 := by omega
    simp [startScan,eq,Nat.le_succ]

private theorem lemma92ReportCompletionRAM_reported_words {w : ℕ} (m : ℕ → BitVec w) (unit : m 8 = 1) :
    let z := regEval doneReportOps m
    z 17 = 0 ∧ z 18 = 0 ∧
      z 16 = m 16 ||| (((eqWord (m 4) (m 3) * m 5) |||
        (eqWord (m 4) (m 3+1) * m 6)) * eqWord (m 19) 0 * eqWord (m 20) 0) := by
  simp [regEval,doneReportOps,eqOps,eqWord,Assignment.apply,RegOp.eval,Function.update,unit]

theorem done_report_block {w p c : ℕ} [NeZero p] (Q : Program) (ω : ℕ → BitVec w) (z : Config w)
    (code : ∀ i < doneReportOps.length,Q[z.pc+i]? = doneReportOps[i]?.map Assignment.instr)
    (pat : ℕ × ZMod p) (u : Label) (q : TriggerState c) (hit : Bool)
    (count : (z.mem 3).toNat = c) (len : (z.mem 4).toNat = q.1.val)
    (boundary : z.mem 5 = bitWord w q.2) (alpha : z.mem 6 = bitWord w (alphaOf u))
    (unit : z.mem 8 = 1) (flag : z.mem 16 = bitWord w hit)
    (patlen : (z.mem 19).toNat = pat.1) (patval : (z.mem 20).toNat = pat.2.val)
    (hw : 0 < w) (fit : c+1 < 2^w) :
    let d := run Q ω z doneReportOps.length
    d.pc = z.pc+doneReportOps.length ∧ d.input = z.input ∧ d.output = z.output ∧
    d.coinPos = z.coinPos ∧ d.written = z.written ∪ regCells doneReportOps ∧
    d.mem 17 = 0 ∧ d.mem 18 = 0 ∧
    d.mem 16 = bitWord w (hit || (startScan u c q && decide ((0,0) = pat))) ∧
    (∀ i, i ∉ regCells doneReportOps → d.mem i = z.mem i) := by
  obtain ⟨pc,mem,inp,out,coin,wr⟩ := reg_circuit Q ω doneReportOps z code
  obtain ⟨zeroLen,zeroVal,answer⟩ := lemma92ReportCompletionRAM_reported_words z.mem unit
  have words (x y : BitVec w) : (x = y) ↔ x.toNat = y.toNat :=
    ⟨congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩
  have one : (1 : BitVec w).toNat = 1 := BitVec.toNat_one hw
  have zero : (0 : BitVec w).toNat = 0 := rfl
  have plus : (z.mem 3+1).toNat = c+1 := by
    rw [BitVec.toNat_add,count,one,Nat.mod_eq_of_lt fit]
  have eqc : (z.mem 4 = z.mem 3) ↔ q.1.val = c := by rw [words,len,count]
  have eqs : (z.mem 4 = z.mem 3+1) ↔ q.1.val = c+1 := by rw [words,len,plus]
  have eqn : (z.mem 19 = 0) ↔ 0 = pat.1 := by rw [words,patlen,zero,eq_comm]
  have eqv : (z.mem 20 = 0) ↔ 0 = pat.2 := by
    rw [words,patval,zero]
    constructor
    · intro h
      apply ZMod.val_injective p
      rw [ZMod.val_zero,h]
    · intro h
      rw [← h,ZMod.val_zero]
  dsimp only at pc mem inp out coin wr zeroLen zeroVal answer ⊢
  refine ⟨pc,inp,out,coin,wr,by rw [mem]; exact zeroLen,by rw [mem]; exact zeroVal,?_,?_⟩
  · rw [mem,answer,eqWord_correct,eqWord_correct,eqWord_correct,eqWord_correct]
    simp only [eqc,eqs,eqn,eqv,boundary,alpha,flag,lemma92ReportCompletionRAM_word_mul,lemma92ReportCompletionRAM_word_or,scan_eligibility_cases]
    cases pat with
    | mk l v =>
      by_cases hl : 0 = l <;> by_cases hv : 0 = v <;> simp [hl,hv]
  · intro i hi
    rw [mem]
    exact regEval_preserves doneReportOps z.mem i hi

theorem report_done_transition {w p c : ℕ} [NeZero p] (Q : Program) (ω : ℕ → BitVec w)
    (z : Config w) (pat : ℕ × ZMod p) (a : ZMod p) (r : BareLatch p c) (u x : Label)
    (code : ∀ i < (triggerOps ++ doneReportOps).length,
      Q[z.pc+i]? = ((triggerOps ++ doneReportOps)[i]?).map Assignment.instr)
    (equal : z.mem 0 = z.mem 1 ↔ x = u) (copy : z.mem 2 = z.mem 1)
    (count : z.mem 3 = BitVec.ofNat w c) (len : z.mem 4 = BitVec.ofNat w r.run.1.val)
    (boundary : z.mem 5 = bitWord w r.run.2) (alpha : z.mem 6 = bitWord w (alphaOf u))
    (incoming : z.mem 7 = bitWord w (alphaOf x)) (unit : z.mem 8 = 1)
    (flag : z.mem 16 = bitWord w r.hit)
    (patlen : (z.mem 19).toNat = pat.1) (patval : (z.mem 20).toNat = pat.2.val)
    (hw : 0 < w) (fit : c+1 < 2^w) :
    let d := run Q ω z (triggerOps ++ doneReportOps).length
    let next := bareStep a pat u r (.done x)
    d.pc = z.pc+(triggerOps ++ doneReportOps).length ∧
    d.input = z.input ∧ d.output = z.output ∧ d.coinPos = z.coinPos ∧
    d.written = z.written ∪ (regCells triggerOps ∪ regCells doneReportOps) ∧
    d.mem 4 = BitVec.ofNat w next.run.1.val ∧ d.mem 5 = bitWord w next.run.2 ∧
    (d.mem 17).toNat = next.digest.1 ∧ (d.mem 18).toNat = next.digest.2.val ∧
    d.mem 16 = bitWord w next.hit ∧
    (∀ j, j ∉ regCells triggerOps ∪ regCells doneReportOps → d.mem j = z.mem j) := by
  have first : ∀ i < triggerOps.length,Q[z.pc+i]? = triggerOps[i]?.map Assignment.instr := by
    intro i hi
    simpa only [List.getElem?_append_left hi] using code i (by simp; omega)
  let mid := run Q ω z triggerOps.length
  let q := triggerRead u c r.run x
  obtain ⟨loc,inp,out,coin,wr,runlen,runbound,_⟩ :=
    trigger_block Q ω z first r.run u u x equal (by rwa [copy]) count len boundary alpha incoming unit fit
  obtain ⟨_,mem,_,_,_,_⟩ := reg_circuit Q ω triggerOps z first
  change mid.mem = _ at mem
  change mid.pc = z.pc+triggerOps.length at loc
  have keep (i : ℕ) (hi : i ∉ regCells triggerOps) : mid.mem i = z.mem i := by
    rw [mem]
    apply regEval_preserves _ _ _ hi
  have second : ∀ i < doneReportOps.length,Q[mid.pc+i]? = doneReportOps[i]?.map Assignment.instr := by
    intro i hi
    have h := code (triggerOps.length+i) (by simp; omega)
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at h
    simpa only [loc,Nat.add_assoc] using h
  have count' : (mid.mem 3).toNat = c := by
    rw [keep 3 (by decide),count,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have runlen' : (mid.mem 4).toNat = q.1.val := by
    have bound := q.1.isLt
    change mid.mem 4 = BitVec.ofNat w q.1.val at runlen
    rw [runlen,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨loc',inp',out',coin',wr',zeroLen,zeroVal,result,keep'⟩ :=
    done_report_block Q ω mid second pat u q r.hit count' runlen' runbound
      ((keep 6 (by decide)).trans alpha) ((keep 8 (by decide)).trans unit)
      ((keep 16 (by decide)).trans flag)
      ((congrArg BitVec.toNat (keep 19 (by decide))).trans patlen)
      ((congrArg BitVec.toNat (keep 20 (by decide))).trans patval) hw fit
  dsimp only
  rw [List.length_append,run_add]
  refine ⟨loc'.trans (by rw [loc,Nat.add_assoc]),inp'.trans inp,out'.trans out,coin'.trans coin,
    wr'.trans (by rw [wr,Finset.union_assoc]),
    (keep' 4 (by decide)).trans runlen,(keep' 5 (by decide)).trans runbound,?_,?_,result,?_⟩
  · change ((run Q ω mid doneReportOps.length).mem 17).toNat = 0
    rw [zeroLen] <;> rfl
  · change ((run Q ω mid doneReportOps.length).mem 18).toNat = (0 : ZMod p).val
    rw [zeroVal,ZMod.val_zero] <;> rfl
  · intro j hj
    have outside : j ∉ regCells triggerOps ∧ j ∉ regCells doneReportOps := by
      simpa only [Finset.mem_union,not_or] using hj
    exact (keep' j outside.2).trans (keep j outside.1)

end ExactPatternStream.MachineProof
end

/- Stage.ClogRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem signed_compare {w : ℕ} (x y : BitVec w)
    (hx : 2*x.toNat<2^w) (hy : 2*y.toNat<2^w) :
    (x-y).msb=decide (x.toNat< y.toNat) := by
  by_cases lt : x.toNat< y.toNat
  · rw [decide_eq_true lt,BitVec.msb_eq_true_iff_two_mul_ge,BitVec.toNat_sub,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [decide_eq_false lt,BitVec.msb_eq_false_iff_two_mul_lt,
      BitVec.toNat_sub_of_not_usubOverflow (by simpa [BitVec.usubOverflow] using lt)]
    omega

end ExactPatternStream.MachineProof
end

/- Stage.CallerRegisterBank -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

@[simp] theorem copyBank_length (src dst n : ℕ) : (copyBank src dst n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [copyBank,ih]

end ExactPatternStream.MachineProof
end

/- Stage.OutputClock -/
section
namespace ExactPatternStream.OutputClock
open DynBrooks MachineProof

theorem width_cap (n : ℕ) : 4*n < 2^(4*ell n) := by
  have h := MainProof.lt_pow_ell n
  have hp := MainProof.ell_pos n
  have e : 4 ≤ 2^(3*ell n) := by
    exact Nat.pow_le_pow_right (n:=2) (by decide) (by omega : 2 ≤ 3*ell n)
  calc
    _ < 4*2^(ell n) := Nat.mul_lt_mul_of_pos_left h (by decide)
    _ ≤ 2^(3*ell n)*2^(ell n) := Nat.mul_le_mul_right _ e
    _ = _ := by rw [←pow_add]; congr 1; omega

end ExactPatternStream.OutputClock
end

/- Stage.DeadlineWords -/
section
namespace ExactPatternStream.MachineProof

theorem append_map_word {α β : Type} (encode : α → β) (P T : List α) (dflt : β)
    (i : Nat) (hi : i < T.length) :
    ((P++T).map encode).getD (P.length+i) dflt = encode T[i] := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map,
    List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some]

theorem prefix_answer {α : Type} {s t : List α} (earlier : s <+: t) (j : Nat) (a : α)
    (answer : s[j]? = some a) : t[j]? = some a := by
  obtain ⟨tail,rfl⟩ := earlier
  have pos : j < s.length := by
    by_cases h : j < s.length
    · exact h
    · rw [List.getElem?_eq_none (Nat.le_of_not_gt h)] at answer
      cases answer
  rwa [List.getElem?_append_left pos]

end ExactPatternStream.MachineProof
end

/- Stage.PatternPassBootstrap -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SeedRow

set_option maxRecDepth 5000
set_option maxHeartbeats 1400000

theorem pattern_bootstrap_length (e : ℕ) : (patternBootstrapCode e).length=199 := by
  simp only [patternBootstrapCode,List.length_append,List.length_map,copyBank_length,parameterLogCode,parameterLogsCode,List.length_take]
  rfl

end ExactPatternStream.ImplementationProof
end

/- Stage.PublicPatternLoopLayout -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory
attribute [local irreducible] publicPatternLoop DynBrooks.run
set_option maxRecDepth 5000
set_option maxHeartbeats 700000

theorem public_trained_bootstrap_sites (noChange : ℕ) (sweep text : Program) (rawExit : Option ℕ := none) :
    let setup:=(3312+sweep.length)+2858+4
    let Q:=publicTrainedLoop noChange sweep text rawExit
    (∀ i<199,Q[setup+i]?=(patternBootstrapCode setup)[i]?) ∧
      Q[setup+199]?=some (.jmp 3310) ∧ Q[3310]?=some (.read 18) ∧
      ∀ i,Q[(setup+200)+i]?=text[i]? := by
  intro setup Q
  have h:=public_pattern_loop_layout noChange sweep (patternBootstrapCode setup) text rawExit
  rcases h with ⟨_,reader,_,_,_,_,_,init,back,tail⟩
  have len:=pattern_bootstrap_length setup
  change Q[setup+(patternBootstrapCode setup).length]?=some (.jmp 3310) at back
  change (∀ i,Q[setup+(patternBootstrapCode setup).length+1+i]?=text[i]?) at tail
  refine ⟨fun i hi=> init i (len.symm ▸ hi),?_,reader 0 (by decide),?_⟩
  · exact (congrArg (fun n=> Q[setup+n]?) len.symm).trans back
  · have target : setup+(patternBootstrapCode setup).length+1=setup+200:=by rw [len]
    intro i
    exact (congrArg (fun n=> Q[n+i]?) target.symm).trans (tail i)

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassBootstrapSites -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SeedRow
set_option maxRecDepth 5000
set_option maxHeartbeats 1400000

private theorem lemma92PatternPassBootstrapSites_CodeAt.parts {Q xs ys : Program} {e : ℕ} (hit : lemma92PatternPassBootstrapSites_CodeAt Q e (xs++ys)) :
    lemma92PatternPassBootstrapSites_CodeAt Q e xs ∧ lemma92PatternPassBootstrapSites_CodeAt Q (e+xs.length) ys := by
  constructor
  · intro i hi
    rw [hit i (by simp;omega),List.getElem?_append_left hi]
  · intro i hi
    rw [Nat.add_assoc,hit _ (by simp;omega),List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

private theorem lemma92PatternPassBootstrapSites_at_ops {Q : Program} {e : ℕ} {xs : List Assignment}
    (h : lemma92PatternPassBootstrapSites_CodeAt Q e (xs.map Assignment.instr)) :
    ∀ i< xs.length,Q[e+i]?=xs[i]?.map Assignment.instr := by
  intro i hi
  rw [h i (by simpa using hi),List.getElem?_map]

private theorem lemma92PatternPassBootstrapSites_at_branch {Q code : Program} {e len : ℕ}
    (h : lemma92PatternPassBootstrapSites_CodeAt Q e ((code.take len).map (offsetInstr e))) (fit : len≤ code.length) :
    AtBoundary Q code e len := by
  intro i hi
  rw [h i (by simp [Nat.min_eq_left fit,hi]),List.getElem?_map,List.getElem?_take_of_lt hi]

private theorem lemma92PatternPassBootstrapSites_at_boot_log {Q : Program} {e : ℕ} {ops : List Assignment} {dst : ℕ}
    (h : lemma92PatternPassBootstrapSites_CodeAt Q e (parameterLogCode e ops dst)) : ParameterLogAt Q e ops dst := by
  unfold parameterLogCode at h
  rw [List.append_assoc] at h
  obtain ⟨prep,tail⟩:=h.parts
  simp only [List.length_map] at tail
  obtain ⟨log,store⟩:=tail.parts
  refine ⟨lemma92PatternPassBootstrapSites_at_ops prep,lemma92PatternPassBootstrapSites_at_branch log (by decide),?_⟩
  exact store 0 (by simp)

private theorem lemma92PatternPassBootstrapSites_at_boot_params {Q : Program} {e : ℕ}
    (h : lemma92PatternPassBootstrapSites_CodeAt Q e (parameterLogsCode e)) : ParameterLogsAt Q e := by
  unfold parameterLogsCode at h
  simp only [List.append_assoc] at h
  obtain ⟨one,tail₁⟩:=h.parts
  change lemma92PatternPassBootstrapSites_CodeAt Q (e+11) _ at tail₁
  obtain ⟨two,tail₂⟩:=tail₁.parts
  change lemma92PatternPassBootstrapSites_CodeAt Q (e+25) _ at tail₂
  obtain ⟨three,tail₃⟩:=tail₂.parts
  change lemma92PatternPassBootstrapSites_CodeAt Q (e+37) _ at tail₃
  obtain ⟨four,width⟩:=tail₃.parts
  change lemma92PatternPassBootstrapSites_CodeAt Q (e+50) _ at width
  exact ⟨lemma92PatternPassBootstrapSites_at_boot_log one,lemma92PatternPassBootstrapSites_at_boot_log two,lemma92PatternPassBootstrapSites_at_boot_log three,lemma92PatternPassBootstrapSites_at_boot_log four,lemma92PatternPassBootstrapSites_at_branch width (by decide)⟩

theorem pattern_bootstrap_at_of_inline {Q : Program} {e : ℕ}
    (get : ∀ i<199,Q[e+i]?=(patternBootstrapCode e)[i]?) : PatternBootstrapAt Q e := by
  have full : lemma92PatternPassBootstrapSites_CodeAt Q e (patternBootstrapCode e):=fun i hi=> get i ((pattern_bootstrap_length e) ▸ hi)
  unfold patternBootstrapCode at full
  simp only [List.append_assoc] at full
  obtain ⟨s,t1⟩:=full.parts
  have step0 : (copyBank 0 350 18).length=18 := by simp
  simp only [List.length_map,step0,Nat.add_assoc] at t1
  obtain ⟨st,t2⟩:=t1.parts
  have step1 : bootstrapStartOps.length=3 := by rfl
  simp only [List.length_map,step1,Nat.add_assoc] at t2
  obtain ⟨params,t3⟩:=t2.parts
  have step2 : (parameterLogsCode (e+21)).length=57 := by simp only [parameterLogsCode,parameterLogCode,List.length_append,List.length_map,List.length_take];rfl
  simp only [List.length_map,step2,Nat.add_assoc] at t3
  obtain ⟨arg,t4⟩:=t3.parts
  have step3 : bootstrapParamOps.length=14 := by rfl
  simp only [List.length_map,step3,Nat.add_assoc] at t4
  obtain ⟨sum,t5⟩:=t4.parts
  have step4 : (parameterLogCode (e+92) parameterSumOps 12).length=11 := by rfl
  simp only [List.length_map,step4,Nat.add_assoc] at t5
  obtain ⟨area,t6⟩:=t5.parts
  have step5 : bootstrapBaseOps.length=16 := by rfl
  simp only [List.length_map,step5,Nat.add_assoc] at t6
  obtain ⟨len,t7⟩:=t6.parts
  have step6 : (parameterLogCode (e+119) bootstrapTextLength 12).length=11 := by rfl
  simp only [List.length_map,step6,Nat.add_assoc] at t7
  obtain ⟨exp,t8⟩:=t7.parts
  have step7 : (parameterLogCode (e+130) bootstrapExponent 12).length=11 := by rfl
  simp only [List.length_map,step7,Nat.add_assoc] at t8
  obtain ⟨slot,t9⟩:=t8.parts
  have step8 : bootstrapSlotOps.length=3 := by rfl
  simp only [List.length_map,step8,Nat.add_assoc] at t9
  obtain ⟨count,t10⟩:=t9.parts
  have step9 : (parameterLogCode (e+144) bootstrapCount 12).length=12 := by rfl
  simp only [List.length_map,step9,Nat.add_assoc] at t10
  obtain ⟨root,t11⟩:=t10.parts
  have step10 : bootstrapRootOps.length=25 := by rfl
  simp only [List.length_map,step10,Nat.add_assoc] at t11
  exact ⟨lemma92PatternPassBootstrapSites_at_ops s,lemma92PatternPassBootstrapSites_at_ops st,lemma92PatternPassBootstrapSites_at_boot_params params,lemma92PatternPassBootstrapSites_at_ops arg,lemma92PatternPassBootstrapSites_at_boot_log sum,lemma92PatternPassBootstrapSites_at_ops area,
    lemma92PatternPassBootstrapSites_at_boot_log len,lemma92PatternPassBootstrapSites_at_boot_log exp,lemma92PatternPassBootstrapSites_at_ops slot,lemma92PatternPassBootstrapSites_at_boot_log count,lemma92PatternPassBootstrapSites_at_ops root,lemma92PatternPassBootstrapSites_at_ops t11⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.RawDigestRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks OnlineReport

private theorem lemma92RawDigestRAM_digest_words {w : ℕ} (m : ℕ → BitVec w) (unit : m 8 = 1) :
    let z := regEval rawDigestOps m
    let eq := eqWord (m 17) (m 19)
    z 17 = m 17+(1-eq) ∧
    z 18 = m 18*eq + (((m 18*m 26+m 28) % m 27)*(1-eq)) := by
  simp [regEval,rawDigestOps,eqOps,eqWord,Assignment.apply,RegOp.eval,Function.update,unit]

theorem raw_digest_block {w p : ℕ} [NeZero p] (Q : Program) (ω : ℕ → BitVec w)
    (z : Config w) (code : ∀ i < rawDigestOps.length,
      Q[z.pc+i]? = rawDigestOps[i]?.map Assignment.instr)
    (a x : ZMod p) (leaf : Leaf) (seen limit : ℕ)
    (lengthOk : seen ≤ limit) (hw : 0 < w) (cap : p*p ≤ 2^w)
    (unit : z.mem 8 = 1) (digestLen : (z.mem 17).toNat = seen)
    (digestVal : (z.mem 18).toNat = x.val) (bound : (z.mem 19).toNat = limit)
    (base : (z.mem 26).toNat = a.val) (prime : (z.mem 27).toNat = p)
    (symbol : (z.mem 28).toNat = (fpEnc p leaf).val) :
    let d := run Q ω z rawDigestOps.length
    let q := readItem a limit (seen,x) (.one leaf)
    (d.mem 17).toNat = q.1 ∧ (d.mem 18).toNat = q.2.val ∧
    d.pc = z.pc+rawDigestOps.length ∧ d.input = z.input ∧ d.output = z.output ∧
    d.coinPos = z.coinPos ∧ d.written = z.written ∪ regCells rawDigestOps := by
  obtain ⟨pc,mem,inp,out,coin,wr⟩ := reg_circuit Q ω rawDigestOps z code
  obtain ⟨lengthWord,valueWord⟩ := lemma92RawDigestRAM_digest_words z.mem unit
  change regEval rawDigestOps z.mem 17 = _ at lengthWord
  change regEval rawDigestOps z.mem 18 = _ at valueWord
  have equal : (z.mem 17 = z.mem 19) ↔ seen = limit := by
    rw [← digestLen,← bound]
    exact ⟨congrArg BitVec.toNat,BitVec.eq_of_toNat_eq⟩
  dsimp only
  refine ⟨?_,?_,pc,inp,out,coin,wr⟩
  · rw [mem,lengthWord,eqWord_correct]
    by_cases short : seen < limit
    · have ne : seen ≠ limit := Nat.ne_of_lt short
      have inWord : limit < 2^w := bound ▸ (z.mem 19).isLt
      have nextFits : seen+1 < 2^w := (Nat.succ_le_of_lt short).trans_lt inWord
      simp [equal,ne,bitWord,readItem,short,BitVec.toNat_add,digestLen,
        BitVec.toNat_one hw,Nat.mod_eq_of_lt nextFits]
    · have eq : seen = limit := by omega
      simp [equal,eq,bitWord,readItem,digestLen]
  · rw [mem,valueWord,eqWord_correct]
    by_cases short : seen < limit
    · have ne : seen ≠ limit := Nat.ne_of_lt short
      simp only [equal,decide_eq_false ne,bitWord,Bool.false_eq_true,if_false,
        readItem,if_pos short,BitVec.ofNat_eq_ofNat,BitVec.mul_zero,
        BitVec.sub_zero,BitVec.mul_one,BitVec.zero_add]
      let s := fpEnc p leaf
      have hx := ZMod.val_lt x
      have ha := ZMod.val_lt a
      have hs := ZMod.val_lt s
      have hmul : x.val*a.val ≤ x.val*p := Nat.mul_le_mul_left _ ha.le
      have hmax : (x.val+1)*p ≤ p*p := Nat.mul_le_mul_right _ (by omega)
      have hsum : x.val*a.val+s.val < 2^w := by nlinarith
      change ((z.mem 18*z.mem 26+z.mem 28) % z.mem 27).toNat = (x*a+s).val
      change (z.mem 28).toNat = s.val at symbol
      rw [BitVec.toNat_umod,BitVec.toNat_add,BitVec.toNat_mul,digestVal,base,symbol,prime,
        Nat.mod_eq_of_lt (by omega : x.val*a.val < 2^w),Nat.mod_eq_of_lt hsum,
        ZMod.val_add,ZMod.val_mul,Nat.mod_add_mod]
    · have eq : seen = limit := by omega
      simp [equal,eq,bitWord,readItem,digestVal]

end ExactPatternStream.MachineProof
end

/- Stage.RawInputRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof

theorem raw_input_block {w p : ℕ} [NeZero p] (Q : Program) (ω : ℕ → BitVec w) (c : Config w)
    (code : ∀ i < rawInputCode.length,Q[c.pc+i]? = rawInputCode[i]?)
    (symbol : ℕ) (tail : List ℕ) (input : c.input = (symbol+1)::tail)
    (unit : c.mem 8 = 1) (fits : symbol+1 < 2^w) (residue : symbol+1 < p) :
    let d := run Q ω c rawInputCode.length
    d.pc = c.pc+3 ∧ d.input = tail ∧ d.output = c.output ∧ d.coinPos = c.coinPos ∧
    (d.mem 0).toNat = symbol ∧ (d.mem 28).toNat = (fpEnc p (.sym symbol)).val ∧
    d.mem 7 = 1 ∧ d.written ⊆ c.written ∪ {0,7,28} ∧
    (∀ j, j ∉ ({0,7,28} : Finset ℕ) → d.mem j = c.mem j) := by
  have fetch0 : Q[c.pc]? = some (.read 28) := by
    simpa [rawInputCode] using code 0 (by decide)
  have fetch1 : Q[c.pc+1]? = some (.sub 0 28 8) := code 1 (by decide)
  have fetch2 : Q[c.pc+2]? = some (.bor 7 8 8) := code 2 (by decide)
  have decoded : BitVec.ofNat w (symbol+1) - 1 = BitVec.ofNat w symbol := by
    change BitVec.ofNat w (symbol+1) - BitVec.ofNat w 1 = BitVec.ofNat w symbol
    simpa only [Nat.add_sub_cancel] using
      BitVec.ofNat_sub_ofNat_of_le (w := w) (symbol+1) 1 (by omega) (by omega)
  have value : (fpEnc p (.sym symbol)).val = symbol+1 := by
    change (((symbol+1 : ℕ) : ZMod p)).val = symbol+1
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt residue]
  let r := {c.assign 28 (BitVec.ofNat w (symbol+1)) with input := tail}
  let s := r.assign 0 (BitVec.ofNat w symbol)
  let d := s.assign 7 1
  have step0 : step Q ω c = r := by simp [step,fetch0,input,r]
  have at1 : Q[r.pc]? = some (.sub 0 28 8) := fetch1
  have step1 : step Q ω r = s := by
    rw [step,at1]
    change r.assign 0 _ = s
    have word : r.mem 28 = BitVec.ofNat w (symbol+1) := by simp [r,Config.assign]
    have one : r.mem 8 = 1 := by simp [r,Config.assign,unit]
    rw [word,one,decoded]
  have at2 : Q[s.pc]? = some (.bor 7 8 8) := by
    change Q[(c.pc+1)+1]? = _
    simpa only [Nat.add_assoc] using fetch2
  have step2 : step Q ω s = d := by
    rw [step,at2]
    change s.assign 7 _ = d
    have one : s.mem 8 = 1 := by simp [r,s,Config.assign,unit]
    rw [one,BitVec.or_self]
  dsimp only
  have run3 : run Q ω c rawInputCode.length = d := by
    change run Q ω c (2+1) = d
    rw [run_succ,run_succ,run_succ,run_zero,step0,step1,step2]
  rw [run3]
  have symFits : symbol < 2^w := by omega
  refine ⟨by simp [d,s,r,Config.assign,Nat.add_assoc],rfl,rfl,rfl,?_,?_,?_,?_,?_⟩
  · simp [d,s,r,Config.assign,BitVec.toNat_ofNat,Nat.mod_eq_of_lt symFits]
  · simp [d,s,r,Config.assign,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits,value]
  · simp [d,s,r,Config.assign]
  · intro i hi
    simp [d,s,r,Config.assign] at hi
    rcases hi with rfl | rfl | rfl | hi
    · simp
    · simp
    · simp
    · exact Finset.mem_union_left _ hi
  · intro j hj
    have outside : j ≠ 7 ∧ j ≠ 0 ∧ j ≠ 28 := by
      simpa [and_comm,and_left_comm] using hj
    simp [d,s,r,Config.assign,Function.update_of_ne,outside.1,outside.2.1,outside.2.2]

end ExactPatternStream.MachineProof
end

/- Stage.RawReportRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof OnlineReport

private theorem lemma92RawReportRAM_registers_finish {w : ℕ} (m : ℕ → BitVec w) (unit : m 8 = 1) :
    regEval rawReportOps m 16 =
      ((eqWord (m 4) (m 3) * m 5) ||| (eqWord (m 4) (m 3+1) * m 6)) *
        (1-eqWord (m 24) (m 19)) * eqWord (m 17) (m 19) * eqWord (m 18) (m 20) := by
  simp [regEval,rawReportOps,eqOps,eqWord,Assignment.apply,RegOp.eval,Function.update,unit]

private theorem lemma92RawReportRAM_raw_word_mul {w : ℕ} (x y : Bool) :
    bitWord w x * bitWord w y = bitWord w (x && y) := by
  cases x <;> cases y <;> simp [bitWord]

private theorem lemma92RawReportRAM_raw_word_or {w : ℕ} (x y : Bool) :
    bitWord w x ||| bitWord w y = bitWord w (x || y) := by
  cases x <;> cases y <;> simp [bitWord]

private theorem lemma92RawReportRAM_word_not {w : ℕ} (x : Bool) :
    1 - bitWord w x = bitWord w (!x) := by
  cases x <;> simp [bitWord]

theorem raw_report_block {w p c : ℕ} [NeZero p] (Q : Program) (ω : ℕ → BitVec w) (z : Config w)
    (code : ∀ i < rawReportOps.length,Q[z.pc+i]? = rawReportOps[i]?.map Assignment.instr)
    (a : ZMod p) (pat : ℕ × ZMod p) (u : Label) (r : BareLatch p c) (symbol : ℕ)
    (fit : r.digest.1 ≤ pat.1) (width : c+1 < 2^w) (hw : 0 < w)
    (count : (z.mem 3).toNat = c) (runLen : (z.mem 4).toNat = r.run.1.val)
    (boundary : z.mem 5 = bitWord w r.run.2) (alpha : z.mem 6 = bitWord w (alphaOf u))
    (unit : z.mem 8 = 1) (oldLen : (z.mem 24).toNat = r.digest.1)
    (targetLen : (z.mem 19).toNat = pat.1) (targetVal : (z.mem 20).toNat = pat.2.val)
    (newLen : (z.mem 17).toNat = (readItem a pat.1 r.digest (.one (.sym symbol))).1)
    (newVal : (z.mem 18).toNat = (readItem a pat.1 r.digest (.one (.sym symbol))).2.val) :
    let d := run Q ω z rawReportOps.length
    d.mem 16 = bitWord w (bareStep a pat u r (.leaf (.one (.sym symbol)))).hit ∧
    d.pc = z.pc+rawReportOps.length ∧ d.input = z.input ∧ d.output = z.output ∧
    d.coinPos = z.coinPos ∧ d.written = z.written ∪ regCells rawReportOps ∧
    (∀ i, i ∉ regCells rawReportOps → d.mem i = z.mem i) := by
  obtain ⟨pc,mem,inp,out,coin,wr⟩ := reg_circuit Q ω rawReportOps z code
  let q := readItem a pat.1 r.digest (.one (.sym symbol))
  have eqNat (x y : BitVec w) : x = y ↔ x.toNat = y.toNat := BitVec.toNat_eq
  have one : (1 : BitVec w).toNat = 1 := BitVec.toNat_one hw
  have succCnt : (z.mem 3+1).toNat = c+1 := by
    rw [BitVec.toNat_add,count,one,Nat.mod_eq_of_lt width]
  have atCount : (z.mem 4 = z.mem 3) ↔ r.run.1.val = c := by rw [eqNat,runLen,count]
  have atSaturation : (z.mem 4 = z.mem 3+1) ↔ r.run.1.val = c+1 := by rw [eqNat,runLen,succCnt]
  have old : (z.mem 24 = z.mem 19) ↔ r.digest.1 = pat.1 := by rw [eqNat,oldLen,targetLen]
  have len : (z.mem 17 = z.mem 19) ↔ q.1 = pat.1 := by rw [eqNat,newLen,targetLen]
  have value : (z.mem 18 = z.mem 20) ↔ q.2 = pat.2 := by
    rw [eqNat,newVal,targetVal]
    change q.2.val = pat.2.val ↔ q.2 = pat.2
    exact ⟨fun h => ZMod.val_injective p h,congrArg ZMod.val⟩
  have crosses : ((r.digest.1 ≠ pat.1 ∧ q.1 = pat.1) ∧ q.2 = pat.2) ↔
      (r.digest.1 < pat.1 ∧ q = pat) := by
    constructor
    · rintro ⟨⟨neq,hl⟩,hv⟩
      exact ⟨by omega,Prod.ext hl hv⟩
    · rintro ⟨hlt,he⟩
      exact ⟨⟨Nat.ne_of_lt hlt,congrArg Prod.fst he⟩,congrArg Prod.snd he⟩
  dsimp only
  refine ⟨?_,pc,inp,out,coin,wr,?_⟩
  · rw [mem,lemma92RawReportRAM_registers_finish z.mem unit]
    simp only [eqWord_correct,atCount,atSaturation,old,len,value,boundary,alpha,
      lemma92RawReportRAM_raw_word_mul,lemma92RawReportRAM_raw_word_or,lemma92RawReportRAM_word_not]
    have product : (((!decide (r.digest.1=pat.1)) && decide (q.1=pat.1)) && decide (q.2=pat.2)) =
        decide (r.digest.1< pat.1 ∧ q=pat) := by
      rw [←decide_not,←Bool.decide_and,←Bool.decide_and]
      simp only [crosses]
    simp only [Bool.and_assoc] at product ⊢
    rw [product]
    simp [bareStep,itemRaw,scan_eligibility_cases,q]
  · intro i hi
    rw [mem]
    exact regEval_preserves _ _ _ hi

theorem report_raw_transition {w p c : ℕ} [NeZero p] (Q : Program) (ω : ℕ → BitVec w)
    (z : Config w) (a : ZMod p) (pat : ℕ × ZMod p) (u : Label) (r : BareLatch p c) (symbol : ℕ)
    (code : ∀ i < rawLeafProcessingOps.length,
      Q[z.pc+i]? = rawLeafProcessingOps[i]?.map Assignment.instr)
    (fit : r.digest.1 ≤ pat.1) (runFits : c+1 < 2^w) (hw : 0 < w) (square : p*p ≤ 2^w)
    (count : (z.mem 3).toNat = c) (runLen : (z.mem 4).toNat = r.run.1.val)
    (boundary : z.mem 5 = bitWord w r.run.2) (alpha : z.mem 6 = bitWord w (alphaOf u))
    (unit : z.mem 8 = 1)
    (currentLen : (z.mem 17).toNat = r.digest.1) (currentVal : (z.mem 18).toNat = r.digest.2.val)
    (targetLen : (z.mem 19).toNat = pat.1) (targetVal : (z.mem 20).toNat = pat.2.val)
    (base : (z.mem 26).toNat = a.val) (prime : (z.mem 27).toNat = p)
    (symCode : (z.mem 28).toNat = (fpEnc p (.sym symbol)).val) :
    let d := run Q ω z rawLeafProcessingOps.length
    let next := bareStep a pat u r (.leaf (.one (.sym symbol)))
    d.pc = z.pc+rawLeafProcessingOps.length ∧ d.input = z.input ∧ d.output = z.output ∧
    d.coinPos = z.coinPos ∧ d.written = z.written ∪ regCells rawLeafProcessingOps ∧
    d.mem 4 = z.mem 4 ∧ d.mem 5 = z.mem 5 ∧
    (d.mem 17).toNat = next.digest.1 ∧ (d.mem 18).toNat = next.digest.2.val ∧
    d.mem 16 = bitWord w next.hit ∧
    (∀ j, j ∉ regCells rawLeafProcessingOps → d.mem j = z.mem j) := by
  have first : Q[z.pc]? = some (.bor 24 17 17) := by
    rw [←Nat.add_zero z.pc]
    exact code 0 (by decide)
  let mid := z.assign 24 (z.mem 17)
  have start : run Q ω z 1 = mid := by
    rw [run_succ,run_zero]
    simp [step,first,mid]
  have location : mid.pc = z.pc+1 := rfl
  have copy : (mid.mem 24).toNat = r.digest.1 := by
    simpa [mid,Config.assign] using currentLen
  have stay (i : ℕ) (hi : i ≠ 24) : mid.mem i = z.mem i :=
    Function.update_of_ne hi _ _
  have stayNat (i : ℕ) (hi : i ≠ 24) : (mid.mem i).toNat = (z.mem i).toNat :=
    congrArg BitVec.toNat (stay i hi)
  have digestCode : ∀ j < rawDigestOps.length,
      Q[mid.pc+j]? = rawDigestOps[j]?.map Assignment.instr := by
    intro j hj
    have c' := code (1+j) (by
      simp only [rawLeafProcessingOps,List.length_append,List.length_cons]
      omega)
    have fetch : rawLeafProcessingOps[1+j]? = rawDigestOps[j]? := by
      rw [show 1+j=j+1 by omega]
      simp only [rawLeafProcessingOps,List.getElem?_cons_succ,List.getElem?_append_left hj]
    rw [fetch] at c'
    simpa only [location,Nat.add_assoc] using c'
  obtain ⟨dLen,dVal,dPC,dInput,dOut,dCoin,dWrites⟩ :=
    raw_digest_block Q ω mid digestCode a r.digest.2 (.sym symbol) r.digest.1 pat.1 fit hw square
      ((stay 8 (by decide)).trans unit) ((stayNat 17 (by decide)).trans currentLen)
      ((stayNat 18 (by decide)).trans currentVal) ((stayNat 19 (by decide)).trans targetLen)
      ((stayNat 26 (by decide)).trans base) ((stayNat 27 (by decide)).trans prime)
      ((stayNat 28 (by decide)).trans symCode)
  let digest := run Q ω mid rawDigestOps.length
  obtain ⟨_,dmem,_,_,_,_⟩ := reg_circuit Q ω rawDigestOps mid digestCode
  have save (i : ℕ) (hi : i ∉ regCells rawDigestOps) : digest.mem i = mid.mem i := by
    change digest.mem = _ at dmem
    rw [dmem]
    exact regEval_preserves _ _ _ hi
  have saveNat (i : ℕ) (hi : i ∉ regCells rawDigestOps) :
      (digest.mem i).toNat = (mid.mem i).toNat := congrArg BitVec.toNat (save i hi)
  have reportCode : ∀ j < rawReportOps.length,
      Q[digest.pc+j]? = rawReportOps[j]?.map Assignment.instr := by
    intro j hj
    have h := code ((1+rawDigestOps.length)+j) (by
      simp only [rawLeafProcessingOps,List.length_append,List.length_cons]
      omega)
    have fetch : rawLeafProcessingOps[(1+rawDigestOps.length)+j]? = rawReportOps[j]? := by
      rw [show (1+rawDigestOps.length)+j=(rawDigestOps.length+j)+1 by omega]
      simp only [rawLeafProcessingOps,List.getElem?_cons_succ,
        List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
    rw [fetch] at h
    change digest.pc = mid.pc+rawDigestOps.length at dPC
    simpa only [dPC,location,Nat.add_assoc] using h
  obtain ⟨hit,pc,inp,out,coin,wr,keep⟩ :=
    raw_report_block Q ω digest reportCode a pat u r symbol fit runFits hw
      ((saveNat 3 (by decide)).trans ((stayNat 3 (by decide)).trans count))
      ((saveNat 4 (by decide)).trans ((stayNat 4 (by decide)).trans runLen))
      ((save 5 (by decide)).trans ((stay 5 (by decide)).trans boundary))
      ((save 6 (by decide)).trans ((stay 6 (by decide)).trans alpha))
      ((save 8 (by decide)).trans ((stay 8 (by decide)).trans unit))
      ((saveNat 24 (by decide)).trans copy)
      ((saveNat 19 (by decide)).trans ((stayNat 19 (by decide)).trans targetLen))
      ((saveNat 20 (by decide)).trans ((stayNat 20 (by decide)).trans targetVal))
      dLen dVal
  have length : rawLeafProcessingOps.length = (1+rawDigestOps.length)+rawReportOps.length := rfl
  have cells : regCells rawLeafProcessingOps = insert 24 (regCells rawDigestOps ∪ regCells rawReportOps) := by decide
  dsimp only
  rw [length,run_add,run_add,start]
  refine ⟨pc.trans ?_,inp.trans (dInput.trans rfl),out.trans (dOut.trans rfl),coin.trans (dCoin.trans rfl),?_,
    (keep 4 (by decide)).trans ((save 4 (by decide)).trans (stay 4 (by decide))),
    (keep 5 (by decide)).trans ((save 5 (by decide)).trans (stay 5 (by decide))),?_,?_,hit,?_⟩
  · rw [show digest.pc = mid.pc+rawDigestOps.length from dPC,location]
    omega
  · rw [wr,show digest.written = mid.written ∪ regCells rawDigestOps from dWrites,cells]
    simp [mid,Config.assign,Finset.insert_union,Finset.union_insert,Finset.union_assoc]
  · rw [keep 17 (by decide)]
    exact dLen
  · rw [keep 18 (by decide)]
    exact dVal
  · intro j hj
    have notSet : j ≠ 24 ∧ j ∉ regCells rawDigestOps ∧ j ∉ regCells rawReportOps := by
      simpa only [cells,Finset.mem_insert,Finset.mem_union,not_or] using hj
    exact (keep j notSet.2.2).trans ((save j notSet.2.1).trans (stay j notSet.1))

theorem text_leaf_input_block {w p c : ℕ} [NeZero p] (Q : Program) (ω : ℕ → BitVec w)
    (z : Config w) (a : ZMod p) (pat : ℕ × ZMod p) (u : Label) (r : BareLatch p c)
    (symbol : ℕ) (tail : List ℕ)
    (code : ∀ i < textLeafInputCode.length,Q[z.pc+i]? = textLeafInputCode[i]?)
    (input : z.input = (symbol+1)::tail) (symbolFits : symbol+1 < 2^w) (residue : symbol+1 < p)
    (fit : r.digest.1 ≤ pat.1) (runFits : c+1 < 2^w) (hw : 0 < w) (square : p*p ≤ 2^w)
    (count : (z.mem 3).toNat = c) (runLen : (z.mem 4).toNat = r.run.1.val)
    (boundary : z.mem 5 = bitWord w r.run.2) (alpha : z.mem 6 = bitWord w (alphaOf u))
    (unit : z.mem 8 = 1)
    (currentLen : (z.mem 17).toNat = r.digest.1) (currentVal : (z.mem 18).toNat = r.digest.2.val)
    (targetLen : (z.mem 19).toNat = pat.1) (targetVal : (z.mem 20).toNat = pat.2.val)
    (base : (z.mem 26).toNat = a.val) (prime : (z.mem 27).toNat = p) :
    let d := run Q ω z textLeafInputCode.length
    let next := bareStep a pat u r (.leaf (.one (.sym symbol)))
    d.pc = z.pc+textLeafInputCode.length ∧ d.input = tail ∧ d.output = z.output ∧
    d.coinPos = z.coinPos ∧ d.written ⊆ z.written ∪ ({0,7,28} ∪ regCells rawLeafProcessingOps) ∧
    (d.mem 0).toNat = symbol ∧ d.mem 7 = bitWord w (alphaOf (.raw symbol)) ∧
    d.mem 4 = z.mem 4 ∧ d.mem 5 = z.mem 5 ∧
    (d.mem 17).toNat = next.digest.1 ∧ (d.mem 18).toNat = next.digest.2.val ∧
    d.mem 16 = bitWord w next.hit ∧
    (∀ j, j ∉ ({0,7,28} ∪ regCells rawLeafProcessingOps : Finset ℕ) → d.mem j = z.mem j) := by
  let mid := run Q ω z rawInputCode.length
  have inputCode : ∀ i < rawInputCode.length,Q[z.pc+i]? = rawInputCode[i]? := by
    intro i hi
    have h := code i (by simp only [textLeafInputCode,List.length_append,List.length_map]; omega)
    rwa [textLeafInputCode,List.getElem?_append_left hi] at h
  obtain ⟨pc,inp,out,coin,raw,fp,incoming,writes,keeps⟩ :=
    raw_input_block (p := p) Q ω z inputCode symbol tail input unit symbolFits residue
  have location : mid.pc = z.pc+rawInputCode.length := pc
  have rawCode : ∀ i < rawLeafProcessingOps.length,
      Q[mid.pc+i]? = rawLeafProcessingOps[i]?.map Assignment.instr := by
    intro i hi
    have h := code (rawInputCode.length+i) (by
      simp only [textLeafInputCode,List.length_append,List.length_map]
      omega)
    rw [textLeafInputCode,List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left,List.getElem?_map] at h
    simpa only [location,Nat.add_assoc] using h
  have keepNat (j : ℕ) (hj : j ∉ ({0,7,28} : Finset ℕ)) :
      (mid.mem j).toNat = (z.mem j).toNat := congrArg BitVec.toNat (keeps j hj)
  obtain ⟨loc,inp',out',coin',writes',runLen',boundary',len',value',hit',keeps'⟩ :=
    report_raw_transition Q ω mid a pat u r symbol rawCode fit runFits hw square
      ((keepNat 3 (by decide)).trans count) ((keepNat 4 (by decide)).trans runLen)
      ((keeps 5 (by decide)).trans boundary) ((keeps 6 (by decide)).trans alpha)
      ((keeps 8 (by decide)).trans unit)
      ((keepNat 17 (by decide)).trans currentLen) ((keepNat 18 (by decide)).trans currentVal)
      ((keepNat 19 (by decide)).trans targetLen) ((keepNat 20 (by decide)).trans targetVal)
      ((keepNat 26 (by decide)).trans base) ((keepNat 27 (by decide)).trans prime) fp
  dsimp only
  rw [textLeafInputCode,List.length_append,List.length_map,run_add]
  refine ⟨loc.trans (by rw [location,Nat.add_assoc]),inp'.trans inp,out'.trans out,coin'.trans coin,?_,
    (congrArg BitVec.toNat (keeps' 0 (by decide))).trans raw,
    (keeps' 7 (by decide)).trans incoming,
    runLen'.trans (keeps 4 (by decide)),boundary'.trans (keeps 5 (by decide)),len',value',hit',?_⟩
  · rw [writes',←Finset.union_assoc]
    exact Finset.union_subset_union writes Finset.Subset.rfl
  · intro j hj
    have outside : j ∉ ({0,7,28} : Finset ℕ) ∧ j ∉ regCells rawLeafProcessingOps := by
      simpa only [Finset.mem_union,not_or] using hj
    exact (keeps' j outside.2).trans (keeps j outside.1)

end ExactPatternStream.MachineProof
end

/- Stage.ReportClockRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem reporter_clock_fits (m n cw : ℕ) (hlen : m ≤ n) (width : 4 ≤ cw) :
    4*m < 2^(cw*ell n) := by
  refine (Nat.mul_le_mul_left 4 hlen).trans_lt ((OutputClock.width_cap n).trans_le ?_)
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ width)

theorem reporter_emit_update {w base ret : ℕ} {Q : Program}
    (code : ∀ i < 6,Q[base+i]? = (reporterEmitCode base ret)[i]?)
    (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc=base) (unit : (c.mem 8).toNat=1)
    (rem : ℕ) (count : (c.mem 32).toNat=rem) (safe : 2*max rem 1 < 2^w) :
    let d := run Q ω c 4
    d.pc=ret ∧ d.input=c.input ∧ d.coinPos=c.coinPos ∧
    (d.mem 32).toNat=rem-1 ∧
    d.output=c.output++(if rem=0 then [(c.mem 16).toNat] else []) ∧
    (∀ j,j≠32 → j≠33 → d.mem j=c.mem j) ∧
    d.written ⊆ insert 32 (insert 33 c.written) := by
  have a : Q[base]?=some (.sub 33 32 8) := by simpa [reporterEmitCode] using code 0 (by decide)
  have b : Q[base+1]?=some (.bltz 33 (base+4)) := code 1 (by decide)
  have e : Q[base+2]?=some (.sub 32 32 8) := code 2 (by decide)
  have f : Q[base+3]?=some (.jmp ret) := code 3 (by decide)
  have g : Q[base+4]?=some (.write 16) := code 4 (by decide)
  have h : Q[base+5]?=some (.jmp ret) := code 5 (by decide)
  have sign : (c.mem 32-c.mem 8).msb=decide (rem=0) := by
    rw [signed_compare _ _ (by omega) (by omega),count,unit]
    simp
  dsimp only
  by_cases zero : rem=0
  · simp [run,Function.iterate_succ_apply',step,pc,a,b,g,h,Config.assign,Function.update_apply,
      sign,zero,count,Nat.add_assoc,Finset.subset_insert] <;> grind
  · have val : (c.mem 32-c.mem 8).toNat=rem-1 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega),count,unit]
    simp [run,Function.iterate_succ_apply',step,pc,a,b,e,f,Config.assign,Function.update_apply,
      sign,zero,val,Nat.add_assoc] <;> grind

theorem reporter_stream_return {w σ base ret readReg : ℕ} {Q : Program}
    (code : ∀ i < 6,Q[base+i]? = (reporterEmitCode base ret)[i]?)
    (readAt : Q[ret]?=some (.read readReg))
    (P T : List (Fin σ)) (ω : ℕ → BitVec w) (j : ℕ) (old c : Config w)
    (prev : streamState Q P T ω j=some old)
    (reach : Reach Q ω (feed old [(streamWords P T).getD j 0]) c)
    (pc : c.pc=base) (empty : c.input=[]) (unit : (c.mem 8).toNat=1)
    (count : (c.mem 32).toNat=2*P.length-1-j) (safe : 4*P.length<2^w)
    (hm : 1 ≤ P.length) (before : c.output.length=j+1-2*P.length) :
    let d := run Q ω c 4
    streamState Q P T ω (j+1)=some d ∧ (d.mem 32).toNat=2*P.length-1-(j+1) ∧
    d.output.length=j+2-2*P.length ∧
    (2*P.length ≤ j+1 → d.output[j+1-2*P.length]?=some (c.mem 16).toNat) ∧
    (∀ r,r≠32 → r≠33 → d.mem r=c.mem r) ∧
    d.written⊆insert 32 (insert 33 c.written) := by
  have cap : 2*max (2*P.length-1-j) 1 < 2^w := by
    have bound : max (2*P.length-1-j) 1 ≤ 2*P.length := by omega
    omega
  obtain ⟨loc,inp,_,next,out,keeps,charge⟩ := reporter_emit_update code ω c pc unit _ count cap
  let d := run Q ω c 4
  have finished : IsCompleted Q d := ⟨⟨readReg,loc.symm ▸ readAt⟩,inp.trans empty⟩
  have runs : Reach Q ω (feed old [(streamWords P T).getD j 0]) d := reach.trans ⟨4,rfl⟩
  have done := (complete_iff Q ω _ _).mpr ⟨finished,runs⟩
  dsimp only
  rw [streamState,prev,Option.bind_some,done]
  refine ⟨rfl,next.trans (by omega),?_,?_,keeps,charge⟩
  · rw [out,List.length_append,before]
    split <;> simp <;> omega
  · intro due
    rw [out,if_pos (by omega),←before]
    simp

end ExactPatternStream.MachineProof
end

/- Stage.TerminalPublicCode -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem root_text_layout (pre post : Program) :
    let base := pre.length
    let Q := pre ++ rootTextCode base ++ post
    (∀ i < textLeafInputCode.length, Q[base+i]?=textLeafInputCode[i]?) ∧
    (∀ i < rootDoneOps.length, Q[base+textLeafInputCode.length+i]?=rootDoneOps[i]?.map Assignment.instr) ∧
    (∀ i < 6, Q[rootEmitPC base+i]?=(reporterEmitCode (rootEmitPC base) base)[i]?) := by
  intro base Q
  let tail := reporterEmitCode (rootEmitPC base) base
  let mid := rootDoneOps.map Assignment.instr
  refine ⟨?_,?_,?_⟩
  · intro i hi
    simpa only [Q,rootTextCode,base,List.append_assoc,mid,tail] using
      inline_append pre textLeafInputCode (mid++tail++post) i hi
  · intro i hi
    have placed := inline_append (pre++textLeafInputCode) mid (tail++post) i
      (by simpa [mid] using hi)
    simpa only [Q,rootTextCode,base,List.append_assoc,List.length_append,mid,tail,
      List.getElem?_map] using placed
  · intro i hi
    have placed := inline_append (pre++textLeafInputCode++mid) tail post i hi
    simpa only [Q,rootTextCode,rootEmitPC,base,List.length_append,List.append_assoc,
      mid,List.length_map,tail,Nat.add_assoc] using placed

end ExactPatternStream.MachineProof
end

/- Stage.ReporterInvariant -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof OnlineReport

private theorem ReporterParameters.congrOn {w p c : ℕ} {a : ZMod p} {pat : ℕ × ZMod p}
    {u : Label} {src dst : ℕ → BitVec w} (h : ReporterParameters c a pat u src)
    (safe : ∀ j ∈ reporterParameterCells,dst j = src j) : ReporterParameters c a pat u dst :=
  ⟨(safe 3 (by decide)).trans h.count,(safe 6 (by decide)).trans h.alpha,
    (safe 8 (by decide)).trans h.unit,
    (congrArg BitVec.toNat (safe 19 (by decide))).trans h.targetSize,
    (congrArg BitVec.toNat (safe 20 (by decide))).trans h.targetValue,
    (congrArg BitVec.toNat (safe 26 (by decide))).trans h.base,
    (congrArg BitVec.toNat (safe 27 (by decide))).trans h.prime⟩

theorem ReporterMemory.congrOn {w p c : ℕ} {a : ZMod p} {pat : ℕ × ZMod p}
    {u : Label} {r : BareLatch p c} {src dst : ℕ → BitVec w}
    (h : ReporterMemory a pat u r src) (same : ∀ j ∈ reporterStateCells,dst j = src j) :
    ReporterMemory a pat u r dst :=
  ⟨h.parameters.congrOn (fun j hj => same j (Finset.mem_union_left _ hj)),
    (same 4 (by decide)).trans h.runSize,(same 5 (by decide)).trans h.boundary,
    (same 16 (by decide)).trans h.hit,
    (congrArg BitVec.toNat (same 17 (by decide))).trans h.digestSize,
    (congrArg BitVec.toNat (same 18 (by decide))).trans h.digestValue,h.clipped⟩

private theorem ReporterMemory.countValue {w p c : ℕ} {a : ZMod p} {pat : ℕ × ZMod p}
    {u : Label} {r : BareLatch p c} {mem : ℕ → BitVec w} (h : ReporterMemory a pat u r mem)
    (fit : c+1 < 2^w) : (mem 3).toNat = c := by
  rw [h.parameters.count,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

private theorem ReporterMemory.runValue {w p c : ℕ} {a : ZMod p} {pat : ℕ × ZMod p}
    {u : Label} {r : BareLatch p c} {mem : ℕ → BitVec w} (h : ReporterMemory a pat u r mem)
    (fit : c+1 < 2^w) : (mem 4).toNat = r.run.1.val := by
  have bound := r.run.1.isLt
  rw [h.runSize,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

set_option maxHeartbeats 2000000 in
theorem text_leaf_refines_reporter {w p c : ℕ} [NeZero p] (Q : Program) (ω : ℕ → BitVec w)
    (z : Config w) (a : ZMod p) (pat : ℕ × ZMod p) (u : Label) (r : BareLatch p c)
    (symbol : ℕ) (tail : List ℕ)
    (code : ∀ i < textLeafInputCode.length,Q[z.pc+i]? = textLeafInputCode[i]?)
    (input : z.input = (symbol+1)::tail) (symFit : symbol+1 < 2^w) (residue : symbol+1 < p)
    (hw : 0 < w) (countFits : c+1 < 2^w) (square : p*p ≤ 2^w)
    (h : ReporterMemory a pat u r z.mem) :
    let d := run Q ω z textLeafInputCode.length
    ReporterResult z d (z.pc+textLeafInputCode.length) tail textLeafCells a pat u
      (bareStep a pat u r (.leaf (.one (.sym symbol)))) ∧
      (d.mem 0).toNat = symbol ∧ d.mem 7 = bitWord w (alphaOf (.raw symbol)) := by
  obtain ⟨pc,inp,out,coins,space,sym,incoming,runLen,bound,len,val,hit,keep⟩ :=
    text_leaf_input_block Q ω z a pat u r symbol tail code input symFit residue h.clipped countFits hw square
      (h.countValue countFits) (h.runValue countFits) h.boundary h.parameters.alpha h.parameters.unit
      h.digestSize h.digestValue h.parameters.targetSize h.parameters.targetValue h.parameters.base h.parameters.prime
  have params := h.parameters.congrOn (fun j hj => keep j
    ((Finset.disjoint_left.mp (by decide : Disjoint reporterParameterCells textLeafCells)) hj))
  exact ⟨⟨pc,inp,out,coins,space,keep,⟨params,runLen.trans h.runSize,bound.trans h.boundary,
    hit,len,val,bare_digest_le a pat u r _ h.clipped⟩⟩,sym,incoming⟩

set_option maxHeartbeats 2000000 in
theorem done_refines_reporter {w p c : ℕ} [NeZero p] (Q : Program) (ω : ℕ → BitVec w)
    (z : Config w) (a : ZMod p) (pat : ℕ × ZMod p) (u x : Label) (r : BareLatch p c)
    (code : ∀ i < (triggerOps ++ doneReportOps).length,
      Q[z.pc+i]? = ((triggerOps ++ doneReportOps)[i]?).map Assignment.instr)
    (equal : z.mem 0 = z.mem 1 ↔ x = u) (copy : z.mem 2 = z.mem 1)
    (incoming : z.mem 7 = bitWord w (alphaOf x)) (hw : 0 < w) (countFits : c+1 < 2^w)
    (h : ReporterMemory a pat u r z.mem) :
    ReporterResult z (run Q ω z (triggerOps ++ doneReportOps).length)
      (z.pc+(triggerOps ++ doneReportOps).length) z.input reporterDoneCells a pat u
      (bareStep a pat u r (.done x)) := by
  obtain ⟨pc,inp,out,coins,space,runLen,bound,len,val,hit,keep⟩ := report_done_transition Q ω z pat a r u x code
    equal copy h.parameters.count h.runSize h.boundary h.parameters.alpha incoming h.parameters.unit
    h.hit h.parameters.targetSize h.parameters.targetValue hw countFits
  have params := h.parameters.congrOn (fun j hj => keep j
    ((Finset.disjoint_left.mp (by decide : Disjoint reporterParameterCells reporterDoneCells)) hj))
  refine ⟨pc,inp,out,coins,?_,keep,⟨params,runLen,bound,hit,len,val,bare_digest_le a pat u r _ h.clipped⟩⟩
  rw [space]
  exact Finset.Subset.refl _

end ExactPatternStream.MachineProof
end

/- Stage.TerminalPublicText -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks OnlineReport ImplementationProof

theorem root_public_arrival {σ w p c : ℕ} [NeZero p]
    (pre post : Program) (P T : List (Fin σ)) (ω : ℕ → BitVec w) (i : ℕ) (hi : i< T.length)
    (z : Config w) (a : ZMod p) (pat : ℕ × ZMod p) (u : Label) (r : BareLatch p c)
    (hm : 1≤ P.length) (clockFits : 4*P.length<2^w)
    (countFits : c+1<2^w) (square : p*p≤2^w) (alphabet : σ< p)
    (ready : RootReporterState (σ:=σ) a pat u r z) (pc : z.pc=pre.length)
    (before : z.output.length=i+1-P.length)
    (clock : (z.mem 32).toNat=2*P.length-1-(P.length+i)) :
    let Q := pre++rootTextCode pre.length++post
    let j := P.length+i
    let src := feed z [(streamWords P T).getD j 0]
    let next := rootReporterStep a pat u r T[i]
    streamState Q P T ω j=some z →
    ∃ d, streamState Q P T ω (j+1)=some d ∧ d.pc=pre.length ∧
      RootReporterState (σ:=σ) a pat u next d ∧
      (d.mem 32).toNat=2*P.length-1-(j+1) ∧ d.output.length=i+2-P.length ∧
      (P.length≤ i+1 → d.output[i+1-P.length]?=some next.hit.toNat) ∧
      d.coinPos=z.coinPos ∧ d.written⊆z.written∪Finset.range 34 ∧
      ∀ t, (run Q ω src t).written⊆z.written∪Finset.range 34 := by
  intro Q j src next prev
  obtain ⟨leaf,done,emit⟩ := root_text_layout pre post
  let x := T[i]
  let l := run Q ω src textLeafInputCode.length
  let b := run Q ω l rootDoneOps.length
  let r₁ := bareStep a pat u r (.leaf (.one (.sym x.val)))
  have hw : 0< w := by by_contra! hh; simp_all
  have capX : x.val+1< p := by have := x.isLt; omega
  have symFit : x.val+1<2^w := by
    have hp : 1≤ p := by omega
    exact capX.trans_le ((Nat.le_mul_of_pos_right p hp).trans square)
  have data : src.input=[x.val+1] := by
    change [(streamWords P T).getD (P.length+i) 0]=_
    rw [streamWords,append_map_word _ P T _ i hi]
  obtain ⟨hl,inWord,inAlpha⟩ := text_leaf_refines_reporter Q ω src a pat u r x.val []
    (by simpa only [src,feed,pc] using leaf) data symFit capX hw countFits square ready.memory
  change ReporterResult src l (src.pc+textLeafInputCode.length) [] textLeafCells a pat u r₁ at hl
  have lp : l.pc=pre.length+textLeafInputCode.length := hl.pc.trans (congrArg (·+_) pc)
  have lword : l.mem 0=BitVec.ofNat w x.val := by
    apply BitVec.eq_of_toNat_eq
    rw [inWord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have copy : l.mem 2=l.mem 1 := by
    rw [hl.frame 2 (by decide),hl.frame 1 (by decide)]
    exact ready.copy
  have eqn : l.mem 0=l.mem 1 ↔ Label.raw x.val=u := by
    rw [lword,hl.frame 1 (by decide)]
    exact ready.symbol x
  have hb := done_refines_reporter Q ω l a pat u (.raw x.val) r₁
    (by simpa only [lp,rootDoneOps] using done) eqn copy inAlpha hw countFits hl.memory
  change ReporterResult l b (l.pc+rootDoneOps.length) l.input reporterDoneCells a pat u next at hb
  have path : Reach Q ω src b := Reach.trans ⟨textLeafInputCode.length,rfl⟩ ⟨rootDoneOps.length,rfl⟩
  have bp : b.pc=rootEmitPC pre.length := by rw [hb.pc,lp,rootEmitPC]
  have bin : b.input=[] := hb.input.trans hl.input
  have out : b.output=z.output := hb.output.trans hl.output
  have unit : (b.mem 8).toNat=1 :=
    (congrArg BitVec.toNat hb.memory.parameters.unit).trans (BitVec.toNat_one hw)
  have frame (k : ℕ) (hleaf : k∉textLeafCells) (hdone : k∉reporterDoneCells) :
      b.mem k=z.mem k := (hb.frame k hdone).trans (hl.frame k hleaf)
  have bc : (b.mem 32).toNat=2*P.length-1-j := by rw [frame 32 (by decide) (by decide),clock]
  have bsize : b.output.length=j+1-2*P.length := by rw [out,before]; dsimp [j]; omega
  have readAt : Q[pre.length]?=some (.read 28) := by
    calc
      _ = textLeafInputCode[0]? := by simpa only [Nat.add_zero,Q] using leaf 0 (by decide)
      _ = _ := rfl
  obtain ⟨atD,newClock,newLength,fired,keeps,charge⟩ := reporter_stream_return emit readAt
    P T ω j z b prev path bp bin unit bc clockFits hm bsize
  let d := run Q ω b 4
  obtain ⟨dp,di,dc,_,_,_,_⟩ := reporter_emit_update emit ω b bp unit _ bc (by
    have : max (2*P.length-1-j) 1 ≤ 2*P.length := by omega
    omega)
  have live : RootReporterState (σ:=σ) a pat u next d := by
    refine ⟨hb.memory.congrOn (fun k hk => keeps k (fun e => by subst k; revert hk; decide)
      (fun e => by subst k; revert hk; decide)),?_,?_⟩
    · intro y
      rw [keeps 1 (by decide) (by decide),frame 1 (by decide) (by decide)]
      exact ready.symbol y
    · rw [keeps 2 (by decide) (by decide),keeps 1 (by decide) (by decide),
        frame 2 (by decide) (by decide),frame 1 (by decide) (by decide)]
      exact ready.copy
  have chargeD : d.written⊆z.written∪Finset.range 34 := by
    intro k hk
    have mem := charge hk
    simp only [Finset.mem_insert] at mem
    rcases mem with rfl|rfl|h
    · exact Finset.mem_union_right _ (by decide)
    · exact Finset.mem_union_right _ (by decide)
    rcases Finset.mem_union.mp (hb.footprint h) with hlk|hdk
    · rcases Finset.mem_union.mp (hl.footprint hlk) with old|hleaf
      · exact Finset.mem_union_left _ old
      · exact Finset.mem_union_right _ ((by decide : textLeafCells⊆Finset.range 34) hleaf)
    · exact Finset.mem_union_right _ ((by decide : reporterDoneCells⊆Finset.range 34) hdk)
  refine ⟨d,atD,dp,live,newClock,newLength.trans (by dsimp [j]; omega),?_,
    dc.trans (hb.coins.trans hl.coins),chargeD,?_⟩
  · intro due
    have idx : i+1-P.length=j+1-2*P.length := by dsimp [j]; omega
    rw [idx,fired (by dsimp [j];omega),hb.memory.hit]
    cases next.hit <;> simp [bitWord,BitVec.toNat_one hw]
  · obtain ⟨ticks,atEnd⟩ := path.trans (show Reach Q ω b d from ⟨4,rfl⟩)
    have halted : IsCompleted Q d := ⟨⟨28,dp.symm ▸ readAt⟩,di.trans bin⟩
    intro t
    rcases le_total t ticks with le|le
    · exact (PackedRAM.run_written_mono Q ω src le).trans (atEnd.symm ▸ chargeD)
    · obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le le
      rwa [run_add,atEnd,run_of_completed Q ω halted]

end ExactPatternStream.MachineProof
end

/- Stage.TerminalPublicRun -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks OnlineReport ImplementationProof SoundProof

theorem root_public_reporter_prefixes {σ w p c : ℕ} [NeZero p]
    (pre post : Program) (P T : List (Fin σ)) (a : ZMod p) (pat : ℕ × ZMod p)
    (u : Label) (init : BareLatch p c) (ω : ℕ→BitVec w)
    (hm : 1≤ P.length) (clockFits : 4*P.length<2^w) (fit : c+1<2^w)
    (square : p*p≤2^w) (alphabet : σ< p) :
    let Q := pre++rootTextCode pre.length++post
    ∀ z : Config w, streamState Q P T ω P.length=some z →
    z.pc=pre.length → z.output=[] → (z.mem 32).toNat=2*P.length-1-P.length →
    RootReporterState (σ:=σ) a pat u init z →
    ∀ i≤ T.length, ∃ d, streamState Q P T ω (P.length+i)=some d ∧ d.pc=pre.length ∧
      RootReporterState (σ:=σ) a pat u ((T.take i).foldl (rootReporterStep a pat u) init) d ∧
      (d.mem 32).toNat=2*P.length-1-(P.length+i) ∧ d.output.length=i+1-P.length ∧
      (∀ k< i+1-P.length, d.output[k]?=some
        ((T.take (P.length+k)).foldl (rootReporterStep a pat u) init).hit.toNat) ∧
      d.coinPos=z.coinPos ∧ d.written⊆z.written∪Finset.range 34 ∧
      (i< T.length → ∀ t, (run Q ω (feed d [(streamWords P T).getD (P.length+i) 0]) t).written
        ⊆ z.written∪Finset.range 34) := by
  intro Q z atZ zp silent zc boot
  let state (i : ℕ) := (T.take i).foldl (rootReporterStep a pat u) init
  have within {d : Config w} (charged : d.written⊆z.written∪Finset.range 34) :
      d.written∪Finset.range 34⊆z.written∪Finset.range 34 :=
    Finset.union_subset charged Finset.subset_union_right
  have ticks (i : ℕ) (hi : i< T.length) (d : Config w) (atD : streamState Q P T ω (P.length+i)=some d)
      (pc : d.pc=pre.length) (st : RootReporterState (σ:=σ) a pat u (state i) d)
      (cnt : (d.mem 32).toNat=2*P.length-1-(P.length+i)) (out : d.output.length=i+1-P.length)
      (charged : d.written⊆z.written∪Finset.range 34) (t : ℕ) :
      (run Q ω (feed d [(streamWords P T).getD (P.length+i) 0]) t).written⊆z.written∪Finset.range 34 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,bound⟩ := root_public_arrival pre post P T ω i hi d a pat u _ hm
      clockFits fit square alphabet st pc out cnt atD
    exact (bound t).trans (within charged)
  intro i
  induction i with
  | zero =>
    intro _
    have ready : RootReporterState (σ:=σ) a pat u (state 0) z := boot
    have size : z.output.length=0+1-P.length := by simp [silent,Nat.sub_eq_zero_of_le hm]
    refine ⟨z,by simpa using atZ,zp,ready,by simpa using zc,size,?_,rfl,Finset.subset_union_left,?_⟩
    · intro k hk; omega
    · intro hi
      exact ticks 0 hi z (by simpa using atZ) zp ready (by simpa using zc) size Finset.subset_union_left
  | succ i ih =>
    intro hi'
    have hi : i< T.length := by omega
    obtain ⟨d,atD,pc,st,cnt,len,old,coins,charged,_⟩ := ih hi.le
    obtain ⟨e,atE,ep,es,ec,elen,fired,ecoins,ew,_⟩ := root_public_arrival pre post P T ω i hi d a pat u _
      hm clockFits fit square alphabet st pc len cnt atD
    have slice : T.take (i+1)=T.take i++[T[i]] := List.take_succ_eq_append_getElem hi
    have newSt : RootReporterState (σ:=σ) a pat u (state (i+1)) e := by
      simpa only [state,slice,List.foldl_append,List.foldl_cons,List.foldl_nil] using es
    have pos : P.length+(i+1)=P.length+i+1 := by omega
    have atE' : streamState Q P T ω (P.length+(i+1))=some e := pos.symm ▸ atE
    have chargeE := ew.trans (within charged)
    refine ⟨e,atE',ep,newSt,by rwa [pos],elen,?_,ecoins.trans coins,chargeE,?_⟩
    · intro k hk
      by_cases early : k< i+1-P.length
      · exact prefix_answer (stream_output_prefix Q P T ω (show P.length+i≤ P.length+i+1 by omega) atD atE)
          k _ (old k early)
      have due : P.length≤ i+1 := by omega
      have value : k=i+1-P.length := by omega
      have atTime : P.length+k=i+1 := by omega
      rw [atTime,value,slice,List.foldl_append,List.foldl_cons,List.foldl_nil]
      exact fired due
    · intro hi2
      exact ticks (i+1) hi2 e atE' ep newSt (by rwa [pos]) elen chargeE

end ExactPatternStream.MachineProof
end

/- Stage.TerminalPublicTruth -/
section
namespace ExactPatternStream.MachineProof
open ImplementationProof OnlineReport

private theorem lemma92TerminalPublicTruth_homogeneous_report_fold {σ p : ℕ} (a : ZMod p) (m : ℕ) (x : Fin σ) (xs : List (Fin σ)) :
    let u := Label.raw x.val
    let pat : ℕ × ZMod p := (0,0)
    let init := bareInit pat u (triggerStart m true)
    let state := xs.foldl (rootReporterStep a pat u) init
    let count := (xs.map fun y => Label.raw y.val).foldl (triggerRead u m) (triggerStart m true)
    state.run=count ∧ state.hit=startScan u m count := by
  induction xs using List.reverseRecOn with
  | nil => simp [bareInit]
  | append_singleton xs y ih =>
    simp only [List.foldl_append,List.map_append,List.map_singleton,List.foldl_cons,List.foldl_nil]
    dsimp only at ih ⊢
    simp [rootReporterStep,bareStep,itemRaw,ih.1]

theorem homogeneous_reporter_window {σ p : ℕ} (T : List (Fin σ)) (a : ZMod p) (x : Fin σ)
    (m k : ℕ) (fit : k+m≤ T.length) :
    let init := bareInit ((0,0) : ℕ × ZMod p) (.raw x.val) (triggerStart m true)
    ((T.take (k+m)).foldl (rootReporterStep a (0,0) (.raw x.val)) init).hit=true ↔
      slice T k (k+m)=List.replicate m x := by
  intro init
  let encode := fun y : Fin σ => Label.raw y.val
  let labels := T.map encode
  let anns := List.replicate (T.length+1) true
  have window := lemma92TerminalPublicTruth_homogeneous_report_fold a m x (T.take (k+m))
  rw [window.2]
  have labelLength : labels.length=T.length := by simp [labels]
  have annotation (j : ℕ) (hj : j≤ labels.length) : anns.getD j false=boundary true (labels.take j) := by
    have inside : j< T.length+1 := by omega
    have word : anns.getD j false=true := by
      simp [anns,List.getD_eq_getElem?_getD,List.getElem?_replicate,inside]
    rw [word]
    simp only [labels,←List.map_take,boundary,List.getLast?_map]
    cases (T.take j).getLast? <;> rfl
  have test := startScan_correct labels anns (.raw x.val) m true (k+m) (by omega) annotation
  change startScan (.raw x.val) m (((T.take (k+m)).map encode).foldl _ _)=true ↔ _
  rw [List.map_take]
  rw [test]
  have injective : ∀ v z : Fin σ, encode v=encode z → v=z := by
    intro v z eq
    exact Fin.ext (Label.raw.inj eq)
  have compare : slice labels k (k+m)=List.replicate m (.raw x.val) ↔
      slice T k (k+m)=List.replicate m x := by
    change slice (T.map encode) k (k+m)=List.replicate m (encode x) ↔ _
    rw [show slice (T.map encode) k (k+m)=(slice T k (k+m)).map encode by
      simp [slice,List.map_drop,List.map_take]]
    rw [←List.map_replicate, List.map_inj_right injective]
  constructor
  · rintro ⟨j,hj,_,matchAt⟩
    have : j=k := by omega
    subst j
    exact compare.mp matchAt
  · intro yes
    refine ⟨k,rfl,?_,compare.mpr yes⟩
    have inside : k< T.length+1 := by omega
    simp [anns,List.getD_eq_getElem?_getD,List.getElem?_replicate,inside]

end ExactPatternStream.MachineProof
end

/- Stage.AlternateNoChangeReset -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof OnlineReport SeedRow

theorem no_change_reporter_enter {σ w m e : ℕ} {Q : Program} (ω : Tape w) (c : Config w) (x : Fin σ)
    (site : ∀ i< noChangeReporterOps.length,Q[e+i]?=noChangeReporterOps[i]?.map Assignment.instr)
    (pc : c.pc=e) (encoded : c.mem 1=BitVec.ofNat w x.val) (runCount : c.mem 2=BitVec.ofNat w m)
    (time : c.mem 32=BitVec.ofNat w (m-1)) (alpha : (c.mem 171).toNat=σ)
    (hm : 0< m) (cap : 4*m<2^w) (alphabet : σ+1<2^w) :
    let p:=σ+1
    let pat : ℕ×ZMod p:=(0,0)
    let init:=bareInit pat (.raw x.val) (triggerStart m true)
    let z:=run Q ω c noChangeReporterOps.length
    z.pc=e+noChangeReporterOps.length ∧ RootReporterState (σ:=σ) (0:ZMod p) pat (.raw x.val) init z ∧
      (z.mem 32).toNat=2*m-1-m ∧ z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
      z.written⊆c.written∪Finset.range 34 := by
  intro p pat init z
  obtain ⟨exit,mem,ins,outs,coins,wr⟩:=reg_circuit Q ω noChangeReporterOps c (pc.symm ▸ site)
  change z.mem=regEval noChangeReporterOps c.mem at mem
  have active : 0< w:=by by_contra! h;rw [show w=0 by omega] at cap;simp at cap;omega
  have mFits : m-1<2^w:=by omega
  have pFits : (c.mem 171+1).toNat=p:=by
    have one : (1:BitVec w).toNat=1:=BitVec.toNat_one active
    rw [BitVec.toNat_add,alpha,one,Nat.mod_eq_of_lt alphabet]
  have readouts : z.mem 3=BitVec.ofNat w m ∧ z.mem 1=BitVec.ofNat w x.val ∧ z.mem 2=z.mem 1 ∧
      z.mem 5=1 ∧ z.mem 6=1 ∧ z.mem 8=1 ∧ z.mem 4=0 ∧ z.mem 16=0 ∧ z.mem 17=0 ∧ z.mem 18=0 ∧
      z.mem 19=0 ∧ z.mem 20=0 ∧ z.mem 26=0 ∧ (z.mem 27).toNat=p ∧ z.mem 32=c.mem 32:=by
    simp only [mem,noChangeReporterOps,regEval,Assignment.apply,RegOp.eval,List.foldl_cons,List.foldl_nil]
    simp [encoded,runCount,alpha,Nat.mod_eq_of_lt alphabet,p,Function.update]
  obtain ⟨count,sym,copy,boundary,ann,unit,z4,z16,z17,z18,z19,z20,z26,prime,saved⟩:=readouts
  have zero (r : ℕ) (h : z.mem r=0) : (z.mem r).toNat=0:=h ▸ rfl
  refine ⟨exit.trans (congrArg (·+_) pc),⟨?_,?_,copy⟩,?_,ins,outs,coins,?_⟩
  · have params : ReporterParameters m (0:ZMod p) pat (.raw x.val) z.mem:=
      ⟨count,ann,unit,zero 19 z19,(zero 20 z20).trans ZMod.val_zero.symm,
        (zero 26 z26).trans ZMod.val_zero.symm,prime⟩
    refine ⟨params,?_,?_,?_,?_,?_,Nat.zero_le _⟩
    · simpa [init,bareInit,triggerStart] using z4
    · exact boundary
    · simpa [init,pat,bareInit,startScan,triggerStart,bitWord,Nat.not_le_of_lt hm] using z16
    · exact zero 17 z17
    · exact (zero 18 z18).trans ZMod.val_zero.symm
  · intro y
    rw [sym]
    constructor
    · intro h
      have e:=congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have h:=y.isLt;omega),
        Nat.mod_eq_of_lt (by have h:=x.isLt;omega)] at e
      exact congrArg Label.raw e
    · intro h;exact congrArg (BitVec.ofNat w) (Label.raw.inj h)
  · rw [saved,time,BitVec.toNat_ofNat,Nat.mod_eq_of_lt mFits];omega
  · rw [wr];exact Finset.union_subset_union_right (by decide : regCells noChangeReporterOps⊆Finset.range 34)

end ExactPatternStream.ImplementationProof
end

/- Stage.AlternateCompleteProgram -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
attribute [local irreducible] publicPatternLoop

theorem public_trained_length (branch : ℕ) (sweep text : Program) (rawExit : Option ℕ) :
    (publicTrainedLoop branch sweep text rawExit).length=noChangeAddress sweep text := by
  let Q:=publicTrainedLoop branch sweep text rawExit
  let setup:=3312+sweep.length+2858+4
  obtain ⟨_,jmp,_,tail⟩:=public_trained_bootstrap_sites branch sweep text rawExit
  change Q[setup+199]?=some _ at jmp
  change ∀ i,Q[(setup+200)+i]?=text[i]? at tail
  have drop : Q.drop (setup+200)=text:=List.ext_getElem? (fun i=> by rw [List.getElem?_drop];exact tail i)
  have le : setup+199< Q.length:=of_getElem?_eq_some (c:=Q) (i:=setup+199) jmp
  have size:=congrArg List.length drop
  rw [List.length_drop] at size
  change Q.length=(setup+200)+text.length
  omega

theorem completed_program_layout (sweep text : Program) :
    let nc:=noChangeAddress sweep text
    let raw:=rawFinalAddress sweep text
    let footer:=rawFinalFooter sweep text
    let base:=publicTrainedLoop nc sweep text (some raw)
    let pre:=homogeneousReporterPrefix sweep text
    let Q:=completePatternProgram sweep text
    let extension:=text++noChangeReporterOps.map Assignment.instr++rootTextCode pre.length++footer
    Q=publicTrainedLoop nc sweep extension (some raw) ∧
      (∃ tail,Q=seededCountingProgram 174 192 195 288 nc tail) ∧
      (∀ i< noChangeReporterOps.length,Q[nc+i]?=noChangeReporterOps[i]?.map Assignment.instr) ∧
      pre.length=nc+noChangeReporterOps.length ∧ Q[pre.length]?=some (.read 28) ∧
      (∀ i<199,Q[raw+i]?=(patternBootstrapCode raw)[i]?) ∧ Q[raw+199]?=some (.jmp ((3312+sweep.length)+2858+4+200)) := by
  intro nc raw footer base pre Q extension
  have append (a b : Program) : publicTrainedLoop nc sweep (a++b) (some raw)=publicTrainedLoop nc sweep a (some raw)++b := by
    simp only [publicTrainedLoop,publicPatternLoop,patternPromotionProgram,sampledTrainingProgram,sampledPromotionProgram,
      promotePackedProgram,List.append_assoc]
  have linked : Q=publicTrainedLoop nc sweep extension (some raw):=by
    change ((base++_)++_)++_=publicTrainedLoop nc sweep (((text++_)++_)++_) (some raw)
    rw [append,append,append]
  let setup:=3312+sweep.length+2858+4
  obtain ⟨tail,expand⟩:=(public_pattern_loop_layout nc sweep (patternBootstrapCode setup) extension (some raw)).1
  change publicTrainedLoop nc sweep extension (some raw)=firstPublicAdvanceProgram nc setup raw _ at expand
  have counted : ∃ more,Q=seededCountingProgram 174 192 195 288 nc more:=by
    rw [linked,expand]
    simp only [firstPublicAdvanceProgram,firstPublicParentProgram,firstPublicDigestProgram,firstPublicReadbackProgram,
      firstPublicRecordProgram,firstAdaptiveProgram,firstAdaptiveRowPrefix,firstAdaptiveLockPrefix,seededCountingProgram,
      List.append_assoc]
    exact ⟨_,rfl⟩
  have blen : base.length=nc:=public_trained_length nc sweep text (some raw)
  have plen : pre.length=nc+noChangeReporterOps.length:=by
    change (base++noChangeReporterOps.map Assignment.instr).length=_
    rw [List.length_append,blen,List.length_map]
  let front:=pre++rootTextCode pre.length
  have ends : front.length=raw:=by
    change (pre++rootTextCode pre.length).length=rawFinalAddress sweep text
    rw [List.length_append,plen];rfl
  have full : Q=front++(patternBootstrapCode raw)++[.jmp (setup+200)]:=(List.append_assoc ..).symm
  refine ⟨linked,counted,?_,plen,?_,?_,?_⟩
  · intro i hi
    have h:=inline_append base (noChangeReporterOps.map Assignment.instr) (rootTextCode pre.length++footer) i
      (by simpa only [List.length_map] using hi)
    have split : Q=base++(noChangeReporterOps.map Assignment.instr++(rootTextCode pre.length++footer)):=by
      change ((base++_)++_)++_=_
      simp only [List.append_assoc]
      rfl
    rw [split,←blen]
    simpa only [List.append_assoc,List.getElem?_map] using h
  · change ((pre++rootTextCode pre.length)++footer)[pre.length]?=some (.read 28)
    rw [List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  · intro i hi
    rw [full,←ends]
    exact inline_append front (patternBootstrapCode front.length) _ i ((pattern_bootstrap_length _).symm ▸ hi)
  · change Q[raw+199]?=some (.jmp (setup+200))
    rw [full,List.getElem?_append_right (by rw [List.length_append,ends,pattern_bootstrap_length]),List.length_append,
      ends,pattern_bootstrap_length,Nat.sub_self]
    rfl

end ExactPatternStream.ImplementationProof
end

/- Stage.TextLaneStackControl -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks PackedRAM CounterProof ImplementationProof

theorem reset_stack_layout (pre post : Program) :
    ResetStackAt (pre++resetTextStackCode pre.length++post) pre.length := by
  let e:=pre.length
  let Q:=pre++resetTextStackCode e++post
  let test:=textResetTest.map Assignment.instr
  let br : Program := [.bltz 56 (e+192)]
  let body:=resetAtHeaderCode (e+3)
  let advance:=textResetNext.map Assignment.instr
  let last:=advance++[Instr.jmp e]
  have packed (k : ℕ) (hk : k<192) :
      Q[e+k]?=(test++(br++(body++last)))[k]? := inline_append pre _ post k hk
  have lt : test.length=2:=rfl
  have lb : br.length=1:=rfl
  have lrow : body.length=180:=rfl
  have la : advance.length=8:=rfl
  have rest (k : ℕ) (hk : k<190) : Q[e+2+k]?=(br++(body++last))[k]? := by
    rw [Nat.add_assoc,packed _ (by omega),List.getElem?_append_right (by rw [lt];omega),lt,Nat.add_sub_cancel_left]
  have fromRow (k : ℕ) (hk : k<189) : Q[e+3+k]?=(body++last)[k]? := by
    rw [show e+3+k=e+2+(1+k) by omega,rest _ (by omega),List.getElem?_append_right (by rw [lb];omega),lb,Nat.add_sub_cancel_left]
  have exit (k : ℕ) (hk : k<9) : Q[e+183+k]?=last[k]? := by
    rw [show e+183+k=e+3+(180+k) by omega,fromRow _ (by omega),
      List.getElem?_append_right (by rw [lrow];omega),lrow,Nat.add_sub_cancel_left]
  constructor
  · intro k hk;rw [packed _ (by omega),List.getElem?_append_left (lt.symm ▸ hk)];exact List.getElem?_map
  · exact rest 0 (by decide)
  · intro k hk;rw [fromRow k (by omega),List.getElem?_append_left (lrow.symm ▸ hk)]
  · intro k hk;rw [exit k (by omega)];dsimp only [last]
    rw [List.getElem?_append_left (la.symm ▸ hk)];exact List.getElem?_map
  · exact exit 8 (by decide)

end ExactPatternStream.MachineProof
end

/- Stage.TextPhaseLayout -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM SeedRow

private theorem lemma92TextPhaseLayout_InCode.parts {Q xs ys : Program} {e : ℕ} (h : lemma92TextPhaseLayout_InCode Q e (xs++ys)) :
    lemma92TextPhaseLayout_InCode Q e xs ∧ lemma92TextPhaseLayout_InCode Q (e+xs.length) ys := by
  refine ⟨fun k hk=>?_,fun k hk=>?_⟩
  · rw [h k (by simp;omega),List.getElem?_append_left hk]
  · rw [Nat.add_assoc,h _ (by simp;omega),List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
private theorem lemma92TextPhaseLayout_InCode.ops {Q : Program} {ops : List Assignment} {e : ℕ} (h : lemma92TextPhaseLayout_InCode Q e (ops.map Assignment.instr)) :
    ∀ k< ops.length,Q[e+k]?=ops[k]?.map Assignment.instr := by
  intro k hk;rw [h k (by simpa using hk),List.getElem?_map]

theorem text_phase_at_of_inline {Q : Program} {e read : ℕ} (h : ∀ k<(textPhaseCode e read).length,
    Q[e+k]?=(textPhaseCode e read)[k]?) : TextPhaseAt Q e read := by
  have code : lemma92TextPhaseLayout_InCode Q e (textPhaseCode e read):=h
  obtain ⟨prep,tail⟩:=code.parts
  change lemma92TextPhaseLayout_InCode Q (e+96) _ at tail
  obtain ⟨loop,tail₂⟩:=tail.parts
  rw [show (resetTextStackCode (e+96)).length=192 from rfl,show e+96+192=e+288 by omega] at tail₂
  obtain ⟨restore,tail₃⟩:=tail₂.parts
  simp only [List.length_map,copyBank_length,show e+288+33=e+321 by omega] at tail₃
  obtain ⟨terminal,jump⟩:=tail₃.parts
  obtain ⟨save,rest⟩:=prep.parts
  simp only [List.length_map,copyBank_length] at rest
  obtain ⟨root,t₂⟩:=rest.parts
  change lemma92TextPhaseLayout_InCode Q (e+33+13) _ at t₂
  rw [show e+33+13=e+46 by omega] at t₂
  obtain ⟨count,t₃⟩:=t₂.parts
  change lemma92TextPhaseLayout_InCode Q (e+46+17) _ at t₃
  rw [show e+46+17=e+63 by omega] at t₃
  obtain ⟨constants,reset⟩:=t₃.parts
  change lemma92TextPhaseLayout_InCode Q (e+63+23) _ at reset
  rw [show e+63+23=e+86 by omega] at reset
  refine ⟨save.ops,?_,count.ops,constants.ops,reset.ops,?_,restore.ops,terminal.ops,?_⟩
  · constructor
    · intro k hk
      change k<3 at hk
      rw [root k (by change k<13;omega)];interval_cases k <;> rfl
    · intro k hk
      rw [Nat.add_assoc,root _ (by change 3+k<13;omega)];interval_cases k <;> rfl
    · exact root 12 (by change 12<13;decide)
  · have l:=reset_stack_layout (List.replicate (e+96) (.jmp 0)) []
    simp only [List.length_replicate,List.append_nil] at l
    let p:=List.replicate (e+96) (Instr.jmp 0)
    have atLoop (k : ℕ) (hk : k<192) : Q[(e+96)+k]?=(p++resetTextStackCode (e+96))[(e+96)+k]? := by
      rw [loop k hk,List.getElem?_append_right (by simp [p])];simp [p]
    exact ⟨fun k hk=>(atLoop k (by omega)).trans (l.test k hk),atLoop 2 (by decide) |>.trans l.branch,
      fun k hk=> by rw [Nat.add_assoc,atLoop (3+k) (by omega),←Nat.add_assoc];exact l.row k hk,
      fun k hk=> by rw [Nat.add_assoc,atLoop (183+k) (by omega),←Nat.add_assoc];exact l.advance k hk,
      (atLoop 191 (by decide)).trans l.back⟩
  · simpa only [List.length_map,Nat.add_zero,List.getElem?_cons_zero] using jump 0 (by simp)

end ExactPatternStream.ImplementationProof
end

/- Stage.AlternateCountedProgram -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

set_option maxRecDepth 8000
set_option maxHeartbeats 1400000

theorem counted_pattern_program_layout (sweep : Program) (row : ℕ→Program) :
    let text:=learnedTerminalProgram sweep row
    let nc:=noChangeAddress sweep text
    let raw:=rawFinalAddress sweep text
    let phase:=learnedPhaseAddress sweep
    let read:=learnedReadAddress sweep
    let Q:=countedPatternProgram sweep row
    TextPhaseAt Q phase read ∧ Q[read]?=some (.read 28) ∧
      PatternBootstrapAt Q raw ∧ Q[raw+199]?=some (.jmp phase) ∧
      ∃ pre post,pre.length=read ∧ Q=countedTextProgram pre post row := by
  intro text nc raw phase read Q
  let rawExit:=some raw
  let start:=publicTrainedLoop nc sweep [] rawExit
  let stage:=textPhaseCode phase read
  let pre:=start++stage
  let hom:=homogeneousReporterPrefix sweep text
  let trailer:=noChangeReporterOps.map Assignment.instr++(rootTextCode hom.length++rawFinalFooter sweep text)
  let entry:=read+textLeafInputCode.length
  let body:=countedTextBody entry row
  let finish:=entry+body.length
  have first : start.length=phase:=by
    have h:=public_trained_length nc sweep [] rawExit
    simpa only [start,noChangeAddress,phase,learnedPhaseAddress,List.length_nil,Nat.add_zero] using h
  have size : stage.length=321+trainedTerminalOps.length+1:=by
    change 96+(192+(33+(trainedTerminalOps.map Assignment.instr++[Instr.jmp read]).length))=_
    simp;omega
  have atRead : pre.length=read:=by rw [show pre=start++stage from rfl,List.length_append,first,size];rfl
  have flat : publicTrainedLoop nc sweep text rawExit=start++text:=by
    simp only [publicTrainedLoop,publicPatternLoop,patternPromotionProgram,sampledTrainingProgram,sampledPromotionProgram,
      promotePackedProgram,start,List.append_assoc,List.append_nil]
  have link : Q=start++(text++trailer):=by
    change ((publicTrainedLoop nc sweep text rawExit++_)++_)++_=_
    rw [flat]
    simp only [trailer,List.append_assoc]
    rfl
  have sites:=completed_program_layout sweep text
  have rawSites:=sites.2.2.2.2.2
  have textInline (i : ℕ) (hi : i< stage.length) : Q[phase+i]?=stage[i]? := by
    rw [link,←first,List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left,
      List.getElem?_append_left (by
        change i<(stage++_).length
        rw [List.length_append];omega)]
    change (stage++_)[i]?=stage[i]?
    rw [List.getElem?_append_left hi]
  have get : Q[read]?=some (.read 28):=by
    change Q[phase+(321+trainedTerminalOps.length+1)]?=_
    rw [←size,link,←first,List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left]
    change ((stage++(_++_))++trailer)[stage.length]?=_
    rw [List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  have concrete : Q=countedTextProgram pre trailer row:=by
    rw [link]
    simp only [countedTextProgram,List.length_append,atRead]
    simp only [pre,stage,text,learnedTerminalProgram,phase,read,entry,body,finish,List.append_assoc]
  exact ⟨text_phase_at_of_inline textInline,get,pattern_bootstrap_at_of_inline rawSites.1,rawSites.2,pre,trailer,atRead,concrete⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.AlternateNoChangePublic -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory MainProof
set_option maxRecDepth 7000
set_option maxHeartbeats 1300000
attribute [local irreducible] publicPatternLoop DynBrooks.run

theorem no_change_public_windows {σ w : ℕ} (k : ℕ) (P T : List (Fin σ)) (sweep text : Program)
    (hm : 1≤ P.length) (mn : P.length≤ T.length) (twice : T.length≤2*P.length) (hn : 3≤ T.length)
    (alpha : σ≤ T.length^k) (wide : (8*(64*(k+2)+2))*ell T.length≤ w) (ω : Tape w) :
    let m:=P.length
    let n:=T.length
    let pr : ℕ:=residualPrime n m σ
    letI : NeZero pr:=⟨(residualPrime n m σ).property.ne_zero⟩
    let head:=P[0]'hm
    let Q:=completePatternProgram sweep text
    P=List.replicate m head →
    ∀ (a : ZMod pr) (used : ℕ) (rf : pr≤2^w), TapeDraw.readWord (fieldWord pr w rf) ω=some (a,used) →
    ∀ i≤ n, ∃ d,streamState Q P T ω (m+i)=some d ∧ d.output.length=i+1-m ∧
      (∀ r < i+1-m,d.output[r]?=some (if slice T r (r+m)=P then 1 else 0)) ∧
      d.coinPos=used ∧ d.written⊆Finset.range 512 ∧
      (i< n → ∀ t,(run Q ω (feed d [(streamWords P T).getD (m+i) 0]) t).written⊆Finset.range 512) := by
  intro m n pr head Q constant a used rf ok
  letI : NeZero pr:=⟨(residualPrime n m σ).property.ne_zero⟩
  let p:=σ+1
  letI : NeZero p:=⟨Nat.succ_ne_zero σ⟩
  let nc:=noChangeAddress sweep text
  let pre:=homogeneousReporterPrefix sweep text
  let j:=m-1
  let pat : ℕ×ZMod p:=(0,0)
  let init:=bareInit pat (.raw head.val) (triggerStart m true)
  obtain ⟨_,⟨post,placed⟩,reset,plen,reader,_,_⟩:=completed_program_layout sweep text
  have boot:=seeded_no_change_exit k P T post 174 192 195 288 nc (by decide) (by decide) (by decide) (by decide)
    hm mn twice hn alpha wide ω constant a used rf ok
  change Q=seededCountingProgram 174 192 195 288 nc post at placed
  rw [←placed] at boot
  obtain ⟨c,t,prior,loc,empty,silent,coins,symbol,count,unit,time,alphabet,foot⟩:=boot
  let f:=feed c [(streamWords P T).getD j 0]
  let b:=run Q ω f t
  change b.pc=nc at loc
  have σpos : 1≤ σ:=lt_of_le_of_lt (Nat.zero_le _) head.isLt
  have fits:=words_fit_signed (n:=n) (k:=k) (cw:=k+2) hn le_rfl (a:=σ) (alpha.trans (le_max_right _ _))
  have half : σ+1≤2^((k+2)*ell n):=by omega
  have small : ((k+2)*ell n+(k+2)*ell n)≤ w:=by
    rw [←Nat.add_mul];exact (Nat.mul_le_mul_right _ (by omega)).trans wide
  have square : p*p≤2^w:=by
    calc (σ+1)*(σ+1) ≤ 2^((k+2)*ell n)*2^((k+2)*ell n):=Nat.mul_le_mul half half
         _ = 2^((k+2)*ell n+(k+2)*ell n):= (pow_add ..).symm
         _ ≤ 2^w:=Nat.pow_le_pow_right (by decide) small
  have pFit : σ+1<2^w:=by change (σ+1)*(σ+1)≤2^w at square;nlinarith
  have cap : 4*m<2^w:= (reporter_clock_fits m n 4 mn (by decide)).trans_le
    (Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_right _ (by omega : 4≤8*(64*(k+2)+2))).trans wide))
  obtain ⟨zp,ready,clock,zi,zo,zc,area⟩:=no_change_reporter_enter ω b head reset loc symbol count time alphabet hm cap pFit
  let z:=run Q ω b noChangeReporterOps.length
  have zpc : z.pc=pre.length:=zp.trans plen.symm
  have zend : IsCompleted Q z:=⟨⟨28,zpc.symm ▸ reader⟩,zi.trans empty⟩
  have reaches : Reach Q ω f z:=(show Reach Q ω f b from ⟨t,rfl⟩).trans ⟨noChangeReporterOps.length,rfl⟩
  have stream : streamState Q P T ω (j+1)=some z:=by rw [streamState,prior,Option.bind_some,reaches.complete zend]
  have eq : j+1=m:=by dsimp [j,m] at *;omega
  rw [eq] at stream
  have chargeZ : z.written⊆Finset.range 512:=area.trans (Finset.union_subset (foot t le_rfl) (Finset.range_mono (by decide)))
  have result:=root_public_reporter_prefixes pre (rawFinalFooter sweep text) P T (0:ZMod p) pat (.raw head.val) init ω hm cap (by omega)
    square (Nat.lt_succ_self σ) z stream zpc (zo.trans silent) clock ready
  intro i hi
  obtain ⟨d,atD,_,_,_,len,bits,coin,space,past⟩:=result i hi
  have same : pre++rootTextCode pre.length++rawFinalFooter sweep text=Q:=rfl
  rw [same] at atD past
  have bank : z.written∪Finset.range 34⊆Finset.range 512:=Finset.union_subset chargeZ (Finset.range_mono (by decide))
  refine ⟨d,atD,len,?_,coin.trans (zc.trans coins),space.trans bank,fun h t=>(past h t).trans bank⟩
  intro r hr
  have due : r+m≤ T.length:=by change i≤ T.length at hi;omega
  let flag:=((T.take (r+m)).foldl (rootReporterStep (0:ZMod p) pat (.raw head.val)) init).hit
  have iff : flag=true ↔ slice T r (r+m)=P:=
    (homogeneous_reporter_window T (0:ZMod p) head m r due).trans
      (congrArg (fun ys=> slice T r (r+m)=ys) constant.symm).to_iff
  have bit : d.output[r]?=some flag.toNat:=by
    dsimp only [flag]
    rw [Nat.add_comm r m]
    exact bits r hr
  rw [bit]
  by_cases matchWord : slice T r (r+m)=P
  · rw [if_pos matchWord,iff.mpr matchWord];rfl
  · rw [if_neg matchWord,Bool.eq_false_iff.mpr (fun y=> matchWord (iff.mp y))];rfl

end ExactPatternStream.ImplementationProof
end

/- Stage.AlternatePublicOutcomes -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

set_option maxRecDepth 6500
set_option maxHeartbeats 1400000
attribute [local irreducible] DynBrooks.run publicPatternLoop

theorem counted_public_pattern_outcomes (k minimum : ℕ) : ∃ cw Kread Klock Klast : ℕ,minimum≤ cw ∧
    ∀ {σ : ℕ} (P T : List (Fin σ)) (hm : 1≤ P.length), P.length≤ T.length → T.length≤2*P.length →
    3≤ T.length → σ≤ T.length^k → ∀ (sweep : Program) (row : ℕ→Program),
    let m:=P.length
    let n:=T.length
    let w:=cw*ell n
    let pr : ℕ:=residualPrime n m σ
    letI : NeZero pr:=⟨(residualPrime n m σ).property.ne_zero⟩
    let Q:=countedPatternProgram sweep row
    let callback:=3312+sweep.length
    ∃ (hf : hashPrime (hashB σ m)≤2^w) (rf : pr≤2^w),
      let Φ:=fun ω=>((filledSeedDraw σ m pr w hf rf).run ω).1
      (∀ E : Set (Seeds σ m × ZMod pr),MeasurableSet (Φ ⁻¹' E) ∧ coinMeasure w (Φ ⁻¹' E)=
        ENNReal.ofReal (unifProb (fun s=> s∈E))) ∧
      ∀ᵐ ω ∂coinMeasure w,PublicHomogeneousWindows P T hm Q ω ∧
        PublicFirstPatternRead P T hm Q Kread ω (Φ ω) ∧
        PublicFinalChange P T hm Q (learnedReadAddress sweep) Klast ω (Φ ω) ∧
        PublicPrefixLockHandoff P T Q callback (callback+2858) Klock ω (Φ ω) := by
  obtain ⟨W,each⟩:=first_last_text_from_change k
  obtain ⟨cw,K₀,Klock,Kread,floor,learn⟩:=public_trained_first_read k (max minimum W)
  have wmax : max minimum W≤ cw:=(le_max_left ..).trans floor
  obtain ⟨Klast,finish⟩:=each cw ((le_max_right ..).trans wmax)
  refine ⟨cw,Kread,Klock,Klast,(le_max_left ..).trans wmax,?_⟩
  intro σ P T hm mn twice hn alpha sweep row m n w pr Q callback
  letI : NeZero pr:=⟨(residualPrime n m σ).property.ne_zero⟩
  letI : IsProbabilityMeasure (coinMeasure w):=by unfold coinMeasure;infer_instance
  let text:=learnedTerminalProgram sweep row
  let nc:=noChangeAddress sweep text
  let raw:=rawFinalAddress sweep text
  let pre:=homogeneousReporterPrefix sweep text
  let ext:=text++noChangeReporterOps.map Assignment.instr++rootTextCode pre.length++rawFinalFooter sweep text
  let setup:=callback+2858+4
  obtain ⟨hf,rf,law,both⟩:=learn P T hm mn twice hn alpha nc sweep ext (some raw)
  let Φ:=fun ω=>((filledSeedDraw σ m pr w hf rf).run ω).1
  let residual:=TapeDraw.word (fieldWord pr w rf)
  have linked : Q=publicTrainedLoop nc sweep ext (some raw):=(completed_program_layout sweep text).1
  change (∀ᵐ ω ∂coinMeasure w,PublicBootHandoff P T hm (publicTrainedLoop nc sweep ext (some raw)) setup raw K₀ ω (Φ ω) ∧
    PublicFirstPatternRead P T hm (publicTrainedLoop nc sweep ext (some raw)) Kread ω (Φ ω) ∧
    PublicPrefixLockHandoff P T (publicTrainedLoop nc sweep ext (some raw)) callback (callback+2858) Klock ω (Φ ω)) at both
  rw [←linked] at both
  obtain ⟨phaseSite,readSite,bootSite,redirect,_⟩:=counted_pattern_program_layout sweep row
  have wide : (8*(64*(k+2)+2))*ell n≤ w:=Nat.mul_le_mul_right _
    ((by omega : 8*(64*(k+2)+2)≤2048*(k+1)).trans ((le_max_right ..).trans floor))
  refine ⟨hf,rf,law,?_⟩
  filter_upwards [both,residual.ae_success] with ω event regular
  obtain ⟨boot,advance,locks⟩:=event
  obtain ⟨a,_,used,draw⟩:=(residual.mem_successes _ _).mp regular
  refine ⟨?_,advance,?_,locks⟩
  · intro constant
    exact ⟨used,no_change_public_windows k P T sweep text hm mn twice hn alpha wide ω constant a used rf draw⟩
  · let head:=P[0]'hm
    intro differs last
    let j:=P.findIdx (fun x=> decide (x≠head))
    change j+1=m at last
    obtain ⟨c,t,prior,loc,empty,quiet,top,_,root,_,_,cursor,sampler,store,inside,_,_⟩:=boot differs
    let f:=feed c [(streamWords P T).getD j 0]
    let d:=run Q ω f t
    change d.pc=(if j+1=m then raw else setup) at loc
    rw [if_pos last] at loc
    obtain ⟨z,data,reach,stopped,atRead,inp,out,height,bank,stable,coins,arena,cost⟩:=
      finish P T (Φ ω).1 (Φ ω).2 hm mn twice hn alpha differs last bootSite (Or.inr redirect)
        phaseSite readSite ω d loc empty quiet top root sampler store inside
    have path:=(show Reach Q ω f d from ⟨t,rfl⟩).trans reach
    have ready : streamState Q P T ω m=some z:=by
      rw [←last,streamState,show streamState Q P T ω j=some c from prior,Option.bind_some]
      exact path.complete stopped
    exact ⟨z,data,ready,atRead,inp,out,height,bank,stable,coins.symm ▸ cursor,arena,cost⟩

end ExactPatternStream.ImplementationProof
end

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

theorem solution (k minimum : ℕ) : ∃ cw Kread Klock Klast : ℕ,minimum≤ cw ∧
    ∀ {σ : ℕ} (P T : List (Fin σ)) (hm : 1≤ P.length), P.length≤ T.length → T.length≤2*P.length →
    3≤ T.length → σ≤ T.length^k → ∀ (sweep : Program) (row : ℕ→Program),
    let m:=P.length
    let n:=T.length
    let w:=cw*ell n
    let pr : ℕ:=residualPrime n m σ
    letI : NeZero pr:=⟨(residualPrime n m σ).property.ne_zero⟩
    let Q:=countedPatternProgram sweep row
    let callback:=3312+sweep.length
    ∃ (hf : hashPrime (hashB σ m)≤2^w) (rf : pr≤2^w),
      let Φ:=fun ω=>((filledSeedDraw σ m pr w hf rf).run ω).1
      (∀ E : Set (Seeds σ m × ZMod pr),MeasurableSet (Φ ⁻¹' E) ∧ coinMeasure w (Φ ⁻¹' E)=
        ENNReal.ofReal (unifProb (fun s=> s∈E))) ∧
      ∀ᵐ ω ∂coinMeasure w,PublicHomogeneousWindows P T hm Q ω ∧
        PublicFirstPatternRead P T hm Q Kread ω (Φ ω) ∧
        PublicFinalChange P T hm Q (learnedReadAddress sweep) Klast ω (Φ ω) ∧
        PublicPrefixLockHandoff P T Q callback (callback+2858) Klock ω (Φ ω) :=
  @ExactPatternStream.ImplementationProof.counted_public_pattern_outcomes k minimum
