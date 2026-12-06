-- Prove2me | solution 1 for ssc_tm_postprocess
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:01.823643+00:00
-- url     : https://prove2.me/submissions/d5003ac5-6940-446b-b37b-f0da63500fd9

import Theorems.hex_e2.hex_7a.Thm_ssc_tm_segment
import Theorems.hex_60.hex_c4.Thm_ssc_tm_decode_residue
import Definitions.hex_e3.hex_21.Def_SscPost
private theorem after_succ {q : ℕ} (M : Ssc.Machine q) (input : List Ssc.Symbol) (t : ℕ) :
    Ssc.after M input (t+1) = (Ssc.after M input t).bind (Ssc.advance M) := by
  cases h : Ssc.after M input t with
  | none => simp [Ssc.after, h]
  | some pair =>
    obtain ⟨c,p⟩ := pair
    cases hs : Turing.TM0.step M c <;> simp [Ssc.after, h, Ssc.advance, hs]

private theorem prefixRun {q : ℕ} {M : Ssc.Machine q} {input : List Ssc.Symbol}
    {t j : ℕ} {endPos : Ssc.Cfg q × ℤ} (hj : j ≤ t)
    (hr : Ssc.after M input t = some endPos) : ∃ z, Ssc.after M input j = some z := by
  induction t generalizing endPos with
  | zero =>
    have eq : j = 0 := by omega
    exact ⟨_, eq ▸ hr⟩
  | succ t ih =>
    by_cases he : j = t+1
    · exact ⟨_, he ▸ hr⟩
    · cases h : Ssc.after M input t with
      | none => simp [after_succ, h] at hr
      | some z => exact ih (by omega) h

private theorem originalStep {q : ℕ} (M : Ssc.Machine q) {z w : Ssc.Cfg q × ℤ}
    (h : Ssc.advance M z = some w) :
    Ssc.advance (Ssc.withZeroTest M) (Ssc.liftPos Ssc.originalLabel z) =
      some (Ssc.liftPos Ssc.originalLabel w) := by
  rcases z with ⟨⟨i,T⟩,p⟩
  cases action : M i T.head with
  | none => simp [Ssc.advance, Turing.TM0.step, action] at h
  | some a =>
    obtain ⟨j,ins⟩ := a
    cases ins <;> simp [Ssc.advance, Turing.TM0.step, action, Ssc.displacement] at h <;>
      subst w <;> simp [Ssc.advance, Turing.TM0.step, Ssc.liftPos, Ssc.displacement, action]
    case move d => cases d <;> rfl

private theorem liftRun {q : ℕ} (M : Ssc.Machine q) (input : List Ssc.Symbol)
    {t : ℕ} {w : Ssc.Cfg q × ℤ} (run : Ssc.after M input t = some w) :
    Ssc.after (Ssc.withZeroTest M) input t = some (Ssc.liftPos Ssc.originalLabel w) := by
  induction t generalizing w with
  | zero =>
    have eq := Option.some.inj run
    subst w
    rfl
  | succ t ih =>
    cases h : Ssc.after M input t with
    | none => simp [after_succ, h] at run
    | some z =>
      rw [after_succ, ih h]
      exact originalStep M (by simpa [after_succ, h] using run)

private theorem decoderStep {q : ℕ} (M : Ssc.Machine q) {z : Ssc.Cfg 5 × ℤ} :
    Ssc.advance (Ssc.withZeroTest M) (Ssc.liftPos (Ssc.decoderLabel q) z) =
      (Ssc.advance Ssc.zeroTest z).map (Ssc.liftPos (Ssc.decoderLabel q)) := by
  rcases z with ⟨⟨i,T⟩,p⟩
  cases h : Ssc.zeroTest i T.head with
  | none => simp [Ssc.advance, Ssc.liftPos, Turing.TM0.step, h]
  | some a =>
    obtain ⟨j,act⟩ := a
    cases act <;> simp [Ssc.advance, Ssc.liftPos, Ssc.displacement, Turing.TM0.step, h]
    case move d => cases d <;> rfl

private theorem liftSegment {q : ℕ} (M : Ssc.Machine q) {lo hi : ℤ} {t : ℕ}
    {z w : Ssc.Cfg 5 × ℤ} (seg : Ssc.Segment Ssc.zeroTest lo hi z t w) :
    Ssc.Segment (Ssc.withZeroTest M) lo hi (Ssc.liftPos (Ssc.decoderLabel q) z) t
      (Ssc.liftPos (Ssc.decoderLabel q) w) := by
  induction seg with
  | stop z h => exact .stop _ h
  | cons bounds step _ ih => exact .cons bounds (by rw [decoderStep, step]; rfl) ih

theorem solution {q : ℕ} (M : Ssc.Machine q) (input : List Ssc.Symbol)
    (answer : List Bool → Prop) (t space : ℕ) (run : Ssc.HaltsUsing M input answer t space) :
    ∃ bits : List Bool, answer bits ∧ Ssc.HaltsUsing (Ssc.withZeroTest M) input
      (fun output => output = [bits.any id]) (t+bits.length+5) (space+bits.length+1) := by
  obtain ⟨c, pos, lo, hi, bits, old, stop, out, hbits, hlo, hhi, hwidth, visits⟩ := run
  have hpos := visits t (by rfl) c pos old
  have handoff : Ssc.after (Ssc.withZeroTest M) input (t+1) =
      some (⟨Ssc.decoderLabel q 0,c.Tape⟩,pos) := by
    have noAction : M c.q c.Tape.head = none := by
      cases c with
      | mk i T => cases h : M i T.head <;> simp_all [Turing.TM0.step]
    rw [after_succ, liftRun M input old]
    simp [Ssc.advance, Ssc.liftPos, Ssc.displacement, Turing.TM0.step, noAction]
  obtain ⟨T, scan, valid, _⟩ := ssc_tm_decode_residue c.Tape bits out pos
  have exec := ssc_tm_segment input handoff (liftSegment M scan)
  have timeEq : t+bits.length+5 = t+1+(bits.length+4) := by omega
  refine ⟨bits, hbits, ⟨Ssc.decoderLabel q 5,T⟩, pos+bits.length, lo, hi+bits.length+1,
    [bits.any id], timeEq ▸ exec.1, ?_, valid, rfl, hlo, ?_, ?_, ?_⟩
  · simp [Turing.TM0.step, Ssc.zeroTest]
  · omega
  · omega
  · intro j hj a p hrun
    by_cases early : j ≤ t
    · obtain ⟨⟨oldConf,op⟩, seen⟩ := prefixRun early old
      have eql := Option.some.inj ((liftRun M input seen).symm.trans hrun)
      have posEq : op = p := congrArg Prod.snd eql
      have bound := visits j early oldConf op seen
      omega
    · let k := j-(t+1)
      have decomp : t+1+k = j := by dsimp [k]; omega
      have bounded := exec.2 k (by dsimp [k]; omega) (a,p) (by rwa [decomp])
      change pos ≤ p ∧ p ≤ pos + bits.length + 1 at bounded
      omega
