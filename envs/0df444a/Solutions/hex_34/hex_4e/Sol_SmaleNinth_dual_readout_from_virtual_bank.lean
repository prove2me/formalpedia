-- Prove2me | solution 1 for SmaleNinth.dual_readout_from_virtual_bank
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T15:15:58.091572+00:00
-- url     : https://prove2.me/submissions/45fe0985-6563-4cc2-833a-ea6bfe61d6d3

-- Adapted from OpenAI's PublishOdd.lean and FinalDual.lean (Apache-2.0).
import Definitions.hex_f0.hex_a9.Def_OAILP_Recovery_FinalDual
import Definitions.hex_6a.hex_c1.Def_OAILP_RAM_CallableScopedAccess
import Lean.Elab.Tactic.Omega

open OAI.Optimization.LinearProgramming OAI.Optimization.LinearProgramming.Recovery
open OAI.Optimization.LinearProgramming.RAM OAI.Optimization.LinearProgramming.RAM.Callable
open OAI.Optimization.LinearProgramming.BitRAM.IndexScript

private def headerOps : List Instr := [.addrCopy 14 (Odd.slot 210), .addrConst 15 0, .addrConst 13 1]
private def countOps : List Instr := [.incr 15 15, .incr 13 13, .incr 13 13]
private def readLength : Block := .loop (.addrLT 13 (Odd.slot 211)) (.straight countOps)

private theorem equalSafety {K : Type*} (P : K → Prop) : Tape.Good P = Memory.AllData P := by
  funext state
  apply propext
  exact ⟨fun h i => h i, fun h i => h i⟩

private theorem copyLength {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (n source : ℕ) (remaining : ℕ) : ∀ pos (s : Memory K), pos+remaining=n →
    s.index 13 = 2*pos+1 → s.index 15 = pos → s.index (Odd.slot 211) = Odd.slot n → s.index 14 = source →
    ∃ t, Block.Eval (Memory.AllData (fun _ : K => True)) readLength s (5*remaining+1) t ∧
      t.data = s.data ∧ t.index 14 = source ∧ t.index 15 = n := by
  induction remaining with
  | zero =>
    intro pos s h cursor cells limit pointer
    have guard : (Cond.addrLT 13 (Odd.slot 211)).test s = false := by
      change decide (s.index 13 < s.index (Odd.slot 211)) = false
      rw [cursor, limit]
      exact decide_eq_false (show ¬ 2*pos+1 < 2*n+1 by omega)
    exact ⟨s, .loopFalse guard (fun _ => True.intro), rfl, pointer, by omega⟩
  | succ remaining ih =>
    intro pos s h cursor cells limit pointer
    have guard : (Cond.addrLT 13 (Odd.slot 211)).test s = true := by
      change decide (s.index 13 < s.index (Odd.slot 211)) = true
      rw [cursor, limit]
      exact decide_eq_true (show 2*pos+1 < 2*n+1 by omega)
    let next : Memory K := ⟨s.data, BitRAM.IndexScript.run countOps s.index⟩
    have step : Block.Eval (Memory.AllData (fun _ : K => True)) (.straight countOps) s 3 next := by
      have action := correct countOps (by simp [countOps, allowed]) s
        (P := fun _ : K => True) (fun _ => True.intro)
      rwa [equalSafety] at action
    have nextCursor : next.index 13 = 2*(pos+1)+1 := by
      change s.index 13+1+1 = 2*(pos+1)+1
      omega
    have nextCells : next.index 15 = pos+1 := by
      change s.index 15+1 = pos+1
      omega
    obtain ⟨t, tail, data, addr, length⟩ := ih (pos+1) next (by omega) nextCursor nextCells limit pointer
    refine ⟨t, ?_, data, addr, length⟩
    rw [show 5*(remaining+1)+1 = 1+3+1+(5*remaining+1) by omega]
    exact .loopTrue guard step tail

theorem solution {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ∃ (g : Fragment), g.FixedAccess ∧
      ∀ (native caller : Memory K) (m atW : ℕ), caller.index 28 = m → caller.index 212 = atW →
      ∃ z, g.Run (fun _ : K => True) (Odd.memory native caller) (5*m+12) z ∧
        z.data = (Odd.memory native caller).data ∧ z.index 14 = Odd.slot (atW+1) ∧ z.index 15 = m := by
  let blk := Block.seq (.straight headerOps) readLength
  let g := (Odd.leaf (.straight DualOutput.ops)).seq (Fragment.ofBlock blk)
  have fixed : g.FixedAccess := by unfold g Odd.leaf; infer_instance
  refine ⟨g, fixed, ?_⟩
  intro native caller m atW rows src
  let P := fun _ : K => True
  let prepared := (caller.putIndex 210 (atW+1)).putIndex 211 m
  have setup : Block.Eval (Memory.AllData P) (.straight DualOutput.ops) caller 2 prepared := by
    have e := correct DualOutput.ops (by simp [DualOutput.ops, allowed]) caller (P := P) (fun _ => True.intro)
    simpa [DualOutput.ops, prepared, BitRAM.IndexScript.run, BitRAM.IndexScript.update,
      Memory.putIndex, src, rows, equalSafety] using e
  let packed := Odd.memory native prepared
  let headers : Memory K := ⟨packed.data, BitRAM.IndexScript.run headerOps packed.index⟩
  have enter : Block.Eval (Memory.AllData P) (.straight headerOps) packed 3 headers := by
    have action := correct headerOps (by simp [headerOps, allowed]) packed (P := P) (fun _ => True.intro)
    rwa [equalSafety] at action
  have pointer : headers.index 14 = Odd.slot (atW+1) := by
    change packed.index (Odd.slot 210) = _
    rw [Odd.index_slot]
    simp [prepared, Memory.putIndex]
  have encodedLength : headers.index (Odd.slot 211) = Odd.slot m := by
    change packed.index (Odd.slot 211) = _
    rw [Odd.index_slot]
    simp [prepared, Memory.putIndex]
  obtain ⟨z, dec, data, addr, length⟩ := copyLength m (Odd.slot (atW+1)) m 0 headers
    (by omega) rfl rfl encodedLength pointer
  have run := (Odd.leaf_run P native (fun _ => True.intro) setup).seq
    (Fragment.Run.ofBlock (enter.seq dec))
  refine ⟨z, run.mono (by omega), ?_, addr, length⟩
  exact data
