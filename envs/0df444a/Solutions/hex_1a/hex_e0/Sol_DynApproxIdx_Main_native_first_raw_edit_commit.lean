-- Prove2me | solution 1 for DynApproxIdx.Main.native_first_raw_edit_commit
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-14T14:53:28.138909+00:00
-- url     : https://prove2.me/submissions/771dfaf6-694f-4f82-a94f-152a5b132acf

import Definitions.hex_ea.hex_33.Def_DynApproxIdx_Main_NativeFirstRawEditCommit
import Theorems.hex_75.hex_3e.Thm_DynApproxIdx_Main_native_first_raw_edit_link
import Theorems.hex_66.hex_8b.Thm_DynApproxIdx_Main_native_first_raw_ledger
import Theorems.hex_d5.hex_1e.Thm_DynApproxIdx_Main_native_commit_fixed_scale_operation
import Theorems.hex_32.hex_85.Thm_DynApproxIdx_Main_native_fallback_ledger_stable

open DynApproxIdx.Main
open DynBrooks RangeTree.RAM
open NativeFirstRawEditCommit
open NativeCommitFixedScaleOperation (cell allowance)
open NativeFallbackWindowCapacity (arena perEdit peak Room)
open NativeFallbackImage (nameBound editCost depthBound spliceBound)
open NativeRejectedHardQuery (flagCell)
open FixedScaleController (header observe)

private theorem concatenate {w : ℕ} (P : Program) (η : ℕ → BitVec w) (c : Config w) (i j : ℕ) :
    DynBrooks.run P η c (i+j) = DynBrooks.run P η (DynBrooks.run P η c i) j := by
  rw [Nat.add_comm i j, DynBrooks.run, Function.iterate_add_apply]
  rfl

private theorem commandSize :
    NativeFirstRawEditLink.command.emit.size = NativeRunRejectedEdit.program.emit.size+738 := by
  have size : NativeFirstRawEdit.program.emit.size + (Cmd.store (.lit flagCell) 1).emit.size = 738 :=
    by decide +kernel
  change NativeFirstRawEdit.program.emit.size + ((Cmd.store (.lit flagCell) 1).emit.size+
    NativeRunRejectedEdit.program.emit.size) = _
  rw [← Nat.add_assoc, size, Nat.add_comm]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 20000 in
private theorem rawSizeLower : 64 ≤ NativeRunRejectedEdit.program.emit.size := by decide +kernel

private theorem timeArithmetic (r pad : ℕ) (hRaw : 64 ≤ r) (hPad : pad ≤ 1000) :
    ((r+738)+2)*7406+pad ≤ (r+2)*145800 := by omega

private theorem native_first_raw_edit_work_le_peak {s sc M N pad : ℕ} (room : Room s sc M N)
    (hPad : pad ≤ 1000) : NativeFirstRawEditLink.work+pad ≤ peak s M := by
  let r := NativeRunRejectedEdit.program.emit.size
  have hSize : NativeFirstRawEditLink.work = ((r+738)+2)*7406 :=
    congrArg (fun size : ℕ => (size+2)*7406) commandSize
  have estimated : NativeFirstRawEditLink.work+pad ≤ (r+2)*145800 :=
    Eq.mp (congrArg (fun cost : ℕ => cost+pad ≤ (r+2)*145800) hSize.symm)
      (timeArithmetic r pad rawSizeLower hPad)
  have hLog : 9 ≤ nameBound (arena s) := by
    have mono := Nat.log_mono_right (b := 2) (room.size.trans (Nat.le_add_right (arena s) 2))
    rw [show Nat.log 2 256 = 8 by decide +kernel] at mono
    exact Nat.add_le_add_right mono 1
  have enough : 145800 ≤ 1800*nameBound (arena s)^2 :=
    Nat.mul_le_mul_left 1800 (Nat.pow_le_pow_left hLog 2)
  let allowanceBody := 1800*nameBound (arena s)^2+30+(4*depthBound M+30)+35+1700*spliceBound M^2
  have body : 145800 ≤ allowanceBody := enough.trans (by unfold allowanceBody; omega)
  have editLower : (r+2)*145800 ≤ editCost (arena s) M := by
    change (r+2)*145800 ≤ NativeRejectedHardQuery.gateTime +
      ((r+2)*allowanceBody+1+NativeRejectedHardQuery.commitTime)
    calc
      _ ≤ (r+2)*allowanceBody := Nat.mul_le_mul_left (r+2) body
      _ ≤ (r+2)*allowanceBody+1 := Nat.le_add_right _ _
      _ ≤ (r+2)*allowanceBody+1+NativeRejectedHardQuery.commitTime := Nat.le_add_right _ _
      _ ≤ _ := Nat.le_add_left _ _
  exact estimated.trans (editLower.trans room.edit)

theorem solution : NativeFirstRawEditCommit.Spec := by
  intro s sc M N X k a w P η pc next c room hN hLetter hScale input kAt countAt cells wide
    commitWide pcAt placed
  obtain ⟨ticks,endAt,id,z,L,workBound,rawPc,endpoint,endBound,endWidth,len,_,live,
      rawInput,rawOutput,rawFrame,rawEarly,rawPeak⟩ :=
    native_first_raw_edit_link s sc M N a w P η pc c room hN hLetter hScale input wide pcAt placed.run
  let raw := DynBrooks.run P η c ticks
  obtain ⟨rawHeader,rawScale,rawLedger⟩ := native_first_raw_ledger w s k a sc M N X endAt id L c raw z
    kAt input.scale countAt cells room hN hLetter endBound endWidth len live rawFrame endpoint
  have large : 130 < cap sc := by
    have bound := room.scratchEnd
    have size := room.size
    unfold NativeEnterRejectedMode.scratch at bound
    omega
  obtain ⟨tail,tailBound,tailPc,completed,_,_,advanced,finalInput,finalOutput,tailFrame,tailEarly,tailPeak⟩ :=
    native_commit_fixed_scale_operation sc w 0 (commitPc pc) next P η raw (observe raw)
      (by decide) large (by omega) commitWide rawPc placed.commit placed.nextRead
      ⟨fun _ _=>rfl,rfl,rfl⟩ rawInput rawHeader.2.2
  let d := DynBrooks.run P η raw tail
  have executes : DynBrooks.run P η c (ticks+tail) = d := concatenate P η c ticks tail
  have frameAt (j : ℕ) (lower : 128 ≤ j) (other : j ≠ header+2) : d.mem j = raw.mem j :=
    tailFrame j (Or.inr lower) other
  have headerK : (d.mem header).toNat = k := by
    rw [frameAt _ (by decide) (by decide)]
    exact rawHeader.1
  have headerLen : (d.mem (header+3)).toNat = [a].length := by
    rw [frameAt _ (by decide) (by decide)]
    exact rawHeader.2.1
  have headerScale : (d.mem (header+1)).toNat = s := by
    rw [frameAt _ (by decide) (by decide)]
    exact rawScale
  have ledger := native_fallback_ledger_stable w sc M X (perEdit s M) N (peak s M) 1 [a]
    raw.mem d.mem rawLedger frameAt
  have finished (j : ℕ) (earlier : j < ticks+tail) : ¬IsCompleted P (DynBrooks.run P η c j) := by
    by_cases h : j < ticks
    · exact (rawEarly j h).2.2
    · rw [show j=ticks+(j-ticks) by omega, concatenate]
      exact tailEarly (j-ticks) (by omega)
  have allWork := native_first_raw_edit_work_le_peak room (by decide +kernel : allowance ≤ 1000)
  have allowed := (Nat.add_le_add workBound tailBound).trans allWork
  refine ⟨ticks+tail, allowed, executes ▸ tailPc, executes ▸ completed,
    finished, executes ▸ finalInput, executes ▸ finalOutput.trans rawOutput,
    executes ▸ ⟨headerK,headerLen,advanced⟩, executes ▸ headerScale, executes ▸ ledger, ?_⟩
  intro j hj
  by_cases first : j ≤ ticks
  · have h := rawPeak j first
    have hNat : j ≤ peak s M := first.trans (workBound.trans ((Nat.le_add_right _ _).trans allWork))
    exact ⟨h.1,h.2.trans (add_le_add_right (ENat.natCast_le_natCast.mpr hNat) _)⟩
  · rw [show j=ticks+(j-ticks) by omega, concatenate]
    have h := tailPeak (j-ticks) (by omega)
    have initial := rawPeak ticks le_rfl
    refine ⟨h.1.trans initial.1, h.2.trans ?_⟩
    calc
      usedCells raw+(allowance : ℕ∞) ≤ (usedCells c+(ticks : ℕ∞))+(allowance : ℕ∞) :=
        add_le_add_left initial.2 _
      _ = usedCells c+(ticks+allowance : ℕ) := by rw [ENat.natCast_add, add_assoc]
      _ ≤ usedCells c+(peak s M : ℕ) :=
        add_le_add_right (ENat.natCast_le_natCast.mpr ((Nat.add_le_add_right workBound _).trans allWork)) _
