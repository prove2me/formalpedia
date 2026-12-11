-- Prove2me | solution 1 for DynApproxIdx.Main.native_reserve_errata_reference_words
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:39:02.231289+00:00
-- url     : https://prove2.me/submissions/e816021b-fdde-4c43-a248-8dfd96230994

import Definitions.hex_bd.hex_b6.Def_DynApproxIdx_Main_NativeErrataReserveWords

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataReserveWords DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

private theorem atCell {R frame : ℕ} (u : NatState) (pr : u.mem 63=frame) (room : frame+53 < R) :
    cell.eval u.mem=frame+52 ∧ cell.small R u.mem := by
  refine ⟨?_,⟨Or.inl (by decide),pr.symm ▸ (by omega : frame < R)⟩,by change 52 < R;omega⟩
  change u.mem 63+52=_
  rw [pr]

theorem solution : NativeErrataReserveWords.Spec := by
  constructor
  · intro R frame cursor n s low room cursorLow reach frameR count cursorAt
    let a:=s.put 60 cursor
    let d:=a.put (frame+52) (cursor+n)
    have sCell:=atCell s frameR room
    have read : BEval R (.set 60 (.load cell)) s 1 a := by
      have outside : 128 ≤ cell.eval s.mem := by rw [sCell.1];omega
      have fits : s.mem (cell.eval s.mem) < R := by rw [sCell.1,cursorAt];omega
      have body : BEval R (.set 60 (.load cell)) s 1 (s.put 60 (s.mem (cell.eval s.mem))) :=
        .set ⟨sCell.2,Or.inr outside,fits⟩
      simpa only [sCell.1,cursorAt] using body
    have a63 : a.mem 63=frame := by simpa [a,NatState.put] using frameR
    have a9 : a.mem 9=n := by simpa [a,NatState.put] using count
    have a60 : a.mem 60=cursor := by simp [a,NatState.put]
    have write : BEval R (.store cell (reg 60+reg 9)) a 1 d := by
      have addr:=atCell a a63 room
      have outside : 128 ≤ cell.eval a.mem := by rw [addr.1];omega
      have index : (reg 60+reg 9).eval a.mem=cursor+n := by change a.mem 60+a.mem 9=_;rw [a60,a9]
      have check : (reg 60+reg 9).small R a.mem :=
        ⟨⟨Or.inl (by decide),a60.symm ▸ (by omega : cursor < R)⟩,Or.inl (by decide),a9.symm ▸ (by omega : n < R)⟩
      have full : BEval R (.store cell (reg 60+reg 9)) a 1 (a.put (cell.eval a.mem) ((reg 60+reg 9).eval a.mem)) :=
        .store addr.2 (Or.inr outside) check
      simpa only [addr.1,index] using full
    exact ⟨d,.seq read (.seq write (.skip _)),by simp [d,a,NatState.put,Function.update_of_ne (by omega : 60≠frame+52)],
      by simp [d,NatState.put],rfl,rfl,fun _ ne60 neC=>by simp [d,a,NatState.put,Function.update_of_ne ne60,Function.update_of_ne neC]⟩
  · dsimp [program,cmds,cell,NativeErrataCallFrame.address,Cmd.room,Expr.need]
    decide
