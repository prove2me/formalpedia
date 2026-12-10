-- Prove2me | solution 1 for DynApproxIdx.Main.native_identify_measured_edit_layer
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:37:40.236432+00:00
-- url     : https://prove2.me/submissions/a7b9af55-f8c4-432d-9f40-79df8e1c9c70

import Definitions.hex_63.hex_e2.Def_DynApproxIdx_Main_NativeEditLayerMeaning
import Theorems.hex_ed.hex_23.Thm_DynApproxIdx_Main_measured_parse_fragment_endpoints
import Theorems.hex_94.hex_0e.Thm_DynApproxIdx_Main_measured_sequence_splice
import Theorems.hex_40.hex_10.Thm_DynApproxIdx_Main_measured_recompression_edit
import Theorems.hex_f3.hex_79.Thm_DynApproxIdx_Main_native_fixed_scale_parse_row_commit
open DynBrooks DynApproxIdx.Main NativeExecuteEditLayer NativeFinishEditPatch MeasuredSequence MeasuredParseEndpoints NativeEditLayerMeaning
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000

private theorem cutRows (op : FragmentPass) (t : Seq ParseSymbol Info) (sound : Sound (ops op) t) (i : ℕ) :
    let x:=divide (ops op) t i
    Sound (ops op) x.2 ∧ flatten x.2=(flatten t).drop i := by
  have merge:∀ a b,info op (a++b)=(ops op).combine (info op a) (info op b) :=
    (measured_parse_fragment_endpoints op t sound i).2.2.1
  cases t with
  | none => exact ⟨by simp [Sound,divide],by simp [divide,flatten]⟩
  | some a =>
    have good : Good (ops op) a.height a := sound a (by simp)
    obtain ⟨_,_,_,_,_,x⟩:= (measured_sequence_splice ParseSymbol Info (ops op) (info op) (fun _=>rfl) merge).2 a.height a good
    exact ⟨(x i).2.1,by simpa only [divide,flatten,Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil] using (x i).2.2.2.1⟩

theorem solution : NativeEditLayerMeaning.Spec := by
  intro p edit link a t step
  obtain ⟨sound,front,cut,pOld,pNew,oldLen,remove,repl⟩:=link
  change flatten t=NativeEditFringes.sequence p.decode (DualPatchFringes.form p.current.original) at front
  let z:=divide (ops p.op) t edit.start
  have pre : get z.1=info p.op p.pre := by
    have g := (measured_parse_fragment_endpoints p.op t sound edit.start).2.2.2.2.1
    have h : (flatten t).take edit.start=p.pre := by simp only [Plan.pre,front,cut]
    exact g.trans (congrArg (info p.op) h)
  obtain ⟨sub,drop⟩:=cutRows p.op t sound edit.start
  have suf : get (divide (ops p.op) z.2 edit.old.length).2=info p.op p.suf := by
    have g := (measured_parse_fragment_endpoints p.op z.2 sub edit.old.length).2.2.2.2.2.1
    have h : (flatten z.2).drop edit.old.length=p.suf := by
      change flatten z.2=(flatten t).drop edit.start at drop
      simp only [Plan.suf,drop,List.drop_drop,front,cut,oldLen,Nat.add_comm]
    exact g.trans (congrArg (info p.op) h)
  have exactPatch : p.patch=step.2 := by
    change LocalParseSplice.lift p.op _ _ p.beforeTokens p.afterTokens = LocalParseSplice.lift p.op (get z.1) (get (divide (ops p.op) z.2 edit.old.length).2) edit.old edit.new
    rw [pre,suf,pOld,pNew]
  have relabel := (native_fixed_scale_parse_row_commit a.mode a.arena a.pass a.layers a.table a.top a.U a.source a.row a.original a.cut a.remove
    a.widths a.sides a.rows a.old).2.2.2 p.op p.decode
  have exactLayer : asMeasured p a.result=step.1 := by
    change asMeasured p a.result=splice (ops p.op) t edit.start edit.old.length (LocalParseSplice.fromList p.op edit.new)
    change asMeasured p a.result=splice (ops p.op) t a.cut a.remove (LocalParseSplice.fromList p.op (a.rows.map (fun r=>p.decode r.2))) at relabel
    rwa [cut,remove,repl] at relabel
  refine ⟨exactPatch,exactLayer,?_⟩
  intro x y app eq
  have repr : LocalParseSplice.represents [(p.op,t)] x := ⟨sound,eq.symm,trivial⟩
  obtain ⟨_,_,apply,_,bound⟩:=measured_recompression_edit [(p.op,t)] x y edit repr app
  have cm : LocalParseSplice.deltas [(p.op,t)] edit = [(edit.old.length,edit.new.length),(step.2.old.length,step.2.new.length)] := rfl
  have b := bound 1 (by rw [cm];change (1:ℕ)<2;decide)
  change step.2.old.length ≤ edit.old.length+2*1 ∧ step.2.new.length ≤ edit.new.length+2*1 at b
  rw [←exactPatch] at b
  have b' : p.patch.old.length ≤ edit.old.length+2 ∧ p.patch.new.length ≤ edit.new.length+2 := by
    simpa only [Nat.mul_one] using b
  have output : ((LocalParseSplice.update [(p.op,t)] edit).2)=p.patch := exactPatch.symm
  exact ⟨b'.1,b'.2,by simpa [output,IndexedFragmentKeys.topLayer] using apply⟩
