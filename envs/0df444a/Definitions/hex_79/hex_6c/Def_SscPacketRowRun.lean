-- Prove2me | Definitions.hex_79.hex_6c.Def_SscPacketRowRun
-- name    : SscPacketRowRun
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:06:23.235719+00:00
-- url     : https://prove2.me/theorems/796c64ec-bbd7-54fe-ac0f-7eae69180109
-- title:
--   Streaming the fields of a packet row
-- statement:
--   Proofs track the unread suffix, the selected scalar, and the ring parameters across the port and mode readers.

import Definitions.hex_62.hex_a1.Def_SscPacketRowMachine

namespace Ssc.D1.PacketRowMachine

open WordCode WordCode.Block WordRing WordPlan CoefficientProgram

/-- The two constants and the choice number remain available when the reader advances
to the next row. The mode count and coefficient width belong to the surrounding packet. -/
structure Frame {v w m A} (K : Kernel v) (params : Store v) (ops : RingCode A) (enc : A→List Bool)
    (one : A) (bits : List Bool) (i : Option (Fin m)) (s : Store (v+32)) : Prop where
  config : Agrees K.settings (s ∘ internal v) params
  args : s (publicPort v 1)=bits
  width : (s (publicPort v 2)).length=w
  zero : s (publicPort v 3)=enc ops.zero
  unit : s (publicPort v 8)=enc one
  index : (s (publicPort v 9)).length=choice i
  modes : (s (publicPort v 10)).length=m

def permanent : List Reg := [1,2,3,8,9,10]

theorem transfer {v w m A} {K : Kernel v} {params : Store v} {ops : RingCode A} {enc : A→List Bool}
    {one : A} {bits : List Bool} {i : Option (Fin m)} {s t : Store (v+32)}
    (f : Frame (w:=w) K params ops enc one bits i s) (agree : Agrees K.settings (t ∘ internal v) params)
    (keep : ∀ j∈permanent,t (publicPort v j)=s (publicPort v j)) :
    Frame (w:=w) K params ops enc one bits i t :=
  ⟨agree,(keep 1 (by decide)).trans f.args,(congrArg List.length (keep 2 (by decide))).trans f.width,
    (keep 3 (by decide)).trans f.zero,(keep 8 (by decide)).trans f.unit,
    (congrArg List.length (keep 9 (by decide))).trans f.index,(congrArg List.length (keep 10 (by decide))).trans f.modes⟩

theorem readForm {v w m A R} [CommRing R] (K : Kernel v) (params : Store v) (ops : RingCode A) (codec : TapeCodec A)
    (valid : Implements K params ops codec.write) (fixed : ∀ z,(codec.write z).length=w) (one : A)
    (read : A→R) (alg : ops.Correct read) (inj : Function.Injective read)
    (bits tail : List Bool) (r : PacketRow A m) (i : Option (Fin m)) (s : Store (v+32))
    (frame : Frame (w:=w) K params ops codec.write one bits i s)
    (input : s (publicPort v 0)=(TapeCodec.row codec m).write r++tail) :
    let t := (pre K).proc.result s
    Frame (w:=w) K params ops codec.write one bits i t ∧
    t (publicPort v 0)=(codec.vector m).write r.modes++tail ∧ t (publicPort v 11)=[bits[r.selectorPort]?.getD false] ∧
    t (publicPort v 4)=codec.write (ops.formAt bits r.columns) := by
  let a := (words K selector).proc.result s
  let t := (FormMachine.program K).proc.result a
  let suffix := (codec.vector m).write r.modes++tail
  have rc := wordRun K params ops codec.write valid selector s frame.config
  have keep (j : Reg) (h : j∈permanent) : a (publicPort v j)=s (publicPort v j) := by
    apply (words K selector).frame
    rw [wordWrites]; simp [permanent,selector] at h ⊢; aesop
  have mid := transfer frame rc.settings keep
  have raw : (s ∘ publicPort v) 0 = TapeCodec.natural.write r.selectorPort++((TapeCodec.form codec).write r.columns++suffix) := by
    simpa [suffix,TapeCodec.row,TapeCodec.contramap,TapeCodec.pair,List.append_assoc] using input
  obtain ⟨rd,bit⟩ := selectorView (s ∘ publicPort v) r.selectorPort _ raw
  have state := FormMachine.run K params ops codec valid fixed bits suffix r.columns a mid.config
    ((rc.visible 0).trans rd) mid.args mid.width mid.zero
  have flag : a (publicPort v 11)=[bits[r.selectorPort]?.getD false] :=
    (rc.visible 11).trans (bit.trans (by change [(s (publicPort v 1))[r.selectorPort]?.getD false]=_; rw [frame.args]))
  have keep2 (j : Reg) (h : j∈permanent) : t (publicPort v j)=a (publicPort v j) := by
    apply formFrame; simp [permanent] at h ⊢; aesop
  have value : r.columns.foldl (FormMachine.update ops bits) ops.zero=ops.formAt bits r.columns := by
    apply inj; simpa [alg.1] using FormMachine.value ops read alg bits r.columns ops.zero
  exact ⟨transfer mid state.env keep2,state.input,(formFrame K a 11 (by decide)).trans flag,state.current.trans (congrArg codec.write value)⟩

theorem fetchMode {v w m A} (K : Kernel v) (params : Store v) (ops : RingCode A) (codec : TapeCodec A)
    (valid : Implements K params ops codec.write) (fixed : ∀ z,(codec.write z).length=w) (one : A)
    (bits tail : List Bool) (c : A) (modes : Vector A m) (i : Option (Fin m)) (s : Store (v+32))
    (frame : Frame (w:=w) K params ops codec.write one bits i s)
    (input : s (publicPort v 0)=(codec.vector m).write modes++tail) (acc : s (publicPort v 4)=codec.write c) :
    let t := (fetch K).proc.result s
    Frame (w:=w) K params ops codec.write one bits i t ∧ t (publicPort v 0)=tail ∧
    t (publicPort v 11)=s (publicPort v 11) ∧ t (publicPort v 12)=codec.write (component (c,modes) i) := by
  let a := (words K prepare).proc.result s
  let t := (Allocation.place (slots v) ModePicker.program).proc.result a
  let arg := a ∘ slots v
  have prep := wordRun K params ops codec.write valid prepare s frame.config
  obtain ⟨which,how,fallback⟩ := prepared (s ∘ publicPort v)
  have keep1 (j : Reg) (h : j∉([13,15,12]:List Reg)) : a (publicPort v j)=s (publicPort v j) := by
    apply (words K prepare).frame; rw [wordWrites]; simpa [prepare] using h
  let xs := modes.toList.map codec.write
  have src : arg 0=xs.flatten++tail := by
    change a (publicPort v 0)=_; rw [keep1 0 (by decide),input]
    simp [xs,TapeCodec.vector,List.flatten_eq_flatMap,List.flatMap_map]
  have cnt : (arg 3).length=xs.length := by
    change (a (publicPort v 15)).length=_
    exact (congrArg List.length ((prep.visible 15).trans how)).trans (frame.modes.trans (by simp [xs]))
  have width : ∀x∈xs,x.length=(arg 1).length := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    change _=(a (publicPort v 2)).length; rw [keep1 2 (by decide),fixed y,frame.width]
  have ⟨remaining,selected⟩ := ModePicker.run xs tail arg src cnt width
  have at_ (j : Fin 8) : t (slots v j)=ModePicker.program.proc.result arg j :=
    Allocation.atPort (slots v) a (ModePicker.program.proc.result arg) j
  have preserve (j : Reg) (h : j∉([0,13,15,12,14,16,17]:List Reg)) :
      t (publicPort v j)=a (publicPort v j) := by
    by_cases eq : j=2
    · subst j; exact (at_ 1).trans (ModePicker.program.frame 1 (by decide) arg)
    · apply Allocation.away
      rintro ⟨x,hx⟩
      have hit : indices x=j := (publicPort v).injective hx
      fin_cases x <;> simp [indices] at hit <;> subst j <;> simp_all
  have params' : Agrees K.settings (t ∘ internal v) params := by
    intro j hj
    have same : t (internal v j)=a (internal v j) := Allocation.away (slots v) a _ _ (by
      rintro ⟨x,h⟩; exact pi (indices x) j h)
    exact same.trans (prep.settings j hj)
  have each (j : Reg) (h : j∈permanent) : t (publicPort v j)=s (publicPort v j) := by
    have p₁ : j∉([0,13,15,12,14,16,17]:List Reg) := by simp [permanent] at h ⊢; aesop
    have p₂ : j∉([13,15,12]:List Reg) := by simp [permanent] at h ⊢; aesop
    exact (preserve j p₁).trans (keep1 j p₂)
  have idx : (arg 2).length=choice i := (congrArg List.length ((prep.visible 13).trans which)).trans frame.index
  have cv : arg 4=codec.write c := ((prep.visible 12).trans fallback).trans acc
  have ans : t (publicPort v 12)=codec.write (component (c,modes) i) := by
    change t (slots v 4)=_
    rw [at_ 4,selected,idx,cv]; exact chosen codec modes c i
  exact ⟨transfer frame params' each,(at_ 0).trans remaining,(preserve 11 (by decide)).trans (keep1 11 (by decide)),ans⟩

end Ssc.D1.PacketRowMachine


