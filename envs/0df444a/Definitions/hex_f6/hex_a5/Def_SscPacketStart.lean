-- Prove2me | Definitions.hex_f6.hex_a5.Def_SscPacketStart
-- name    : SscPacketStart
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:09:50.670973+00:00
-- url     : https://prove2.me/theorems/f6a56dc1-d65d-5d23-ba52-1454b610f6be
-- title:
--   Initialize and finish packet evaluation
-- statement:
--   The finite programs distribute parsed fields and complete evaluation with the original source list.

import Definitions.hex_45.hex_65.Def_SscPacketFields
import Definitions.hex_59.hex_c0.Def_SscPacketCounter
import Definitions.hex_13.hex_59.Def_SscSourceRun

namespace Ssc.D1.PacketStart

open WordCode WordCode.Block WordCode.Resources WordRing WordPlan CoefficientProgram PacketTerm PacketCallback

def side (v : ℕ) := (aux v).trans (bank v)
def lane (v : ℕ) := (core v).trans (bank v)
def opening (v : ℕ) : Block (Scope v) := seq (assign (side v 0) (bank v (pub v 0))) (assign (side v 1) (bank v (pub v 10)))
def save (v : ℕ) : Block (Scope v) := series [
  assign (fixedPort v 0) (side v 0),assign (fixedPort v 1) (side v 2),assign (fixedPort v 2) (side v 17),
  assign (fixedPort v 3) (side v 19),assign (side v 18) (bank v (pub v 3))]
def setup (v : ℕ) := seq (opening v) (seq (Allocation.place (side v) PacketFields.program) (save v))
def finish {v} (K : Kernel v) := seq (assign (bank v (pub v 20)) (side v 18)) (Allocation.place (lane v) (SourceMachine.program K))

theorem setupPoly (v : ℕ) : Poly (setup v) := by
  have saved : Poly (save v) := series_poly _ (by intro x h; simp at h; rcases h with rfl|rfl|rfl|rfl|rfl <;> exact assign_poly _ _)
  exact poly_seq (poly_seq (assign_poly _ _) (assign_poly _ _)) (poly_seq (Allocation.polynomial _ PacketFields.polynomial) saved)

theorem finishPoly {v} (K : Kernel v) : Poly (finish K) := poly_seq (assign_poly _ _) (Allocation.polynomial _ (SourceMachine.polynomial K))

theorem openWords {v} (s : Store (Scope v)) :
    let a := (opening v).proc.result s
    a (side v 0)=s (bank v (pub v 0)) ∧ a (side v 1)=s (bank v (pub v 10)) := by
  simp [opening,seq,assign,side,pub,Function.update_apply]

theorem saved {v} (s : Store (Scope v)) :
    let a := (save v).proc.result s
    a (fixedPort v 0)=s (side v 0) ∧ a (fixedPort v 1)=s (side v 2) ∧ a (fixedPort v 2)=s (side v 17) ∧
    a (fixedPort v 3)=s (side v 19) ∧ a (side v 18)=s (bank v (pub v 3)) ∧ a (side v 1)=s (side v 1) ∧
    a (side v 4)=s (side v 4) := by
  simp [save,series,seq,assign,skip,side,pub,Function.update_apply]

theorem untouched {v} (s : Store (Scope v)) (j : Fin (v+32)) : (setup v).proc.result s (lane v j)=s (lane v j) := by
  apply (setup v).frame
  simp [setup,opening,save,series,seq,assign,skip,side,lane,pub,Allocation.place,Finset.mem_map]

theorem beforeSave {v} (s : Store (Scope v)) (j : Fin (v+32)) :
    (Allocation.place (side v) PacketFields.program).proc.result ((opening v).proc.result s) (lane v j)=s (lane v j) := by
  let a := (opening v).proc.result s
  have dis : ¬∃i,side v i=lane v j := by simp [side,lane]
  exact (Allocation.away (side v) a (PacketFields.program.proc.result (a ∘ side v)) _ dis).trans
    ((opening v).frame _ (by simp [opening,seq,assign,side,lane]) s)

def suffix {A m} (c : TapeCodec A) (T : PacketTable A m) (rest : List Bool) :=
  ((TapeCodec.natural.pair (TapeCodec.form c)).list).write T.sources++rest

theorem targetList {m} (t : Vector ℕ m) : t.toList=List.ofFn t.get := by
  apply List.ext_getElem
  · simp
  · intro i h h'; simp [Vector.get]

theorem fields {v w m A} (K : Kernel v) (params : Store v) (ops : RingCode A) (c : TapeCodec A)
    (one : A) (bits rest : List Bool) (T : PacketTable A m) (s : Store (Scope v))
    (f : Frame (w:=w) (m:=m) K params ops c one bits (s ∘ bank v))
    (raw : s (bank v (pub v 0))=(TapeCodec.packet c m).write T++rest) :
    let width := Nat.clog 2 (m+1)
    let t := (setup v).proc.result s
    PacketCounter.Header (w:=w) K params ops c one bits (suffix c T rest) T.rows T.target.get width t ∧
    t (fixedPort v 3)=List.replicate (T.rows.length*width) false ∧ t (side v 18)=c.write ops.zero := by
  let a := (opening v).proc.result s
  let b := (Allocation.place (side v) PacketFields.program).proc.result a
  let t := (save v).proc.result b
  let xs := List.ofFn T.target.get
  let tail := T.rows.flatMap (TapeCodec.row c m).write++suffix c T rest
  have xlen : xs.length=m := by simp [xs]
  have repr : (a ∘ side v) 0=TargetDebit.encoding xs++(TapeCodec.natural.write T.rows.length++tail) := by
    change a (side v 0)=_; rw [show a (side v 0)=s (bank v (pub v 0)) from (openWords s).1,raw]
    simp [xs,tail,suffix,TapeCodec.packet,TapeCodec.contramap,TapeCodec.pair,TapeCodec.vector,TapeCodec.list,
      TargetDebit.encoding,List.append_assoc,targetList]
  have size : ((a ∘ side v) 1).length=xs.length := (congrArg List.length (openWords s).2).trans (f.modes.trans xlen.symm)
  have parsed := PacketFields.run (a ∘ side v) xs T.rows.length tail repr size
  simp only [xlen] at parsed
  obtain ⟨cursor,target,rows,precision,zeros,bound⟩ := parsed
  obtain ⟨p0,p1,p2,p3,p18,pw,pc⟩ := saved b
  have at_ (j : Reg) : b (side v j)=PacketFields.program.proc.result (a ∘ side v) j := Allocation.atPort (side v) a _ j
  have fixed_ (j : Fin (v+32)) : t (lane v j)=s (lane v j) := untouched s j
  have frame : Frame (w:=w) (m:=m) K params ops c one bits (t ∘ bank v) :=
    ⟨fun j hj=>(fixed_ _).trans (f.config j hj),(fixed_ _).trans f.args,(congrArg List.length (fixed_ _)).trans f.width,
      (fixed_ _).trans f.zero,(fixed_ _).trans f.unit,(congrArg List.length (fixed_ _)).trans f.modes⟩
  have num : t (fixedPort v 2)=List.replicate T.rows.length true := p2.trans ((at_ 17).trans rows)
  have width : t (side v 1)=List.replicate (Nat.clog 2 (m+1)) false := pw.trans ((at_ 1).trans precision)
  have limit : (t (side v 4)).length=m+1 := (congrArg List.length (pc.trans (at_ 4))).trans bound
  have start : t (side v 18)=c.write ops.zero := p18.trans ((beforeSave s (publicPort v 3)).trans f.zero)
  exact ⟨⟨frame,p0.trans ((at_ 0).trans cursor),p1.trans ((at_ 2).trans target),
    (congrArg List.length num).trans (by simp),(congrArg List.length width).trans (by simp),limit⟩,
    p3.trans ((at_ 19).trans zeros),start⟩

end Ssc.D1.PacketStart


