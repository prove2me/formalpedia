-- Prove2me | Definitions.hex_d4.hex_eb.Def_SscPacketGateRun
-- name    : SscPacketGateRun
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:08:24.856534+00:00
-- url     : https://prove2.me/theorems/d4eb5d90-6121-5ce1-b0d1-39b50a3635e2
-- title:
--   Correctness of accumulation
-- statement:
--   Completed assignments contribute precisely their signed product.

import Definitions.hex_ef.hex_14.Def_SscPacketGate

namespace Ssc.D1.PacketGate

open WordCode WordCode.Block WordRing WordPlan CoefficientProgram PacketTerm

theorem run {v w m A R} [CommRing R] (K : Kernel v) (params : Store v) (ops : RingCode A) (codec : TapeCodec A)
    (valid : Implements K params ops codec.write) (one : A) (bits : List Bool) (read : A→R)
    (algebra : ops.Correct read) (inj : Function.Injective read) (xs : List ℕ) (acc sum : A) (s : Store ((v+32)+24))
    (frame : Frame (w:=w) (m:=m) K params ops codec one bits s)
    (raw : s (aux v 2)=TargetDebit.encoding xs) (len : xs.length=m) (cap : (s (aux v 4)).length=m+1)
    (prior : s (aux v 18)=codec.write sum) (term : s (aux v 3)=codec.write acc) :
    let t := (PacketGate.program K).proc.result s
    Frame (w:=w) (m:=m) K params ops codec one bits t ∧ t (pub v 0)=s (pub v 0) ∧
    t (aux v 18)=codec.write (ops.add sum (PacketSweep.score ops (xs,acc))) := by
  let a := (Allocation.place (aux v) test).proc.result s
  have fixed_ (j : Fin (v+32)) : a (core v j)=s (core v j) := coreSame test s j
  have f : Frame (w:=w) (m:=m) K params ops codec one bits a :=
    ⟨fun j hj=>(fixed_ _).trans (frame.config j hj),(fixed_ _).trans frame.args,(congrArg List.length (fixed_ _)).trans frame.width,
      (fixed_ _).trans frame.zero,(fixed_ _).trans frame.unit,(congrArg List.length (fixed_ _)).trans frame.modes⟩
  have side (j : Fin 24) : a (aux v j)=test.proc.result (s ∘ aux v) j := Allocation.atPort (aux v) s _ j
  have test_ : a (aux v 2)=[] ↔ PacketSweep.accepted xs=true := by rw [side 2]; exact tested _ xs m raw len cap
  have old : a (aux v 18)=codec.write sum := (side 18).trans ((test.frame 18 (by decide) _).trans prior)
  have product_ : a (aux v 3)=codec.write acc := (side 3).trans ((test.frame 3 (by decide) _).trans term)
  change Frame (w:=w) (m:=m) K params ops codec one bits ((choose K).proc.result a) ∧
    (choose K).proc.result a (pub v 0)=s (pub v 0) ∧ (choose K).proc.result a (aux v 18)=_
  by_cases yes : PacketSweep.accepted xs=true
  · have path : (choose K).proc.result a=(add K).proc.result a := by simp [choose,branch,Proc.choose,test_.mpr yes]
    rw [path]
    obtain ⟨h,c,x⟩ := addRun K params ops codec valid one bits a f sum acc old product_
    exact ⟨h,c.trans (fixed_ _),by simpa only [PacketSweep.score,yes,if_true] using x⟩
  · have nonempty : a (aux v 2)≠[] := fun h=>yes (test_.mp h)
    obtain ⟨b,bs,eq⟩ := List.exists_cons_of_ne_nil nonempty
    have path : (choose K).proc.result a=a := by cases b <;> simp [choose,branch,Proc.choose,skip,eq]
    rw [path]
    have neutral : ops.add sum ops.zero=sum := inj (by rw [algebra.2.1,algebra.1,add_zero])
    exact ⟨f,fixed_ _,by simpa only [PacketSweep.score,if_neg yes,neutral] using old⟩

end Ssc.D1.PacketGate


