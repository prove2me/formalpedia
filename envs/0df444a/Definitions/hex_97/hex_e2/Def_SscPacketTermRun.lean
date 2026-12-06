-- Prove2me | Definitions.hex_97.hex_e2.Def_SscPacketTermRun
-- name    : SscPacketTermRun
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:07:12.418256+00:00
-- url     : https://prove2.me/theorems/97e254bd-a5dc-52d6-a375-cc864a86a2f9
-- title:
--   Semantics of one term
-- statement:
--   Reading a signed row preserves the packet header and yields its selected weight.

import Definitions.hex_e8.hex_ee.Def_SscPacketTerm

namespace Ssc.D1.PacketTerm

open WordCode WordCode.Block WordRing WordPlan CoefficientProgram

theorem loaded {v w m A} (K : Kernel v) (params : Store v) (ops : RingCode A) (codec : TapeCodec A)
    (one : A) (bits digit tail : List Bool) (xs : List ℕ) (s : Store ((v+32)+24))
    (f : Frame (w:=w) (m:=m) K params ops codec one bits s)
    (raw : s (aux v 0)=digit++tail) (width : (s (aux v 1)).length=digit.length)
    (cap : (s (aux v 4)).length=m+1) (target : s (aux v 2)=TargetDebit.encoding xs) (size : xs.length=m) :
    let n := min (m+1) (bitsValue digit)
    let t := (loadChoice v).proc.result s
    PacketRowMachine.Frame (w:=w) K params ops codec.write one bits (pick m (PacketDigit.termIndex xs n)) (t ∘ core v) ∧
    t (pub v 0)=s (pub v 0) ∧ t (aux v 0)=tail ∧ t (aux v 2)=TargetDebit.encoding (PacketDigit.pay xs n).1 ∧
    t (aux v 13)=[(PacketDigit.pay xs n).2] ∧ t (aux v 3)=s (aux v 3) := by
  let n := min (m+1) (bitsValue digit)
  let ix := PacketDigit.termIndex xs n
  let a := (Allocation.place (aux v) PacketDigit.program).proc.result s
  let t := (assign (pub v 9) (aux v 16)).proc.result a
  have effect := PacketDigit.effect (s ∘ aux v) digit tail xs (m+1) raw width cap target
  obtain ⟨rem_,payment,good,num⟩ := effect
  have at_ (j : Fin 24) : a (aux v j)=PacketDigit.program.proc.result (s ∘ aux v) j := Allocation.atPort _ _ _ _
  have same (j : Reg) (ne : j≠9) : t (pub v j)=s (pub v j) :=
    (Function.update_of_ne ((pub v).injective.ne ne) _ _).trans (coreSame PacketDigit.program s (publicPort v j))
  have ext (j : Fin 24) : t (aux v j)=a (aux v j) := Function.update_of_ne (auxPub j 9) .. 
  have settle (j : Fin v) : t (core v (internal v j))=s (core v (internal v j)) :=
    (Function.update_of_ne ((core v).injective.ne (ip j 9)) _ _).trans (coreSame PacketDigit.program s _)
  have count : ix≤m := (choiceBound xs n).trans_eq size
  have code : t (pub v 9)=List.replicate ix true :=
    (copyValue (pub v 9) (aux v 16) a).trans ((at_ 16).trans num)
  have val : (t (pub v 9)).length=PacketRowMachine.choice (pick m ix) := by rw [code,List.length_replicate,pickValue count]
  have h : PacketRowMachine.Frame (w:=w) K params ops codec.write one bits (pick m ix) (t ∘ core v) :=
    ⟨fun j hj=>(settle j).trans (f.config j hj),(same 1 (by decide)).trans f.args,
      (congrArg List.length (same 2 (by decide))).trans f.width,(same 3 (by decide)).trans f.zero,
      (same 8 (by decide)).trans f.unit,val,(congrArg List.length (same 10 (by decide))).trans f.modes⟩
  exact ⟨h,same 0 (by decide),(ext 0).trans ((at_ 0).trans rem_),(ext 2).trans ((at_ 2).trans payment),
    (ext 13).trans ((at_ 13).trans good),(ext 3).trans ((at_ 3).trans (PacketDigit.program.frame 3 (by decide) _))⟩

theorem scaleRun {v w m A} (K : Kernel v) (params : Store v) (ops : RingCode A) (codec : TapeCodec A)
    (valid : Implements K params ops codec.write) (one : A) (bits : List Bool) (i : Option (Fin m)) (s : Store ((v+32)+24))
    (f : PacketRowMachine.Frame (w:=w) K params ops codec.write one bits i (s ∘ core v))
    (ok : Bool) (acc x : A) (flag : s (aux v 13)=[ok]) (current : s (aux v 3)=codec.write acc)
    (value : s (pub v 12)=codec.write x) :
    let z := (scale K).proc.result s
    Frame (w:=w) (m:=m) K params ops codec one bits z ∧ z (pub v 0)=s (pub v 0) ∧
    (∀ j : Fin 24,j≠3→z (aux v j)=s (aux v j)) ∧ z (aux v 3)=codec.write (if ok then ops.mul acc x else ops.zero) := by
  have sel := WordArithmetic.selectRun (aux v 13) (factor K) s ok [] flag
  change (scale K).proc.result s=(factor K ok).proc.result s at sel
  dsimp only; rw [sel]
  cases ok with
  | false =>
    let t := (assign (aux v 3) (pub v 3)).proc.result s
    have same (j : Fin (v+32)) : t (core v j)=s (core v j) := Function.update_of_ne (ca j 3) ..
    have env : Frame (w:=w) (m:=m) K params ops codec one bits t :=
      ⟨fun j hj=>(same _).trans (f.config j hj),(same _).trans f.args,(congrArg List.length (same _)).trans f.width,
        (same _).trans f.zero,(same _).trans f.unit,(congrArg List.length (same _)).trans f.modes⟩
    exact ⟨env,same _,fun j ne=>Function.update_of_ne ((aux v).injective.ne ne) ..,
      (copyValue (aux v 3) (pub v 3) s).trans f.zero⟩
  | true =>
    let a := (assign (pub v 19) (aux v 3)).proc.result s
    let cmd := Cmd.ring .mul 19 19 12
    let b := (Allocation.place (core v) (call K cmd)).proc.result a
    let t := (assign (aux v 3) (pub v 19)).proc.result b
    have pre (j : Reg) (ne : j≠19) : a (pub v j)=s (pub v j) := Function.update_of_ne ((pub v).injective.ne ne) ..
    have envA : Agrees K.settings ((a ∘ core v) ∘ internal v) params := fun j hj=>
      (Function.update_of_ne ((core v).injective.ne (ip j 19)) _ _).trans (f.config j hj)
    have a19 : a (pub v 19)=codec.write acc := (copyValue (pub v 19) (aux v 3) s).trans current
    have rc := runOne K params ops codec.write valid (s:=a ∘ core v) (x:=(a ∘ core v) ∘ publicPort v)
      ⟨fun _=>rfl,envA⟩ (One.ring acc x .mul 19 19 12 a19 ((pre 12 (by decide)).trans value))
    have at_ (j : Fin (v+32)) : b (core v j)=(call K cmd).proc.result (a ∘ core v) j :=
      Allocation.atPort _ _ _ _
    have post (j : Fin (v+32)) : t (core v j)=b (core v j) := Function.update_of_ne (ca j 3) ..
    have same (j : Reg) (ne : j≠19) : t (pub v j)=s (pub v j) :=
      (post _).trans ((at_ _).trans (((call K cmd).frame _ (by rw [callWrites]; exact ne) _).trans (pre j ne)))
    have env : Frame (w:=w) (m:=m) K params ops codec one bits t :=
      ⟨fun j hj=>(post _).trans ((at_ _).trans (rc.settings j hj)),(same 1 (by decide)).trans f.args,
        (congrArg List.length (same 2 (by decide))).trans f.width,(same 3 (by decide)).trans f.zero,
        (same 8 (by decide)).trans f.unit,(congrArg List.length (same 10 (by decide))).trans f.modes⟩
    have others (j : Fin 24) (ne : j≠3) : t (aux v j)=s (aux v j) :=
      (Function.update_of_ne ((aux v).injective.ne ne) _ _).trans
        ((sideSame (call K cmd) a j).trans (Function.update_of_ne (auxPub j 19) _ _))
    have ans : b (pub v 19)=codec.write (ops.mul acc x) := (at_ _).trans ((rc.visible 19).trans (Function.update_self ..))
    exact ⟨env,same 0 (by decide),others,(copyValue (aux v 3) (pub v 19) b).trans ans⟩

end Ssc.D1.PacketTerm


