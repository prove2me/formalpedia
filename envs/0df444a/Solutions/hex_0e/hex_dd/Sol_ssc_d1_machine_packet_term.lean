-- Prove2me | solution 1 for ssc_d1_machine_packet_term
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:07:34.946572+00:00
-- url     : https://prove2.me/submissions/3efcfd1a-c4ec-4acf-b60f-53811ca6d01e

import Definitions.hex_97.hex_e2.Def_SscPacketTermRun
import Theorems.hex_c7.hex_2f.Thm_ssc_d1_machine_packet_row

open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.Block Ssc.D1.WordRing Ssc.D1.WordPlan Ssc.D1.CoefficientProgram
open Ssc.D1.PacketTerm

/-- Consume one physical choice field and one packet row, debit the encoded exponent and
multiply the contribution. An unavailable exponent or an out-of-range mode gives zero. -/
theorem solution {v w m : ℕ} {A R : Type} [CommRing R] (K : Kernel v)
    (params : Store v) (ops : RingCode A) (codec : TapeCodec A) (one : A)
    (valid : Implements K params ops codec.write) (fixed : ∀ z,(codec.write z).length=w)
    (read : A→R) (alg : ops.Correct read) (inj : Function.Injective read)
    (bits rest digit suffix : List Bool) (r : PacketRow A m) (xs : List ℕ) (acc : A) (s : Store ((v+32)+24))
    (frame : Frame (w:=w) (m:=m) K params ops codec one bits s)
    (input : s (pub v 0)=(TapeCodec.row codec m).write r++rest)
    (raw : s (aux v 0)=digit++suffix) (width : (s (aux v 1)).length=digit.length)
    (cap : (s (aux v 4)).length=m+1) (target : s (aux v 2)=TargetDebit.encoding xs)
    (size : xs.length=m) (current : s (aux v 3)=codec.write acc) :
    let value := PacketTerm.update ops one bits (xs,acc) (r,digit)
    let t := (PacketTerm.program K).proc.result s
    Frame (w:=w) (m:=m) K params ops codec one bits t ∧ t (pub v 0)=rest ∧ t (aux v 0)=suffix ∧
    t (aux v 2)=TargetDebit.encoding value.1 ∧ t (aux v 3)=codec.write value.2 := by
  let a := (loadChoice v).proc.result s
  let b := (PacketTerm.row K).proc.result a
  let t := (scale K).proc.result b
  let n := min (m+1) (bitsValue digit)
  let i := pick m (PacketDigit.termIndex xs n)
  let ok := (PacketDigit.pay xs n).2
  obtain ⟨env,hdr,tail_,payment,flag,keepAcc⟩ := loaded K params ops codec one bits digit suffix xs s frame raw width cap target size
  have rowOk := ssc_d1_machine_packet_row K params ops codec one valid fixed read alg inj bits rest r i (a ∘ core v) env (hdr.trans input)
  have proj : b ∘ core v=(PacketRowMachine.program K).proc.result (a ∘ core v) := projected _ _ _
  rw [←proj] at rowOk
  obtain ⟨next,remain,value⟩ := rowOk
  have same (j : Fin 24) : b (aux v j)=a (aux v j) := sideSame (PacketRowMachine.program K) a j
  obtain ⟨done_,atEnd,side,product_⟩ := scaleRun K params ops codec valid one bits i b next ok acc
    (PacketRowMachine.component (ops.readRow one bits r) i) ((same 13).trans flag) ((same 3).trans (keepAcc.trans current)) value
  exact ⟨done_,atEnd.trans remain,(side 0 (by decide)).trans ((same 0).trans tail_),
    (side 2 (by decide)).trans ((same 2).trans payment),product_⟩
