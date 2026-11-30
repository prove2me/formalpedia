-- Prove2me | solution 1 for TaoFivePrimes.rh_high_height_contour_actual_input_upper_zero_k00_slice01
-- status  : ACCEPTED   (prove)
-- author  : @raresbuhai
-- created : 2026-10-15T11:04:47.774028+00:00
-- url     : https://prove2.me/submissions/3cfd45d9-aac3-4910-9d77-b8536af2eec1

import Mathlib
import Definitions.hex_d6.hex_23.Def_TaoFivePrimes_RHHighContourVector
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_b5.hex_84.Def_TaoFivePrimes_RHHighContourInputRUpperZeroK00
import Definitions.hex_8c.hex_24.Def_TaoFivePrimes_RHHighContourInputIUpperZeroK00
import Definitions.hex_11.hex_73.Def_TaoFivePrimes_RHHighContourSpectrumUpperZeroK00
namespace RHHighSparseSliceRHHighContourActualInputUpperZeroK00B01
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace RHHighSequentialContourInput
noncomputable def check (v : List Nat) (start : Nat) : List Nat→List Nat→Bool
  | [],[] => true
  | r::rs,i::is => decide (RHHighContourVector.raw v RHHighFFTArithmeticBase.chirp start=
      ((r:Int)-2^166,(i:Int)-2^166) ∧ r≤2^167 ∧ i≤2^167) && check v (start+1) rs is
  | _,_ => false
lemma sound (v rs is : List Nat) (start j : Nat) (hj:j< rs.length)
    (h:check v start rs is=true) :
    RHHighContourVector.raw v RHHighFFTArithmeticBase.chirp (start+j)=
      ((((rs[j]?).getD 0:Nat):Int)-2^166,(((is[j]?).getD 0:Nat):Int)-2^166) ∧
      ((rs[j]?).getD 0)≤2^167 ∧ ((is[j]?).getD 0)≤2^167 := by
  induction rs generalizing start j is with
  | nil => simp at hj
  | cons r rs ih =>
    cases is with
    | nil => simp [check] at h
    | cons i is =>
      simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
      cases j with
      | zero => simpa only [Nat.add_zero,List.getElem?_cons_zero,Option.getD_some] using h.1
      | succ j =>
        have hh:=ih is (start+1) j (by simpa using hj) h.2
        simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,List.getElem?_cons_succ] using hh
end RHHighSequentialContourInput
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
open RHHighSequentialContourInput
noncomputable def v : List Nat := RHHighContourSpectrumUpperZeroK00.rows.flatten
noncomputable def rr (c : Nat) : List Nat := (((RHHighContourInputRUpperZeroK00.rows[1]?).getD []).drop (16*c)).take 16
noncomputable def ii (c : Nat) : List Nat := (((RHHighContourInputIUpperZeroK00.rows[1]?).getD []).drop (16*c)).take 16
theorem checked00 : check v 512
 ((RHHighContourInputRUpperZeroK00.row01.drop 0).take 16) ((RHHighContourInputIUpperZeroK00.row01.drop 0).take 16)=true ∧
 ((RHHighContourInputRUpperZeroK00.row01.drop 0).take 16).length=16 := by decide +kernel
theorem checked01 : check v 528
 ((RHHighContourInputRUpperZeroK00.row01.drop 16).take 16) ((RHHighContourInputIUpperZeroK00.row01.drop 16).take 16)=true ∧
 ((RHHighContourInputRUpperZeroK00.row01.drop 16).take 16).length=16 := by decide +kernel
theorem checked02 : check v 544
 ((RHHighContourInputRUpperZeroK00.row01.drop 32).take 16) ((RHHighContourInputIUpperZeroK00.row01.drop 32).take 16)=true ∧
 ((RHHighContourInputRUpperZeroK00.row01.drop 32).take 16).length=16 := by decide +kernel
theorem checked03 : check v 560
 ((RHHighContourInputRUpperZeroK00.row01.drop 48).take 16) ((RHHighContourInputIUpperZeroK00.row01.drop 48).take 16)=true ∧
 ((RHHighContourInputRUpperZeroK00.row01.drop 48).take 16).length=16 := by decide +kernel
theorem checked04 : check v 576
 ((RHHighContourInputRUpperZeroK00.row01.drop 64).take 16) ((RHHighContourInputIUpperZeroK00.row01.drop 64).take 16)=true ∧
 ((RHHighContourInputRUpperZeroK00.row01.drop 64).take 16).length=16 := by decide +kernel
theorem checked05 : check v 592
 ((RHHighContourInputRUpperZeroK00.row01.drop 80).take 16) ((RHHighContourInputIUpperZeroK00.row01.drop 80).take 16)=true ∧
 ((RHHighContourInputRUpperZeroK00.row01.drop 80).take 16).length=16 := by decide +kernel
theorem checked06 : check v 608
 ((RHHighContourInputRUpperZeroK00.row01.drop 96).take 16) ((RHHighContourInputIUpperZeroK00.row01.drop 96).take 16)=true ∧
 ((RHHighContourInputRUpperZeroK00.row01.drop 96).take 16).length=16 := by decide +kernel
theorem checked07 : check v 624
 ((RHHighContourInputRUpperZeroK00.row01.drop 112).take 16) ((RHHighContourInputIUpperZeroK00.row01.drop 112).take 16)=true ∧
 ((RHHighContourInputRUpperZeroK00.row01.drop 112).take 16).length=16 := by decide +kernel
theorem checked08 : check v 640
 ((RHHighContourInputRUpperZeroK00.row01.drop 128).take 16) ((RHHighContourInputIUpperZeroK00.row01.drop 128).take 16)=true ∧
 ((RHHighContourInputRUpperZeroK00.row01.drop 128).take 16).length=16 := by decide +kernel
theorem checked09 : check v 656
 ((RHHighContourInputRUpperZeroK00.row01.drop 144).take 16) ((RHHighContourInputIUpperZeroK00.row01.drop 144).take 16)=true ∧
 ((RHHighContourInputRUpperZeroK00.row01.drop 144).take 16).length=16 := by decide +kernel
theorem checked10 : check v 672
 ((RHHighContourInputRUpperZeroK00.row01.drop 160).take 16) ((RHHighContourInputIUpperZeroK00.row01.drop 160).take 16)=true ∧
 ((RHHighContourInputRUpperZeroK00.row01.drop 160).take 16).length=16 := by decide +kernel
theorem checked11 : check v 688
 ((RHHighContourInputRUpperZeroK00.row01.drop 176).take 16) ((RHHighContourInputIUpperZeroK00.row01.drop 176).take 16)=true ∧
 ((RHHighContourInputRUpperZeroK00.row01.drop 176).take 16).length=16 := by decide +kernel
theorem checked12 : check v 704
 ((RHHighContourInputRUpperZeroK00.row01.drop 192).take 16) ((RHHighContourInputIUpperZeroK00.row01.drop 192).take 16)=true ∧
 ((RHHighContourInputRUpperZeroK00.row01.drop 192).take 16).length=16 := by decide +kernel
theorem checked13 : check v 720
 ((RHHighContourInputRUpperZeroK00.row01.drop 208).take 16) ((RHHighContourInputIUpperZeroK00.row01.drop 208).take 16)=true ∧
 ((RHHighContourInputRUpperZeroK00.row01.drop 208).take 16).length=16 := by decide +kernel
theorem checked14 : check v 736
 ((RHHighContourInputRUpperZeroK00.row01.drop 224).take 16) ((RHHighContourInputIUpperZeroK00.row01.drop 224).take 16)=true ∧
 ((RHHighContourInputRUpperZeroK00.row01.drop 224).take 16).length=16 := by decide +kernel
theorem checked15 : check v 752
 ((RHHighContourInputRUpperZeroK00.row01.drop 240).take 16) ((RHHighContourInputIUpperZeroK00.row01.drop 240).take 16)=true ∧
 ((RHHighContourInputRUpperZeroK00.row01.drop 240).take 16).length=16 := by decide +kernel
theorem checked16 : check v 768
 ((RHHighContourInputRUpperZeroK00.row01.drop 256).take 16) ((RHHighContourInputIUpperZeroK00.row01.drop 256).take 16)=true ∧
 ((RHHighContourInputRUpperZeroK00.row01.drop 256).take 16).length=16 := by decide +kernel
theorem checked17 : check v 784
 ((RHHighContourInputRUpperZeroK00.row01.drop 272).take 16) ((RHHighContourInputIUpperZeroK00.row01.drop 272).take 16)=true ∧
 ((RHHighContourInputRUpperZeroK00.row01.drop 272).take 16).length=16 := by decide +kernel
theorem checked18 : check v 800
 ((RHHighContourInputRUpperZeroK00.row01.drop 288).take 16) ((RHHighContourInputIUpperZeroK00.row01.drop 288).take 16)=true ∧
 ((RHHighContourInputRUpperZeroK00.row01.drop 288).take 16).length=16 := by decide +kernel
theorem checked19 : check v 816
 ((RHHighContourInputRUpperZeroK00.row01.drop 304).take 16) ((RHHighContourInputIUpperZeroK00.row01.drop 304).take 16)=true ∧
 ((RHHighContourInputRUpperZeroK00.row01.drop 304).take 16).length=16 := by decide +kernel
theorem checked20 : check v 832
 ((RHHighContourInputRUpperZeroK00.row01.drop 320).take 16) ((RHHighContourInputIUpperZeroK00.row01.drop 320).take 16)=true ∧
 ((RHHighContourInputRUpperZeroK00.row01.drop 320).take 16).length=16 := by decide +kernel
theorem checked21 : check v 848
 ((RHHighContourInputRUpperZeroK00.row01.drop 336).take 16) ((RHHighContourInputIUpperZeroK00.row01.drop 336).take 16)=true ∧
 ((RHHighContourInputRUpperZeroK00.row01.drop 336).take 16).length=16 := by decide +kernel
theorem checked22 : check v 864
 ((RHHighContourInputRUpperZeroK00.row01.drop 352).take 16) ((RHHighContourInputIUpperZeroK00.row01.drop 352).take 16)=true ∧
 ((RHHighContourInputRUpperZeroK00.row01.drop 352).take 16).length=16 := by decide +kernel
theorem checked23 : check v 880
 ((RHHighContourInputRUpperZeroK00.row01.drop 368).take 16) ((RHHighContourInputIUpperZeroK00.row01.drop 368).take 16)=true ∧
 ((RHHighContourInputRUpperZeroK00.row01.drop 368).take 16).length=16 := by decide +kernel
theorem checked24 : check v 896
 ((RHHighContourInputRUpperZeroK00.row01.drop 384).take 16) ((RHHighContourInputIUpperZeroK00.row01.drop 384).take 16)=true ∧
 ((RHHighContourInputRUpperZeroK00.row01.drop 384).take 16).length=16 := by decide +kernel
theorem checked25 : check v 912
 ((RHHighContourInputRUpperZeroK00.row01.drop 400).take 16) ((RHHighContourInputIUpperZeroK00.row01.drop 400).take 16)=true ∧
 ((RHHighContourInputRUpperZeroK00.row01.drop 400).take 16).length=16 := by decide +kernel
theorem checked26 : check v 928
 ((RHHighContourInputRUpperZeroK00.row01.drop 416).take 16) ((RHHighContourInputIUpperZeroK00.row01.drop 416).take 16)=true ∧
 ((RHHighContourInputRUpperZeroK00.row01.drop 416).take 16).length=16 := by decide +kernel
theorem checked27 : check v 944
 ((RHHighContourInputRUpperZeroK00.row01.drop 432).take 16) ((RHHighContourInputIUpperZeroK00.row01.drop 432).take 16)=true ∧
 ((RHHighContourInputRUpperZeroK00.row01.drop 432).take 16).length=16 := by decide +kernel
theorem checked28 : check v 960
 ((RHHighContourInputRUpperZeroK00.row01.drop 448).take 16) ((RHHighContourInputIUpperZeroK00.row01.drop 448).take 16)=true ∧
 ((RHHighContourInputRUpperZeroK00.row01.drop 448).take 16).length=16 := by decide +kernel
theorem checked29 : check v 976
 ((RHHighContourInputRUpperZeroK00.row01.drop 464).take 16) ((RHHighContourInputIUpperZeroK00.row01.drop 464).take 16)=true ∧
 ((RHHighContourInputRUpperZeroK00.row01.drop 464).take 16).length=16 := by decide +kernel
theorem checked30 : check v 992
 ((RHHighContourInputRUpperZeroK00.row01.drop 480).take 16) ((RHHighContourInputIUpperZeroK00.row01.drop 480).take 16)=true ∧
 ((RHHighContourInputRUpperZeroK00.row01.drop 480).take 16).length=16 := by decide +kernel
theorem checked31 : check v 1008
 ((RHHighContourInputRUpperZeroK00.row01.drop 496).take 16) ((RHHighContourInputIUpperZeroK00.row01.drop 496).take 16)=true ∧
 ((RHHighContourInputRUpperZeroK00.row01.drop 496).take 16).length=16 := by decide +kernel
lemma all_checked (c : Nat) (hc:c<32) :
 check v (512+16*c) (rr c) (ii c)=true ∧ (rr c).length=16 := by
 interval_cases c
 · exact checked00
 · exact checked01
 · exact checked02
 · exact checked03
 · exact checked04
 · exact checked05
 · exact checked06
 · exact checked07
 · exact checked08
 · exact checked09
 · exact checked10
 · exact checked11
 · exact checked12
 · exact checked13
 · exact checked14
 · exact checked15
 · exact checked16
 · exact checked17
 · exact checked18
 · exact checked19
 · exact checked20
 · exact checked21
 · exact checked22
 · exact checked23
 · exact checked24
 · exact checked25
 · exact checked26
 · exact checked27
 · exact checked28
 · exact checked29
 · exact checked30
 · exact checked31
end RHHighSparseSliceRHHighContourActualInputUpperZeroK00B01
theorem solution :
 ∀i:Nat,i<512 →
 RHHighContourVector.raw RHHighContourSpectrumUpperZeroK00.rows.flatten RHHighFFTArithmeticBase.chirp (512+i)=
  ((((((RHHighContourInputRUpperZeroK00.rows[1]?).getD [])[i]?).getD 0:Nat):Int)-2^166,
   (((((RHHighContourInputIUpperZeroK00.rows[1]?).getD [])[i]?).getD 0:Nat):Int)-2^166) ∧
  ((((RHHighContourInputRUpperZeroK00.rows[1]?).getD [])[i]?).getD 0)≤2^167 ∧
  ((((RHHighContourInputIUpperZeroK00.rows[1]?).getD [])[i]?).getD 0)≤2^167 := by
 intro i hi
 have h:=RHHighSparseSliceRHHighContourActualInputUpperZeroK00B01.all_checked (i/16) (by omega)
 have hh:=RHHighSparseSliceRHHighContourActualInputUpperZeroK00B01.RHHighSequentialContourInput.sound RHHighSparseSliceRHHighContourActualInputUpperZeroK00B01.v (RHHighSparseSliceRHHighContourActualInputUpperZeroK00B01.rr (i/16)) (RHHighSparseSliceRHHighContourActualInputUpperZeroK00B01.ii (i/16))
  (512+16*(i/16)) (i%16) (by rw[h.2];omega) h.1
 have he:16*(i/16)+i%16=i:=by omega
 simpa only[RHHighSparseSliceRHHighContourActualInputUpperZeroK00B01.v,RHHighSparseSliceRHHighContourActualInputUpperZeroK00B01.rr,RHHighSparseSliceRHHighContourActualInputUpperZeroK00B01.ii,List.getElem?_take,List.getElem?_drop,
  show i%16<16 by omega,if_true,show 512+16*(i/16)+i%16=512+i by omega,he] using hh
