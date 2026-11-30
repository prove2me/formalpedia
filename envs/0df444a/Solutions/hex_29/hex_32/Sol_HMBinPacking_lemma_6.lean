-- Prove2me | solution 1 for HMBinPacking.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-27T16:13:05.784887+00:00
-- url     : https://prove2.me/submissions/6554b0df-3650-440d-8cd9-242f1563d691

import Mathlib
import Definitions.hex_85.hex_e4.Def_HMBinPacking_Encoding
import Definitions.hex_08.hex_69.Def_HMBinPacking_OutputsWithin
import Theorems.hex_a9.hex_2b.Thm_RationalEllipsoid_canonical_update_realizer
import Theorems.hex_80.hex_aa.Thm_EdgeSublinearMWIS_Main_realizer_native_program
import Definitions.hex_45.hex_18.Def_HMBinPacking_OracleMachine
import Theorems.hex_02.hex_6a.Thm_BinaryTM2_run_bitstack_procedure
import Theorems.hex_f7.hex_fe.Thm_BinaryTM2_compose_outputs_within
import Definitions.hex_ed.hex_95.Def_OAILP_QF_BitStackWords
import Definitions.hex_0f.hex_0f.Def_OAILP_QF_BitStackBasicProcedures
import Theorems.hex_8e.hex_2e.Thm_EdgeSublinearMWIS_Main_rounded_ellipsoid_estimates
import Theorems.hex_ff.hex_d6.Thm_HMBinPacking_strong_optimization_to_separation_query_bound
import Theorems.hex_00.hex_0f.Thm_BinaryTM2_compile_adaptive_oracle_dialogue

/-! Exact strong separation from strong optimization on binary TM2 tapes.
The rounded arithmetic and wire primitives use the Apache-2.0 Prove2Me proofs of
EdgeSublinearMWIS.Main.exact_binary_oracle_feasibility and IntConeFPT.oracle_loop.
The controller, stopping argument, bit bounds and boundary dimensions are proved below. -/

section
/-! Parsing and exact rational serialization use the checked raw-stack lemmas in
the public proof of EdgeSublinearMWIS.Main.exact_binary_oracle_feasibility
(Prove2Me, Apache-2.0). Natural and rational field compatibility, framing the
matrix update, and the end-to-end Boolean tape bound are proved here. -/



noncomputable section

set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.BinaryAdder
open RawStack

theorem word_length (A B : List Bool) : (word A B).length=A.length+B.length+1 := by
   have hh := (iter_lists (A,(B,(false,[]))) (A.length+B.length+1)).2.2
   simpa only [word,List.length_reverse,List.length_nil,Nat.zero_add] using hh

end EdgeSublinearMWIS.Main.BinaryAdder
end

noncomputable section

set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RawStack

theorem trim_length (L : List Bool) : (trim L).length≤ L.length := by
   induction L with
   | nil => simp [trim]
   | cons b L ih =>
     by_cases hT : trim L=[]
     · cases b <;> simp [trim,hT]
     · simp [trim,hT]; omega

 theorem value_lt (L : List Bool) : value L<2^L.length := by
   induction L with
   | nil => simp [value]
   | cons b L ih => cases b <;> simp [value,pow_succ] <;> omega

theorem trim_length_of_lt (L : List Bool) (B : ℕ) (hB : value L<2^B) : (trim L).length≤ B := by
   by_cases hL : trim L=[]
   · simp [hL]
   · have hp := trim_lower L hL
     rw [trim_value] at hp
     have hh : (trim L).length-1< B := by
       by_contra hn
       have hpow := Nat.pow_le_pow_right (by omega : 1≤2) (by omega : B≤(trim L).length-1)
       omega
     omega

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.BinarySubtract
open RawStack

theorem bit_balance (a b c : Bool) :
     a.toNat+2*((!a && (b || c)) || (b && c)).toNat=b.toNat+c.toNat+(xor (xor a b) c).toNat := by
   cases a <;> cases b <;> cases c <;> decide

theorem step_potential (s : State) : potential (step s)=potential s := by
   rcases s with ⟨A,B,c,R⟩
   have ha := BinaryAdder.value_head_tail A
   have hb := BinaryAdder.value_head_tail B
   have hf := bit_balance (A.headD false) (B.headD false) c
   have haZ : (value A:ℤ)=(A.headD false).toNat+2*(value A.tail:ℤ) := by exact_mod_cast ha
   have hbZ : (value B:ℤ)=(B.headD false).toNat+2*(value B.tail:ℤ) := by exact_mod_cast hb
   have hfZ : ((A.headD false).toNat:ℤ)+2*((!A.headD false && (B.headD false || c)) || (B.headD false && c)).toNat=
       (B.headD false).toNat+c.toNat+(xor (xor (A.headD false) (B.headD false)) c).toNat := by exact_mod_cast hf
   simp only [potential,step,List.reverse_cons,BinaryAdder.value_append,List.length_reverse,List.length_cons,pow_succ,value,Nat.mul_zero,Nat.add_zero]
   push_cast
   rw [haZ,hbZ]
   have hh := congrArg (fun z : ℤ => (2:ℤ)^R.length*z) hfZ
   nlinarith only [hh]

 theorem iter_potential (s : State) (t : ℕ) : potential (step^[t] s)=potential s := by
   induction t with
   | zero => rfl
   | succ t ih => rw [Function.iterate_succ_apply']; exact (step_potential _).trans ih

 theorem iter_lists (s : State) (t : ℕ) :
     (step^[t] s).1=s.1.drop t ∧ (step^[t] s).2.1=s.2.1.drop t ∧
       (step^[t] s).2.2.2.length=s.2.2.2.length+t := by
   induction t with
   | zero => simp
   | succ t ih =>
     rw [Function.iterate_succ_apply']
     simp only [step,ih.1,ih.2.1,ih.2.2,List.length_cons]
     exact ⟨List.tail_drop,List.tail_drop,by omega⟩

 theorem raw_balance (A B : List Bool) : value A+2^(A.length+B.length+1)*(raw A B).1.toNat=value B+value (raw A B).2 := by
   let n := A.length+B.length+1
   let s : State := (A,(B,(false,[])))
   let t := step^[n] s
   have hh := iter_potential s n
   have hl := iter_lists s n
   have hA : t.1=[] := by rw [hl.1]; exact List.drop_eq_nil_of_le (by dsimp [n,s]; omega)
   have hB : t.2.1=[] := by rw [hl.2.1]; exact List.drop_eq_nil_of_le (by dsimp [n,s]; omega)
   have hlen : t.2.2.2.length=n := by simpa only [s,List.length_nil,Nat.zero_add] using hl.2.2
   change potential t=potential s at hh
   dsimp only [potential] at hh
   rw [hA,hB,hlen] at hh
   dsimp only [s] at hh
   simp only [value,List.reverse_nil,List.length_nil,pow_zero,Bool.toNat_false,Int.ofNat_zero,zero_sub,mul_one] at hh
   have heq : (value A:ℤ)+(2:ℤ)^n*(t.2.2.1.toNat:ℤ)=(value B:ℤ)+(value t.2.2.2.reverse:ℤ) := by linarith only [hh]
   exact_mod_cast heq

 theorem raw_length (A B : List Bool) : (raw A B).2.length=A.length+B.length+1 := by
   have hh := (iter_lists (A,(B,(false,[]))) (A.length+B.length+1)).2.2
   simpa only [raw,List.length_reverse,List.length_nil,Nat.zero_add] using hh

 theorem less_iff (A B : List Bool) : less A B=true ↔ value A< value B := by
   have hb := raw_balance A B
   have hl := value_lt (raw A B).2
   rw [raw_length] at hl
   unfold less
   cases h : (raw A B).1 <;> simp only [h,Bool.toNat_false,Bool.toNat_true,Nat.mul_zero,Nat.mul_one,Nat.add_zero] at hb ⊢ <;> simp only [Bool.false_eq_true,false_iff,true_iff] <;> omega

 theorem difference_value (A B : List Bool) : value (difference A B)=value A-value B := by
   unfold difference
   by_cases h : (raw A B).1=true
   · rw [if_pos h]
     have hh := (less_iff A B).mp h
     simp [value,Nat.sub_eq_zero_of_le hh.le]
   · have hb := raw_balance A B
     have hf : (raw A B).1=false := Bool.eq_false_iff.mpr h
     rw [hf,Bool.toNat_false,Nat.mul_zero,Nat.add_zero] at hb
     rw [if_neg h,trim_value]
     omega

 theorem difference_canonical (A B : List Bool) : trim (difference A B)=difference A B := by
   unfold difference
   split_ifs
   · rfl
   · exact trim_idem _

 theorem difference_length (A B : List Bool) : (difference A B).length≤ A.length := by
   rw [← difference_canonical A B]
   apply trim_length_of_lt
   rw [difference_value]
   exact (Nat.sub_le _ _).trans_lt (value_lt A)

end EdgeSublinearMWIS.Main.BinarySubtract
end

noncomputable section

set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RawStack

theorem multiply_fold_value (A B S : List Bool) :
     value (B.foldl (fun s b => multiplyStep (b,s)) (A,S)).2=value S+value A*value B := by
   induction B generalizing A S with
   | nil => simp [value]
   | cons b B ih =>
     rw [List.foldl_cons]
     change value (B.foldl _ (false::A,if b then trim (BinaryAdder.word S A) else S)).2=_
     rw [ih]
     cases b <;> simp only [Bool.false_eq_true,if_false,if_true,trim_value,BinaryAdder.word_value,value,Bool.toNat_false,Bool.toNat_true] <;> ring

 theorem multiply_value (A B : List Bool) : value (multiply A B)=value A*value B := by
   rw [multiply,trim_value,multiply_fold_value]
   simp [value]

 theorem product_lt (A B : List Bool) : value A*value B<2^(A.length+B.length) := by
   calc
     _ ≤ value A*2^B.length := Nat.mul_le_mul_left _ (value_lt B).le
     _ < 2^A.length*2^B.length := Nat.mul_lt_mul_of_pos_right (value_lt A) (by positivity)
     _ = _ := (pow_add _ _ _).symm

 theorem multiply_length (A B : List Bool) : (multiply A B).length≤ A.length+B.length := by
   apply trim_length_of_lt
   rw [multiply_fold_value]
   simpa only [value,Nat.zero_add] using product_lt A B

 theorem multiply_first_length (A B S : List Bool) :
     (B.foldl (fun s b => multiplyStep (b,s)) (A,S)).1.length=A.length+B.length := by
   induction B generalizing A S with
   | nil => simp
   | cons b B ih =>
     rw [List.foldl_cons]
     change (B.foldl _ (false::A,if b then trim (BinaryAdder.word S A) else S)).1.length=_
     rw [ih]
     simp [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

 theorem multiply_canonical (A B S : List Bool) (hS : trim S=S) :
     trim (B.foldl (fun s b => multiplyStep (b,s)) (A,S)).2=(B.foldl (fun s b => multiplyStep (b,s)) (A,S)).2 := by
   induction B generalizing A S with
   | nil => exact hS
   | cons b B ih =>
     rw [List.foldl_cons]
     apply ih
     cases b
     · exact hS
     · exact trim_idem _

 theorem multiply_prefix_length (A B : List Bool) (j : ℕ) :
     ((B.take j).foldl (fun s b => multiplyStep (b,s)) (A,[])).2.length≤ A.length+B.length := by
   let P := (B.take j).foldl (fun s b => multiplyStep (b,s)) (A,[])
   have hc : trim P.2=P.2 := multiply_canonical A (B.take j) [] rfl
   rw [← hc]
   apply trim_length_of_lt
   have hfull := multiply_fold_value A B []
   rw [← List.take_append_drop j B,List.foldl_append] at hfull
   have hpartial := multiply_fold_value P.1 (B.drop j) P.2
   change value ((B.drop j).foldl _ P).2=_ at hfull
   rw [hpartial,List.take_append_drop] at hfull
   have hle : value P.2≤ value A*value B := by simpa only [value,Nat.zero_add] using (show value P.2≤ value []+value A*value B by omega)
   exact hle.trans_lt (product_lt A B)

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RawStack

theorem divideStep_base (b : Bool) (B R Q : List Bool) : (divideStep (b,(B,(R,Q)))).1=B := by
   dsimp only [divideStep]
   split_ifs <;> rfl

 theorem divideStep_balance (b : Bool) (B R Q : List Bool) :
     value (divideStep (b,(B,(R,Q)))).2.1+value B*value (divideStep (b,(B,(R,Q)))).2.2=
       b.toNat+2*(value R+value B*value Q) := by
   unfold divideStep
   by_cases h : BinarySubtract.less (b::R) B=true
   · rw [if_pos h]
     rw [trim_value]
     have hb := (BinarySubtract.less_iff _ _).mp h
     simp only [value,Bool.toNat_false]
     ring
   · rw [if_neg h]
     rw [BinarySubtract.difference_value]
     have hb : value B≤ value (b::R) := by
       exact Nat.le_of_not_gt (fun hh => h ((BinarySubtract.less_iff _ _).mpr hh))
     have he := Nat.sub_add_cancel hb
     simp only [value,Bool.toNat_true] at he ⊢
     nlinarith only [he]

 theorem divideStep_remainder (b : Bool) (B R Q : List Bool) (hB : 0< value B) (hR : value R< value B) :
     value (divideStep (b,(B,(R,Q)))).2.1< value B := by
   unfold divideStep
   by_cases h : BinarySubtract.less (b::R) B=true
   · rw [if_pos h]
     rw [trim_value]
     exact (BinarySubtract.less_iff _ _).mp h
   · rw [if_neg h,BinarySubtract.difference_value]
     have hb : value B≤ value (b::R) := Nat.le_of_not_gt (fun hh => h ((BinarySubtract.less_iff _ _).mpr hh))
     have hbit : b.toNat≤1 := by cases b <;> decide
     simp only [value] at hb ⊢
     omega

 theorem divide_fold_base (L B R Q : List Bool) :
     (L.foldl (fun s b => divideStep (b,s)) (B,(R,Q))).1=B := by
   induction L generalizing R Q with
   | nil => rfl
   | cons b L ih =>
     rw [List.foldl_cons]
     have hs := divideStep_base b B R Q
     generalize he : divideStep (b,(B,(R,Q)))=s at *
     rcases s with ⟨B',R',Q'⟩
     dsimp only at hs
     subst B'
     exact ih R' Q'

 theorem divide_fold_balance (L B R Q : List Bool) :
     let s := L.foldl (fun s b => divideStep (b,s)) (B,(R,Q))
     value s.2.1+value B*value s.2.2=value L.reverse+2^L.length*(value R+value B*value Q) := by
   induction L generalizing R Q with
   | nil => simp [value]
   | cons b L ih =>
     dsimp only
     rw [List.foldl_cons]
     have hbase := divideStep_base b B R Q
     have hstep := divideStep_balance b B R Q
     generalize he : divideStep (b,(B,(R,Q)))=s at *
     rcases s with ⟨B',R',Q'⟩
     dsimp only at hbase hstep
     subst B'
     have hh := ih R' Q'
     dsimp only at hh
     rw [hh,List.reverse_cons,BinaryAdder.value_append]
     simp only [value,List.length_reverse,List.length_cons,pow_succ,Nat.mul_zero,Nat.add_zero]
     rw [hstep]
     ring

 theorem divide_fold_remainder (L B R Q : List Bool) (hB : 0< value B) (hR : value R< value B) :
     value (L.foldl (fun s b => divideStep (b,s)) (B,(R,Q))).2.1< value B := by
   induction L generalizing R Q with
   | nil => exact hR
   | cons b L ih =>
     rw [List.foldl_cons]
     have hbase := divideStep_base b B R Q
     have hstep := divideStep_remainder b B R Q hB hR
     generalize he : divideStep (b,(B,(R,Q)))=s at *
     rcases s with ⟨B',R',Q'⟩
     dsimp only at hbase hstep
     subst B'
     exact ih R' Q' hstep

 theorem divide_value (A B : List Bool) (hB : 0< value B) :
     value (divide A B).1=value A/value B ∧ value (divide A B).2=value A%value B := by
   have hb := divide_fold_balance A.reverse B [] []
   have hr := divide_fold_remainder A.reverse B [] [] hB (by simpa only [value] using hB)
   dsimp only at hb
   simp only [List.reverse_reverse,value,Nat.mul_zero,Nat.add_zero] at hb
   have he := (Nat.div_mod_unique hB).mpr ⟨hb,hr⟩
   dsimp only [divide]
   simp only [trim_value]
   exact ⟨he.1.symm,he.2.symm⟩

 theorem divideStep_qlength (b : Bool) (B R Q : List Bool) :
     (divideStep (b,(B,(R,Q)))).2.2.length=Q.length+1 := by
   dsimp only [divideStep]
   split_ifs <;> simp

theorem divide_fold_qlength (L B R Q : List Bool) :
     (L.foldl (fun s b => divideStep (b,s)) (B,(R,Q))).2.2.length=Q.length+L.length := by
   induction L generalizing R Q with
   | nil => simp
   | cons b L ih =>
     rw [List.foldl_cons]
     have hbase := divideStep_base b B R Q
     have hlen := divideStep_qlength b B R Q
     generalize he : divideStep (b,(B,(R,Q)))=s at *
     rcases s with ⟨B',R',Q'⟩
     dsimp only at hbase hlen
     subst B'
     rw [ih,hlen]
     simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem divideStep_rlength (b : Bool) (B R Q : List Bool) :
     (divideStep (b,(B,(R,Q)))).2.1.length≤ R.length+1 := by
   dsimp only [divideStep]
   split_ifs
   · exact (trim_length _).trans (by simp)
   · exact (BinarySubtract.difference_length _ _).trans (by simp)

 theorem divide_fold_rlength (L B R Q : List Bool) :
     (L.foldl (fun s b => divideStep (b,s)) (B,(R,Q))).2.1.length≤ R.length+L.length := by
   induction L generalizing R Q with
   | nil => simp
   | cons b L ih =>
     rw [List.foldl_cons]
     have hbase := divideStep_base b B R Q
     have hlen := divideStep_rlength b B R Q
     generalize he : divideStep (b,(B,(R,Q)))=s at *
     rcases s with ⟨B',R',Q'⟩
     dsimp only at hbase hlen
     subst B'
     have hh := ih R' Q'
     simp only [List.length_cons]
     omega

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.BinaryEuclid

theorem mod_mod_half (b r : ℕ) (hr : 0< r) (hrb : r< b) : 2*(b%r)< b := by
   by_cases h : 2*r≤ b
   · have hm := Nat.mod_lt b hr
     omega
   · have hb : r≤ b := by omega
     have hsmall : b-r< r := by omega
     have he : b%r=b-r := by rw [Nat.mod_eq_sub_mod hb,Nat.mod_eq_of_lt hsmall]
     rw [he]
     omega

 theorem two_step (a b L : ℕ) (hb : b<2^(L+1)) : (step^[2] (a,b)).2<2^L := by
   by_cases hb0 : b=0
   · simp [step,hb0]
   · have hbpos : 0< b := by omega
     by_cases hr0 : a%b=0
     · simp [Function.iterate_succ_apply,step,hb0,hr0]
     · have hr : 0< a%b := by omega
       have hrb := Nat.mod_lt a hbpos
       have hh := mod_mod_half b (a%b) hr hrb
       simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,step,hb0,if_false,hr0]
       rw [pow_succ] at hb
       omega

 theorem terminates (a b L : ℕ) (hb : b<2^L) : (step^[2*L] (a,b)).2=0 := by
   induction L generalizing a b with
   | zero =>
     simp only [pow_zero] at hb
     have hb0 : b=0 := by omega
     simpa using hb0
   | succ L ih =>
     have hh := two_step a b L hb
     have ht := ih (step^[2] (a,b)).1 (step^[2] (a,b)).2 hh
     rw [Nat.mul_succ,Function.iterate_add_apply]
     exact ht

 theorem gcd_step (s : ℕ×ℕ) : (step s).1.gcd (step s).2=s.1.gcd s.2 := by
   rcases s with ⟨a,b⟩
   by_cases hb : b=0
   · simp [step,hb]
   · simp only [step,hb,if_false]
     rw [Nat.gcd_comm b (a%b),← Nat.gcd_rec b a,Nat.gcd_comm]

 theorem gcd_iter (s : ℕ×ℕ) (t : ℕ) : (step^[t] s).1.gcd (step^[t] s).2=s.1.gcd s.2 := by
   induction t with
   | zero => rfl
   | succ t ih => rw [Function.iterate_succ_apply']; exact (gcd_step _).trans ih

end EdgeSublinearMWIS.Main.BinaryEuclid
end

noncomputable section

set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RawStack
namespace BinaryGcd

theorem divide_lengths (A B : List Bool) :
     (divide A B).1.length≤ A.length ∧ (divide A B).2.length≤ A.length := by
   have hr := divide_fold_rlength A.reverse B [] []
   have hq := divide_fold_qlength A.reverse B [] []
   simp only [List.length_nil,Nat.zero_add,List.length_reverse] at hr hq
   constructor
   · exact (trim_length _).trans hq.le
   · exact (trim_length _).trans hr

 theorem divide_canonical (A B : List Bool) : trim (divide A B).1=(divide A B).1 ∧
     trim (divide A B).2=(divide A B).2 := ⟨trim_idem _,trim_idem _⟩

 theorem canonical_step (s : List Bool×List Bool) (hA : trim s.1=s.1) (hB : trim s.2=s.2) :
     trim (step s).1=(step s).1 ∧ trim (step s).2=(step s).2 := by
   unfold step
   split_ifs
   · exact ⟨hA,hB⟩
   · exact ⟨hB,(divide_canonical _ _).2⟩

 theorem canonical_iter (s : List Bool×List Bool) (hA : trim s.1=s.1) (hB : trim s.2=s.2) (t : ℕ) :
     trim (step^[t] s).1=(step^[t] s).1 ∧ trim (step^[t] s).2=(step^[t] s).2 := by
   induction t with
   | zero => exact ⟨hA,hB⟩
   | succ t ih => rw [Function.iterate_succ_apply']; exact canonical_step _ ih.1 ih.2

theorem values_step (s : List Bool×List Bool) (hB : trim s.2=s.2) :
     (value (step s).1,value (step s).2)=BinaryEuclid.step (value s.1,value s.2) := by
   by_cases hb : s.2=[]
   · simp [step,hb,value,BinaryEuclid.step]
   · have hp := value_positive s.2 hB hb
     have he := (divide_value s.1 s.2 hp).2
     simp only [step,hb,if_false,BinaryEuclid.step,ne_of_gt hp,he]

 theorem values_iter (s : List Bool×List Bool) (hA : trim s.1=s.1) (hB : trim s.2=s.2) (t : ℕ) :
     (value (step^[t] s).1,value (step^[t] s).2)=BinaryEuclid.step^[t] (value s.1,value s.2) := by
   induction t with
   | zero => rfl
   | succ t ih =>
     rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
     rw [values_step _ (canonical_iter s hA hB t).2,ih]

 theorem run_second (A B : List Bool) : (run A B).2=[] := by
   have hc := (canonical_iter (trim A,trim B) (trim_idem A) (trim_idem B) (2*B.length)).2
   have hv := values_iter (trim A,trim B) (trim_idem A) (trim_idem B) (2*B.length)
   have ht := BinaryEuclid.terminates (value (trim A)) (value (trim B)) B.length (by rw [trim_value]; exact value_lt B)
   have hz : value (run A B).2=0 := by
     exact (congrArg Prod.snd hv).trans ht
   by_contra hn
   exact (ne_of_gt (value_positive _ hc hn)) hz

 theorem gcd_value (A B : List Bool) : value (gcd A B)=(value A).gcd (value B) := by
   have hv := values_iter (trim A,trim B) (trim_idem A) (trim_idem B) (2*B.length)
   have hg := BinaryEuclid.gcd_iter (value (trim A),value (trim B)) (2*B.length)
   have hv1 := congrArg Prod.fst hv
   have hv2 := congrArg Prod.snd hv
   change value (run A B).1=_ at hv1
   change value (run A B).2=_ at hv2
   rw [← hv1,← hv2,run_second,value,Nat.gcd_zero_right,trim_value,trim_value] at hg
   exact hg

 theorem length_step (s : List Bool×List Bool) : (step s).1.length+(step s).2.length≤ s.1.length+s.2.length := by
   unfold step
   split_ifs
   · rfl
   · have hh := (divide_lengths s.1 s.2).2
     dsimp only
     omega

 theorem length_iter (s : List Bool×List Bool) (t : ℕ) :
     (step^[t] s).1.length+(step^[t] s).2.length≤ s.1.length+s.2.length := by
   induction t with
   | zero => rfl
   | succ t ih => rw [Function.iterate_succ_apply']; exact (length_step _).trans ih

end BinaryGcd
end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RawStack

theorem value_natBits (n : ℕ) : value (natBits n)=n := by
   rw [natBits_eq_bits]
   induction n using Nat.binaryRecFromOne with
   | zero => simp [Nat.zero_bits,value]
   | one => simp [Nat.one_bits,value]
   | bit b n hn ih =>
     rw [Nat.bits_append_bit n b (fun h => False.elim (hn h))]
     cases b <;> simp [value,ih,Nat.bit] <;> omega

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α β γ : Type} [Coding α] [Coding β] [Coding γ]

theorem linear_of {f : α → β} (R : Realizer f) (C : ℕ) (hC : 0< C)
    (ht : ∀x,R.time x≤ C*(volume x+1)) (hv : ∀x,volume (f x)≤ C*(volume x+1)) : Linear R :=
   ⟨C,hC,fun x => ⟨ht x,hv x⟩⟩

 theorem linear_comp {f : α → β} {g : β → γ} {R : Realizer f} {S : Realizer g}
    (hR : Linear R) (hS : Linear S) : Linear (R.comp S) := by
   obtain ⟨C,hC,hR⟩ := hR
   obtain ⟨D,hD,hS⟩ := hS
   refine ⟨C+(D+10)*(C+1),by positivity,?_⟩
   intro x
   have h1 := hR x
   have h2 := hS (f x)
   have hV : volume (f x)+1 ≤ (C+1)*(volume x+1) := by nlinarith
   have htime := (h2.1).trans (Nat.mul_le_mul_left D hV)
   have hout := (h2.2).trans (Nat.mul_le_mul_left D hV)
   have hcopy := Nat.mul_le_mul_left 10 hV
   constructor
   · rw [Realizer.time_comp]
     nlinarith
   · change volume (g (f x))≤ _
     nlinarith

 theorem linear_pair {f : α → β} {g : α → γ} {R : Realizer f} {S : Realizer g}
    (hR : Linear R) (hS : Linear S) : Linear (R.pair S) := by
   obtain ⟨C,hC,hR⟩ := hR
   obtain ⟨D,hD,hS⟩ := hS
   refine ⟨100*(C+D+1),by positivity,?_⟩
   intro x
   have h1 := hR x
   have h2 := hS x
   constructor
   · rw [Realizer.time_pair]
     nlinarith
   · simp only [volume_pair]
     nlinarith

 theorem linear_fst : Linear (Realizer.fst : Realizer (Prod.fst : α×β → α)) := by
   refine linear_of _ 3 (by omega) (fun x => by simp; omega) ?_
   rintro ⟨a,b⟩
   simp only [volume_pair]
   omega

 theorem linear_snd : Linear (Realizer.snd : Realizer (Prod.snd : α×β → β)) := by
   refine linear_of _ 3 (by omega) (fun x => by simp; omega) ?_
   rintro ⟨a,b⟩
   simp only [volume_pair]
   omega

 theorem linear_bool {f : α → Bool} (R : Realizer f) (C : ℕ) (ht : ∀x,R.time x≤ C*(volume x+1)) : Linear R := by
   refine linear_of R (C+3) (by omega) ?_ ?_
   · intro x; have hh := ht x; nlinarith
   · intro x; have hh := volume_bool (f x); nlinarith

 theorem linear_and : Linear Realizer.and := linear_bool _ 10000 (fun x =>
   (Realizer.time_and_le x).trans (by nlinarith))
 theorem linear_or : Linear Realizer.or := linear_bool _ 10000 (fun x =>
   (Realizer.time_or_le x).trans (by nlinarith))
 theorem linear_not : Linear Realizer.not := linear_bool _ 10000 (fun x =>
   (Realizer.time_not_le x).trans (by nlinarith))

theorem linear_finite [Fintype α] {f : α → β} (R : Realizer f) : Linear R := by
   let C := (∑ x : α, (R.time x+volume (f x)))+1
   refine ⟨C,by dsimp [C]; omega,?_⟩
   intro x
   have hx := Finset.single_le_sum (fun z (_ : z∈(Finset.univ : Finset α)) => Nat.zero_le (R.time z+volume (f z))) (Finset.mem_univ x)
   have hC : C≤ C*(volume x+1) := by nlinarith
   constructor <;> dsimp [C] at * <;> omega

 theorem linear_cons : Linear (Realizer.cons : Realizer (fun x : α×List α => x.1::x.2)) := by
   refine linear_of _ 3 (by omega) ?_ ?_
   · intro x
     change volume x+2≤3*(volume x+1)
     omega
   · rintro ⟨a,L⟩
     simp only [volume_cons,volume_pair]
     omega

 theorem linear_id : Linear (Realizer.id : Realizer (id : α → α)) :=
   linear_of _ 3 (by omega) (fun x => by change volume x+2≤ _; omega) (fun x => by change volume x≤3*(volume x+1); omega)

 theorem linear_choose {f g : α → β} {R : Realizer f} {S : Realizer g}
    (hR : Linear R) (hS : Linear S) : Linear (R.choose S) := by
   obtain ⟨C,hC,hR⟩ := hR
   obtain ⟨D,hD,hS⟩ := hS
   refine ⟨200*(C+D+1),by positivity,?_⟩
   rintro ⟨b,x⟩
   have hp : volume x+1≤ volume (b,x)+1 := by simp only [volume_pair]; omega
   have h1 := hR x
   have h2 := hS x
   have hc := Nat.mul_le_mul_left C hp
   have hd := Nat.mul_le_mul_left D hp
   constructor
   · simp only [Realizer.time_choose,Realizer.time_comp,Realizer.time_snd,Function.comp_apply]
     nlinarith
   · change volume (if b then f x else g x)≤ _
     split_ifs <;> nlinarith

 theorem linear_congr {f f' : α → β} (R : Realizer f) (hf : ∀x,f x=f' x) (hR : Linear R) : Linear (R.congr hf) := by
   obtain ⟨C,hC,hR⟩ := hR
   refine ⟨C,hC,?_⟩
   intro x
   have hh := hR x
   refine ⟨?_,?_⟩
   · simpa only [Realizer.time_congr] using hh.1
   · rw [← hf x]
     exact hh.2

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.BinaryAdder
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem headBit_linear : Linear headBit := by
   apply linear_bool headBit 3
   intro A
   change volume A+2≤3*(volume A+1)
   omega

 theorem tailBits_linear : Linear tailBits := by
   refine linear_of tailBits 3 (by omega) ?_ ?_
   · intro A
     change volume A+2≤3*(volume A+1)
     omega
   · intro A
     cases A with
     | nil => simp
     | cons a A => simp only [List.tail_cons,volume_cons]; omega

 theorem bitA_linear : Linear bitA := linear_comp linear_fst headBit_linear
 theorem bitB_linear : Linear bitB := linear_comp (linear_comp linear_snd linear_fst) headBit_linear
 theorem bitC_linear : Linear bitC := linear_comp (linear_comp linear_snd linear_snd) linear_fst
 theorem revOutput_linear : Linear revOutput := linear_comp (linear_comp linear_snd linear_snd) linear_snd
 theorem sumBit_linear : Linear sumBit :=
   linear_comp (linear_pair (linear_comp (linear_pair bitA_linear bitB_linear) (linear_finite xorBits)) bitC_linear) (linear_finite xorBits)
 theorem carryBit_linear : Linear carryBit :=
   linear_comp (linear_pair (linear_comp (linear_pair (linear_comp (linear_pair bitA_linear bitB_linear) linear_and)
     (linear_comp (linear_pair bitA_linear bitC_linear) linear_and)) linear_or)
     (linear_comp (linear_pair bitB_linear bitC_linear) linear_and)) linear_or
 theorem step_linear : Linear stepRealizer := by
   have hh := linear_pair (linear_comp (linear_fst : Linear (Realizer.fst : Realizer (Prod.fst : State → List Bool))) tailBits_linear)
     (linear_pair (linear_comp (linear_comp linear_snd linear_fst) tailBits_linear)
       (linear_pair carryBit_linear (linear_comp (linear_pair sumBit_linear revOutput_linear) linear_cons)))
   exact hh

 theorem step_volume (s : State) : volume (step s)≤ volume s+6 := by
   rcases s with ⟨A,B,c,R⟩
   have hA : volume A.tail≤ volume A := by cases A <;> simp [volume_cons] <;> omega
   have hB : volume B.tail≤ volume B := by cases B <;> simp [volume_cons] <;> omega
   have hsum := volume_bool (xor (xor (A.headD false) (B.headD false)) c)
   have hcarry := volume_bool ((A.headD false && B.headD false)||(A.headD false && c)||(B.headD false && c))
   have hc : 1≤ volume c := volume_pos c
   simp only [step,volume_pair,volume_cons]
   omega

end EdgeSublinearMWIS.Main.BinaryAdder
end

noncomputable section

open scoped Classical
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.BinaryAdder
open OAI.ThreeMachine.StackCompiler

 theorem volume_bits (A : List Bool) : volume A≤4*A.length+1 :=
   (volume_list_le A 3 (fun b _ => volume_bool b)).trans (by omega)

 theorem length_step_time (a : Bool) (b : ℕ) :
     ((Realizer.snd : Realizer (Prod.snd : Bool×ℕ → ℕ)).comp Realizer.succ).time (a,b)≤1000*(b+1) := by
   rw [Realizer.time_comp,Realizer.time_snd]
   have ht := Realizer.time_succ_le b
   simp only [volume_pair,volume_nat]
   have hb := volume_bool a
   nlinarith

 theorem length_fold_time (A : List Bool) (b : ℕ) :
     Realizer.foldTime ((Realizer.snd : Realizer (Prod.snd : Bool×ℕ → ℕ)).comp Realizer.succ) b A ≤
       10000*(A.length+1)*(volume A+2*b+2*A.length+1) := by
   induction A generalizing b with
   | nil => simp [Realizer.foldTime,volume_nil]; omega
   | cons a A ih =>
     have hh := ih (b+1)
     have ht := length_step_time a b
     have ha := volume_bool a
     have hp := volume_pos A
     change _+Realizer.foldTime _ (b+1) A+20*(volume (a::A)+volume b+volume (b+1)+1) ≤ _
     simp only [volume_cons,volume_nat,List.length_cons] at hh ⊢
     nlinarith

 theorem wordLength_time (A : List Bool) : wordLength.time A≤1000000*(A.length+1)^2 := by
   have hf := length_fold_time A 0
   have hv := volume_bits A
   change (Uniform.length (I:=Unit) (α:=fun _ => Bool)).time () A≤ _
   rw [Uniform.length,Uniform.time_congr,Uniform.time_comp,Uniform.time_pair,Uniform.time_id,Uniform.time_zero,Uniform.time_fold]
   simp only [Uniform.time_uniform,Function.comp_apply,volume_pair,volume_nat,Nat.mul_zero,Nat.add_zero] at hf ⊢
   have hfold : Realizer.foldTime
       (((Uniform.snd (I:=Unit) (α:=fun _ => Bool) (β:=fun _ => ℕ)).comp (Realizer.succ.uniform Unit)).specialize ()) 0 A≤
       10000*(A.length+1)*(volume A+2*A.length+1) := hf
   have hf' : Realizer.foldTime
       (((Uniform.snd (I:=Unit) (α:=fun _ => Bool) (β:=fun _ => ℕ)).comp (Realizer.succ.uniform Unit)).specialize ()) 0 A≤100000*(A.length+1)^2 := by
     calc
       _ ≤ 10000*(A.length+1)*(volume A+2*A.length+1) := hfold
       _ ≤ 10000*(A.length+1)*(6*A.length+2) := Nat.mul_le_mul_left _ (by omega)
       _ ≤ _ := by nlinarith
   nlinarith

end EdgeSublinearMWIS.Main.BinaryAdder
end

noncomputable section

open scoped Classical
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.BinaryAdder
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem iter_volume (s : State) (t : ℕ) : volume ((step^[t]) s)≤ volume s+6*t := by
   induction t with
   | zero => simp
   | succ t ih => rw [Function.iterate_succ_apply']; have hh := step_volume ((step^[t]) s); omega

 theorem initial_volume (A B : List Bool) : volume (A,(B,(false,([] : List Bool))))≤4*(A.length+B.length)+7 := by
   have hA := volume_bits A
   have hB := volume_bits B
   simp only [volume_pair,volume_bool_false,volume_nil]
   omega

 theorem iterate_time : ∃ C : ℕ,0< C ∧ ∀ A B : List Bool,
     stepRealizer.iterate.time (A.length+B.length+1,(A,(B,(false,([] : List Bool)))))≤ C*(A.length+B.length+1)^2 := by
   obtain ⟨C,hC,hlinear⟩ := step_linear
   refine ⟨1000000*(C+1),by positivity,?_⟩
   intro A B
   let z := A.length+B.length+1
   let s : State := (A,(B,(false,[])))
   have hz : 1≤ z := by dsimp [z]; omega
   have hvol (j : ℕ) (hj : j≤ z) : volume ((step^[j]) s)≤14*z := by
     have hi := initial_volume A B
     have hv := iter_volume s j
     dsimp [s,z] at *
     omega
   have htime (j : ℕ) (hj : j< z) : stepRealizer.time ((step^[j]) s)≤ C*(14*z+1) :=
     ((hlinear _).1).trans (Nat.mul_le_mul_left C (by have hh := hvol j hj.le; omega))
   have hh := Realizer.time_iterate_le stepRealizer z s (C*(14*z+1)) (14*z) htime hvol
   calc
     _ ≤ 10000*(z+1)*(C*(14*z+1)+14*z+z+1) := hh
     _ ≤ 10000*(2*z)*((15*C+16)*z) := by
       apply Nat.mul_le_mul
       · exact Nat.mul_le_mul_left _ (by omega)
       · have hc := Nat.mul_le_mul_left C (show 14*z+1≤15*z by omega)
         nlinarith
     _ = (20000*(15*C+16))*z^2 := by ring
     _ ≤ (1000000*(C+1))*z^2 := Nat.mul_le_mul_right _ (by omega)

 theorem lengthBound_time (A B : List Bool) :
     lengthBound.time (A,B)≤1000000000*(A.length+B.length+1)^2 := by
   have hA := wordLength_time A
   have hB := wordLength_time B
   have hvA := volume_bits A
   have hvB := volume_bits B
   have ha := Realizer.time_add_le A.length B.length
   have hs := Realizer.time_succ_le (A.length+B.length)
   simp only [lengthBound,Realizer.time_comp,Realizer.time_pair,Realizer.time_fst,Realizer.time_snd,Function.comp_apply,volume_pair,volume_nat]
   have hLA : (A.length+1)^2≤(A.length+B.length+1)^2 := Nat.pow_le_pow_left (by omega) 2
   have hLB : (B.length+1)^2≤(A.length+B.length+1)^2 := Nat.pow_le_pow_left (by omega) 2
   have hA' := hA.trans (Nat.mul_le_mul_left 1000000 hLA)
   have hB' := hB.trans (Nat.mul_le_mul_left 1000000 hLB)
   nlinarith

 theorem initial_linear : Linear initialState := by
   have hfalse : Linear (Realizer.false : Realizer (fun _ : List Bool×List Bool => false)) := by
     refine linear_of _ 3 (by omega) (fun _ => by change 2≤ _; omega) (fun _ => by simp; omega)
   have hnil : Linear (Realizer.nil : Realizer (fun _ : List Bool×List Bool => ([] : List Bool))) := by
     refine linear_of _ 3 (by omega) (fun _ => by change 2≤ _; omega) (fun _ => by simp; omega)
   exact linear_pair linear_fst (linear_pair linear_snd (linear_pair hfalse hnil))

 theorem reverse_time (A : List Bool) : (Realizer.reverse : Realizer (fun A : List Bool => A.reverse)).time A≤200*(A.length+1)*(volume A+1) :=
   Uniform.time_reverse (I:=Unit) (α:=fun _ => Bool) () A

end EdgeSublinearMWIS.Main.BinaryAdder
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.BinaryAdder
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem word_time : ∃ C : ℕ,0< C ∧ ∀ A B : List Bool,
     wordRealizer.time (A,B)≤ C*(A.length+B.length+1)^2 := by
   obtain ⟨C,hC,hiter⟩ := iterate_time
   obtain ⟨I,hI,hinit⟩ := initial_linear
   obtain ⟨O,hO,hout⟩ := revOutput_linear
   refine ⟨1000000000+C+5*I+15*O+20000,by positivity,?_⟩
   intro A B
   let z := A.length+B.length+1
   let s : State := (A,(B,(false,[])))
   let t : State := (step^[z]) s
   have hz : 1≤ z := by dsimp [z]; omega
   have hzsq : z≤ z^2 := by nlinarith
   have hvA := volume_bits A
   have hvB := volume_bits B
   have hvx : volume (A,B)≤4*z := by simp only [volume_pair]; dsimp [z]; omega
   have hvs : volume s≤7*z := by have hh := initial_volume A B; dsimp [s,z] at *; omega
   have hvt : volume t≤14*z := by have hh := iter_volume s z; dsimp [t]; omega
   have hvr : volume t.2.2.2≤ volume t := by
     rcases t with ⟨T,U,c,R⟩
     simp only [volume_pair]
     omega
   have hlen : t.2.2.2.length=z := by
     have hh := (iter_lists s z).2.2
     simpa [s] using hh
   have hinit0 := (hinit (A,B)).1
   have hinit1 : initialState.time (A,B)≤5*I*z^2 := by
     calc
       _ ≤ I*(volume (A,B)+1) := hinit0
       _ ≤ I*(5*z) := Nat.mul_le_mul_left _ (by omega)
       _ ≤ 5*I*z^2 := by nlinarith [Nat.mul_le_mul_left (5*I) hzsq]
   have hout0 := (hout t).1
   have hout1 : revOutput.time t≤15*O*z^2 := by
     calc
       _ ≤ O*(volume t+1) := hout0
       _ ≤ O*(15*z) := Nat.mul_le_mul_left _ (by omega)
       _ ≤ 15*O*z^2 := by nlinarith [Nat.mul_le_mul_left (15*O) hzsq]
   have hr := reverse_time t.2.2.2
   have hr1 : (Realizer.reverse : Realizer (fun A : List Bool => A.reverse)).time t.2.2.2≤6000*z^2 := by
     calc
       _ ≤ 200*(z+1)*(volume t.2.2.2+1) := by simpa only [hlen] using hr
       _ ≤ 200*(2*z)*(15*z) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
       _ = 6000*z^2 := by ring
   have hiter1 : stepRealizer.iterate.time (z,s)≤ C*z^2 := hiter A B
   have hlen1 : lengthBound.time (A,B)≤1000000000*z^2 := lengthBound_time A B
   have hvolZ : volume z=2*z+1 := volume_nat z
   have hcopy0 : 20*(volume (A,B)+volume z+volume s+1)+10*(volume (z,s)+1)+10*(volume t+1)+10*(volume t.2.2.2+1)≤10000*z^2 := by
     simp only [volume_pair,hvolZ]
     omega
   have hrealtime : wordRealizer.time (A,B)=lengthBound.time (A,B)+initialState.time (A,B)+
       20*(volume (A,B)+volume z+volume s+1)+stepRealizer.iterate.time (z,s)+10*(volume (z,s)+1)+
       revOutput.time t+10*(volume t+1)+
       (Realizer.reverse : Realizer (fun A : List Bool => A.reverse)).time t.2.2.2+10*(volume t.2.2.2+1) := by
     dsimp only [wordRealizer,word]
     simp only [Realizer.time_comp,Realizer.time_pair,Function.comp_apply,volume_reverse]
     rfl
   rw [hrealtime]
   change _≤(1000000000+C+5*I+15*O+20000)*z^2
   nlinarith only [hinit1,hout1,hr1,hiter1,hlen1,hcopy0]

end EdgeSublinearMWIS.Main.BinaryAdder
end

noncomputable section

open scoped Classical
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem nonempty_linear : Linear nonemptyBits := by
   apply linear_bool nonemptyBits 10000
   intro L
   exact Realizer.time_test_le (fun L : List Bool => !L.isEmpty) (by intro L; cases L <;> rfl) L

 theorem trimStep_linear : Linear trimStepRealizer := by
   have hkeep : Linear keepBit := linear_comp (linear_pair linear_fst (linear_comp linear_snd nonempty_linear)) linear_or
   have hcons : Linear (Realizer.cons : Realizer (fun x : Bool×List Bool => x.1::x.2)) := linear_cons
   have hnil : Linear (Realizer.nil : Realizer (fun _ : Bool×List Bool => ([] : List Bool))) :=
     linear_of _ 3 (by omega) (fun x => by change 2≤ _; omega) (fun x => by simp; omega)
   unfold trimStepRealizer
   apply linear_congr
   exact linear_comp (linear_pair hkeep linear_id) (linear_choose hcons hnil)

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem trimStep_volume (b : Bool) (T : List Bool) : volume (trimStep (b,T))≤ volume T+4 := by
   cases T with
   | nil => cases b <;> decide
   | cons a T => simp only [trimStep,List.cons_ne_nil,if_false,volume_cons]; have hb := volume_bool b; omega

 theorem trim_fold_time : ∃ C : ℕ,0< C ∧ ∀ (L T : List Bool),
     Realizer.foldTime trimStepRealizer T L≤ C*(L.length+1)*(volume L+volume T+4*L.length+1) := by
   obtain ⟨C,hC,hlin⟩ := trimStep_linear
   let K := 100*(C+1)
   refine ⟨K,by dsimp [K]; positivity,?_⟩
   intro L
   induction L with
   | nil =>
     intro T
     simp only [Realizer.foldTime,List.length_nil,volume_nil,Nat.zero_mul,Nat.zero_add,Nat.mul_one]
     dsimp [K]
     nlinarith
   | cons b L ih =>
     intro T
     let V := volume (b::L)+volume T+4*(b::L).length+1
     have hVpos : 1≤ V := by dsimp [V]; omega
     have hL := volume_pos L
     have hT := volume_pos T
     have hb := volume_bool b
     have hstep := trimStep_volume b T
     have hrec := ih (trimStep (b,T))
     have hsub : volume L+volume (trimStep (b,T))+4*L.length+1≤ V := by
       dsimp [V]
       simp only [volume_cons,List.length_cons]
       omega
     have hrec' : Realizer.foldTime trimStepRealizer (trimStep (b,T)) L≤ K*(L.length+1)*V :=
       hrec.trans (Nat.mul_le_mul_left _ hsub)
     have harg : volume (b,T)+1≤ V := by dsimp [V]; simp only [volume_cons,volume_pair,List.length_cons]; omega
     have htime : trimStepRealizer.time (b,T)≤ C*V :=
       ((hlin (b,T)).1).trans (Nat.mul_le_mul_left _ harg)
     have hcopy : 20*(volume (b::L)+volume T+volume (trimStep (b,T))+1)≤80*V := by
       have hh1 : volume (b::L)≤ V := by dsimp [V]; omega
       have hh2 : volume T≤ V := by dsimp [V]; omega
       have hh3 : volume (trimStep (b,T))≤ V := by dsimp [V]; omega
       omega
     have hcoeff : (C+80)*V≤ K*V := Nat.mul_le_mul_right _ (by dsimp [K]; omega)
     change trimStepRealizer.time (b,T)+Realizer.foldTime trimStepRealizer (trimStep (b,T)) L+
       20*(volume (b::L)+volume T+volume (trimStep (b,T))+1)≤ K*((b::L).length+1)*V
     simp only [List.length_cons]
     nlinarith only [htime,hrec',hcopy,hcoeff]

 theorem trim_time : ∃ C : ℕ,0< C ∧ ∀ L : List Bool,trimRealizer.time L≤ C*(L.length+1)^2 := by
   obtain ⟨C,hC,hfold⟩ := trim_fold_time
   refine ⟨10000*(C+1),by positivity,?_⟩
   intro L
   have hv := BinaryAdder.volume_bits L
   have hr := BinaryAdder.reverse_time L
   have hf := hfold L.reverse []
   simp only [List.length_reverse,volume_reverse,volume_nil] at hf
   have hf' : Realizer.foldTime trimStepRealizer [] L.reverse≤8*C*(L.length+1)^2 := by
     calc
       _ ≤ C*(L.length+1)*(volume L+1+4*L.length+1) := hf
       _ ≤ C*(L.length+1)*(8*(L.length+1)) := Nat.mul_le_mul_left _ (by omega)
       _ = _ := by ring
   have hr' : (Realizer.reverse : Realizer (fun L : List Bool => L.reverse)).time L≤1000*(L.length+1)^2 := by
     calc
       _ ≤ 200*(L.length+1)*(volume L+1) := hr
       _ ≤ 200*(L.length+1)*(5*(L.length+1)) := Nat.mul_le_mul_left _ (by omega)
       _ = _ := by ring
   have hnil : (Realizer.nil : Realizer (fun _ : List Bool => ([] : List Bool))).time L=2 := rfl
   have he : trimRealizer.time L=(Realizer.reverse : Realizer (fun L : List Bool => L.reverse)).time L+2+
       20*(volume L+volume L+1+1)+(2*volume (L.reverse,([] : List Bool))+6+Realizer.foldTime trimStepRealizer [] L.reverse)+
       10*(volume (L.reverse,([] : List Bool))+1) := by
     simp only [trimRealizer,Realizer.time_congr,Realizer.time_comp,Realizer.time_pair,hnil,volume_nil,Realizer.time_fold,Function.comp_apply,volume_reverse]
   rw [he]
   simp only [volume_pair,volume_reverse,volume_nil]
   nlinarith only [hr',hf',hv]

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α β γ : Type} [Coding α] [Coding β] [Coding γ]

theorem linear_polynomial {f : α → β} {R : Realizer f} (hR : Linear R) : PolyBound R := by
   obtain ⟨C,hC,hR⟩ := hR
   exact ⟨C,1,hC,by simpa only [pow_one] using hR⟩

 theorem polynomial_comp {f : α → β} {g : β → γ} {R : Realizer f} {S : Realizer g}
    (hR : PolyBound R) (hS : PolyBound S) : PolyBound (R.comp S) := by
   obtain ⟨C,q,hC,hR⟩ := hR
   obtain ⟨D,r,hD,hS⟩ := hS
   refine ⟨C+D*(C+1)^r+10*(C+1),q+q*r,by positivity,?_⟩
   intro x
   let z := volume x+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hq : 1≤ z^q := one_le_pow₀ hz
   have h1 := hR x
   change R.time x≤ C*z^q ∧ volume (f x)≤ C*z^q at h1
   have h2 := hS (f x)
   have hV : volume (f x)+1≤(C+1)*z^q := by change volume (f x)+1≤ _; nlinarith
   have hVp := Nat.pow_le_pow_left hV r
   have hPow : ((C+1)*z^q)^r=(C+1)^r*z^(q*r) := by rw [mul_pow,pow_mul]
   rw [hPow] at hVp
   have hqr : z^q≤ z^(q+q*r) := Nat.pow_le_pow_right hz (by omega)
   have hrr : z^(q*r)≤ z^(q+q*r) := Nat.pow_le_pow_right hz (by omega)
   have htime1 := h1.1.trans (Nat.mul_le_mul_left C hqr)
   have htime2 := h2.1.trans (Nat.mul_le_mul_left D hVp)
   have htime2 := htime2.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (D*(C+1)^r) hrr)
   have hcopy := (Nat.mul_le_mul_left 10 hV).trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (10*(C+1)) hqr)
   have hout := h2.2.trans (Nat.mul_le_mul_left D hVp)
   have hout := hout.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (D*(C+1)^r) hrr)
   constructor
   · rw [Realizer.time_comp]
     change _≤(C+D*(C+1)^r+10*(C+1))*z^(q+q*r)
     nlinarith only [htime1,htime2,hcopy]
   · change volume (g (f x))≤(C+D*(C+1)^r+10*(C+1))*z^(q+q*r)
     exact hout.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (z^(q+q*r)) (show D*(C+1)^r≤ C+D*(C+1)^r+10*(C+1) by omega))

 theorem polynomial_pair {f : α → β} {g : α → γ} {R : Realizer f} {S : Realizer g}
    (hR : PolyBound R) (hS : PolyBound S) : PolyBound (R.pair S) := by
   obtain ⟨C,q,hC,hR⟩ := hR
   obtain ⟨D,r,hD,hS⟩ := hS
   refine ⟨100*(C+D+1),q+r+1,by positivity,?_⟩
   intro x
   let z := volume x+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hp : z≤ z^(q+r+1) := by simpa only [pow_one] using Nat.pow_le_pow_right hz (by omega : 1≤ q+r+1)
   have hq : z^q≤ z^(q+r+1) := Nat.pow_le_pow_right hz (by omega)
   have hr : z^r≤ z^(q+r+1) := Nat.pow_le_pow_right hz (by omega)
   have h1 := hR x
   have h2 := hS x
   have ht1 := h1.1.trans (Nat.mul_le_mul_left C hq)
   have ht2 := h2.1.trans (Nat.mul_le_mul_left D hr)
   have hv1 := h1.2.trans (Nat.mul_le_mul_left C hq)
   have hv2 := h2.2.trans (Nat.mul_le_mul_left D hr)
   constructor
   · rw [Realizer.time_pair]
     change _≤100*(C+D+1)*z^(q+r+1)
     change z≤ z^(q+r+1) at hp
     have hsmall : R.time x+S.time x+20*(volume x+volume (f x)+volume (g x)+1)≤(21*C+21*D+20)*z^(q+r+1) := by
       have hp' : volume x+1≤ z^(q+r+1) := hp
       nlinarith only [ht1,ht2,hv1,hv2,hp']
     exact hsmall.trans (Nat.mul_le_mul_right _ (by omega))
   · simp only [volume_pair]
     change _≤100*(C+D+1)*z^(q+r+1)
     have hp1 : 1≤ z^(q+r+1) := one_le_pow₀ hz
     have hsmall : volume (f x)+volume (g x)+1≤(C+D+1)*z^(q+r+1) := by nlinarith only [hv1,hv2,hp1]
     exact hsmall.trans (Nat.mul_le_mul_right _ (by omega))

 theorem polynomial_congr {f f' : α → β} (R : Realizer f) (hf : ∀x,f x=f' x)
    (hR : PolyBound R) : PolyBound (R.congr hf) := by
   obtain ⟨C,q,hC,hR⟩ := hR
   refine ⟨C,q,hC,?_⟩
   intro x
   have hh := hR x
   refine ⟨?_,?_⟩
   · simpa only [Realizer.time_congr] using hh.1
   · rw [← hf x]
     exact hh.2

 theorem polynomial_choose {f g : α → β} {R : Realizer f} {S : Realizer g}
    (hR : PolyBound R) (hS : PolyBound S) : PolyBound (R.choose S) := by
   obtain ⟨C,q,hC,hR⟩ := hR
   obtain ⟨D,r,hD,hS⟩ := hS
   refine ⟨200*(C+D+1),q+r+1,by positivity,?_⟩
   rintro ⟨b,x⟩
   let z := volume (b,x)+1
   let p := z^(q+r+1)
   have hz : 1≤ z := by dsimp [z]; omega
   have hx : volume x+1≤ z := by dsimp [z]; simp only [volume_pair]; omega
   have hq : (volume x+1)^q≤ p := (Nat.pow_le_pow_left hx q).trans (Nat.pow_le_pow_right hz (by omega))
   have hr : (volume x+1)^r≤ p := (Nat.pow_le_pow_left hx r).trans (Nat.pow_le_pow_right hz (by omega))
   have hp : z≤ p := by simpa only [pow_one] using Nat.pow_le_pow_right hz (by omega : 1≤ q+r+1)
   have h1 := hR x
   have h2 := hS x
   have ht1 := h1.1.trans (Nat.mul_le_mul_left C hq)
   have ht2 := h2.1.trans (Nat.mul_le_mul_left D hr)
   have hv1 := h1.2.trans (Nat.mul_le_mul_left C hq)
   have hv2 := h2.2.trans (Nat.mul_le_mul_left D hr)
   constructor
   · simp only [Realizer.time_choose,Realizer.time_comp,Realizer.time_snd]
     change _≤200*(C+D+1)*p
     have hsmall : volume (b,x)+2+R.time x+10*(volume x+1)+(volume (b,x)+2+S.time x+10*(volume x+1))+
         30*(volume (b,x)+volume (f x)+volume (g x)+1)≤(31*C+31*D+100)*p := by
       dsimp [z] at hx hp
       nlinarith only [ht1,ht2,hv1,hv2,hx,hp]
     exact hsmall.trans (Nat.mul_le_mul_right _ (by omega))
   · change volume (if b then f x else g x)≤200*(C+D+1)*p
     split_ifs
     · exact hv1.trans (Nat.mul_le_mul_right _ (by omega))
     · exact hv2.trans (Nat.mul_le_mul_right _ (by omega))

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem bits_length_volume (L : List Bool) : L.length≤ volume L := by
   induction L with
   | nil => simp
   | cons b L ih => simp only [List.length_cons,volume_cons]; omega

 theorem word_polynomial : PolyBound BinaryAdder.wordRealizer := by
   obtain ⟨C,hC,hT⟩ := BinaryAdder.word_time
   refine ⟨C+5,2,by omega,?_⟩
   rintro ⟨A,B⟩
   have ha := bits_length_volume A
   have hb := bits_length_volume B
   have hV : A.length+B.length+1≤ volume (A,B)+1 := by simp only [volume_pair]; omega
   have hp := Nat.pow_le_pow_left hV 2
   have ht := (hT A B).trans (Nat.mul_le_mul_left C hp)
   have hv := BinaryAdder.volume_bits (BinaryAdder.word A B)
   rw [BinaryAdder.word_length] at hv
   have hz : 1≤ volume (A,B)+1 := by omega
   have hsq : volume (A,B)+1≤(volume (A,B)+1)^2 := by nlinarith
   constructor
   · exact ht.trans (Nat.mul_le_mul_right _ (by omega))
   · change volume (BinaryAdder.word A B)≤ _
     have hv' : volume (BinaryAdder.word A B)≤5*(volume (A,B)+1)^2 := by nlinarith
     exact hv'.trans (Nat.mul_le_mul_right _ (by omega))

 theorem trim_polynomial : PolyBound trimRealizer := by
   obtain ⟨C,hC,hT⟩ := trim_time
   refine ⟨C+5,2,by omega,?_⟩
   intro L
   have hlen := bits_length_volume L
   have hp := Nat.pow_le_pow_left (show L.length+1≤ volume L+1 by omega) 2
   have ht := (hT L).trans (Nat.mul_le_mul_left C hp)
   have hv := BinaryAdder.volume_bits (trim L)
   have htrim := trim_length L
   have hz : 1≤ volume L+1 := by omega
   have hsq : volume L+1≤(volume L+1)^2 := by nlinarith
   constructor
   · exact ht.trans (Nat.mul_le_mul_right _ (by omega))
   · have hv' : volume (trim L)≤5*(volume L+1)^2 := by nlinarith
     exact hv'.trans (Nat.mul_le_mul_right _ (by omega))

 theorem addThenTrim_polynomial : PolyBound addThenTrim :=
   polynomial_comp (polynomial_comp (polynomial_pair (linear_polynomial linear_snd) (linear_polynomial linear_fst)) word_polynomial) trim_polynomial
 theorem selectedSum_polynomial : PolyBound selectedSum :=
   polynomial_choose addThenTrim_polynomial (linear_polynomial linear_snd)
 theorem shiftedWord_polynomial : PolyBound shiftedWord := by
   have hf : Linear (Realizer.false : Realizer (fun _ : Bool×(List Bool×List Bool) => false)) :=
     linear_of _ 3 (by omega) (fun _ => by change 2≤ _; omega) (fun _ => by simp; omega)
   exact linear_polynomial (linear_comp (linear_pair hf (linear_comp linear_snd linear_fst)) linear_cons)
 theorem multiplyStep_polynomial : PolyBound multiplyStepRealizer := by
   unfold multiplyStepRealizer
   apply polynomial_congr
   exact polynomial_pair shiftedWord_polynomial selectedSum_polynomial

 theorem reverse_polynomial : PolyBound (Realizer.reverse : Realizer (fun L : List Bool => L.reverse)) := by
   refine ⟨201,2,by omega,?_⟩
   intro L
   have hlen := bits_length_volume L
   have hT := BinaryAdder.reverse_time L
   have hmul := Nat.mul_le_mul_right (200*(volume L+1)) (show L.length+1≤ volume L+1 by omega)
   have hv : volume L≤(volume L+1)^2 := by nlinarith
   constructor
   · have hh : 200*(L.length+1)*(volume L+1)≤200*(volume L+1)^2 := by nlinarith only [hmul]
     exact (hT.trans hh).trans (Nat.mul_le_mul_right _ (by omega))
   · rw [volume_reverse]
     exact hv.trans (Nat.le_mul_of_pos_left _ (by omega))

 theorem lengthBound_polynomial : PolyBound BinaryAdder.lengthBound := by
   refine ⟨1000000001,2,by omega,?_⟩
   rintro ⟨A,B⟩
   have hA := bits_length_volume A
   have hB := bits_length_volume B
   have hbase : A.length+B.length+1≤ volume (A,B)+1 := by simp only [volume_pair]; omega
   have hp := Nat.pow_le_pow_left hbase 2
   have ht := (BinaryAdder.lengthBound_time A B).trans (Nat.mul_le_mul_left 1000000000 hp)
   have hz : volume (A,B)+1≤(volume (A,B)+1)^2 := by nlinarith
   constructor
   · exact ht.trans (Nat.mul_le_mul_right _ (by omega))
   · change volume (A.length+B.length+1)≤ _
     rw [volume_nat]
     nlinarith

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α : Type} [Coding α]

 theorem iterate_coefficient (F D : ℕ) : 10000*F+10000*(D+3)≤100000*(F+D+10) := by omega
 theorem iterate_output_coefficient (F D : ℕ) : D+1≤100000*(F+D+10) := by omega

 theorem polynomial_iterate {f : α → α} {R : Realizer f} (hR : PolyBound R) (D : ℕ)
    (hg : ∀x,volume (f x)≤ volume x+D) : PolyBound R.iterate := by
   obtain ⟨C,q,hC,hR⟩ := hR
   let F := C*(D+2)^q
   refine ⟨100000*(F+D+10),q+2,by dsimp [F]; positivity,?_⟩
   rintro ⟨n,a⟩
   let z := volume (n,a)+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hn : n+1≤ z := by dsimp [z]; simp only [volume_pair,volume_nat]; omega
   have ha : volume a≤ z := by dsimp [z]; simp only [volume_pair]; omega
   have hiter (j : ℕ) : volume (f^[j] a)≤ volume a+D*j := by
     induction j with
     | zero => simp
     | succ j ih => rw [Function.iterate_succ_apply']; have hh := hg (f^[j] a); nlinarith
   have hV (j : ℕ) (hj : j≤ n) : volume (f^[j] a)≤(D+1)*z := by
     have hh := hiter j
     have hd := Nat.mul_le_mul_left D (show j≤ z by omega)
     nlinarith
   have hT (j : ℕ) (hj : j< n) : R.time (f^[j] a)≤ F*z^q := by
     have hh := (hR (f^[j] a)).1
     have hv := hV j hj.le
     have hbase : volume (f^[j] a)+1≤(D+2)*z := by nlinarith
     have ht := hh.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hbase q))
     simpa only [F,mul_pow,Nat.mul_assoc] using ht
   have ht := Realizer.time_iterate_le R n a (F*z^q) ((D+1)*z) hT hV
   have hq : z^(q+1)≤ z^(q+2) := Nat.pow_le_pow_right hz (by omega)
   have hq2 : z^2≤ z^(q+2) := Nat.pow_le_pow_right hz (by omega)
   have hze : z≤ z^(q+2) := by exact (show z≤ z^2 by nlinarith).trans hq2
   constructor
   · change _≤100000*(F+D+10)*z^(q+2)
     have hmul : (n+1)*(F*z^q+(D+1)*z+n+1)≤ z*(F*z^q+(D+3)*z) :=
       Nat.mul_le_mul hn (by nlinarith)
     have hmul' := Nat.mul_le_mul_left 10000 hmul
     have hp1 := Nat.mul_le_mul_left (10000*F) hq
     have hp2 := Nat.mul_le_mul_left (10000*(D+3)) hq2
     have hsmall : R.iterate.time (n,a)≤(10000*F+10000*(D+3))*z^(q+2) := by
       rw [pow_succ] at hp1
       nlinarith only [ht,hmul',hp1,hp2]
     have hcoef := iterate_coefficient F D
     exact hsmall.trans (Nat.mul_le_mul_right (z^(q+2)) hcoef)
   · change volume (f^[n] a)≤100000*(F+D+10)*z^(q+2)
     have hcoef := iterate_output_coefficient F D
     exact (hV n le_rfl).trans ((Nat.mul_le_mul_left (D+1) hze).trans (Nat.mul_le_mul_right (z^(q+2)) hcoef))

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.BinarySubtract
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem step_linear : Linear stepRealizer := by
   have hnot : Linear notA := linear_comp BinaryAdder.bitA_linear linear_not
   have hborrow : Linear borrowBit := linear_comp
     (linear_pair (linear_comp (linear_pair hnot (linear_comp (linear_pair BinaryAdder.bitB_linear BinaryAdder.bitC_linear) linear_or)) linear_and)
       (linear_comp (linear_pair BinaryAdder.bitB_linear BinaryAdder.bitC_linear) linear_and)) linear_or
   unfold stepRealizer
   apply linear_congr
   exact linear_pair (linear_comp linear_fst BinaryAdder.tailBits_linear)
     (linear_pair (linear_comp (linear_comp linear_snd linear_fst) BinaryAdder.tailBits_linear)
       (linear_pair hborrow (linear_comp (linear_pair BinaryAdder.sumBit_linear BinaryAdder.revOutput_linear) linear_cons)))

 theorem step_volume (s : State) : volume (step s)≤ volume s+6 := by
   rcases s with ⟨A,B,c,R⟩
   have hA : volume A.tail≤ volume A := by cases A <;> simp [volume_cons] <;> omega
   have hB : volume B.tail≤ volume B := by cases B <;> simp [volume_cons] <;> omega
   have hsum := volume_bool (xor (xor (A.headD false) (B.headD false)) c)
   have hcarry := volume_bool ((!A.headD false && (B.headD false || c))||(B.headD false && c))
   have hc : 1≤ volume c := volume_pos c
   simp only [step,volume_pair,volume_cons]
   omega

end EdgeSublinearMWIS.Main.BinarySubtract
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.BinarySubtract
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem raw_polynomial : PolyBound rawRealizer := by
   have hpre := polynomial_pair RawStack.lengthBound_polynomial (linear_polynomial BinaryAdder.initial_linear)
   have hiter := polynomial_iterate (linear_polynomial step_linear) 6 step_volume
   have hpost := polynomial_pair (linear_polynomial BinaryAdder.bitC_linear)
     (polynomial_comp (linear_polynomial BinaryAdder.revOutput_linear) RawStack.reverse_polynomial)
   unfold rawRealizer
   apply polynomial_congr
   exact polynomial_comp (polynomial_comp hpre hiter) hpost

 theorem less_polynomial : PolyBound lessRealizer :=
   polynomial_comp raw_polynomial (linear_polynomial linear_fst)

 theorem difference_polynomial : PolyBound differenceRealizer := by
   have hn : Linear (Realizer.nil : Realizer (fun _ : List Bool => ([] : List Bool))) :=
     linear_of _ 3 (by omega) (fun _ => by change 2≤ _; omega) (fun _ => by simp; omega)
   unfold differenceRealizer
   apply polynomial_congr
   exact polynomial_comp raw_polynomial (polynomial_choose (linear_polynomial hn) RawStack.trim_polynomial)

end EdgeSublinearMWIS.Main.BinarySubtract
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem divideStep_polynomial : PolyBound divideStepRealizer := by
   have hden : PolyBound divisionDen := linear_polynomial (linear_comp linear_snd linear_fst)
   have hr : PolyBound divisionOldR := linear_polynomial (linear_comp (linear_comp linear_snd linear_snd) linear_fst)
   have hq : PolyBound divisionOldQ := linear_polynomial (linear_comp (linear_comp linear_snd linear_snd) linear_snd)
   have hnew : PolyBound divisionNewR := polynomial_comp (polynomial_pair (linear_polynomial linear_fst) hr) (linear_polynomial linear_cons)
   have hp : PolyBound divisionPair := polynomial_pair hnew hden
   have ht : PolyBound divisionTest := polynomial_comp hp BinarySubtract.less_polynomial
   have hrem : PolyBound divisionRemainder := polynomial_comp (polynomial_pair ht hp)
     (polynomial_choose (polynomial_comp (linear_polynomial linear_fst) trim_polynomial) BinarySubtract.difference_polynomial)
   have hQ : PolyBound divisionQ := polynomial_comp (polynomial_pair (polynomial_comp ht (linear_polynomial linear_not)) hq) (linear_polynomial linear_cons)
   unfold divideStepRealizer
   apply polynomial_congr
   exact polynomial_pair hden (polynomial_pair hrem hQ)

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α β : Type} [Coding α] [Coding β]

 theorem fold_prefix_bound {f : α×β → β} (R : Realizer f) (xs : List α) (b : β) (T V : ℕ)
    (hvol : ∀j,j≤ xs.length → volume ((xs.take j).foldl (fun b a => f (a,b)) b)≤ V)
    (htime : ∀j (hj : j< xs.length),R.time (xs[j],(xs.take j).foldl (fun b a => f (a,b)) b)≤ T) :
    Realizer.foldTime R b xs≤ xs.length*(T+20*(volume xs+2*V+1))+1 := by
   induction xs generalizing b with
   | nil => simp [Realizer.foldTime]
   | cons a xs ih =>
     have hb : volume b≤ V := by simpa using hvol 0 (by simp)
     have hb' : volume (f (a,b))≤ V := by simpa using hvol 1 (by simp)
     have ht : R.time (a,b)≤ T := by
       have ht0 := htime 0 (by simp)
       change R.time (a,b)≤ T at ht0
       exact ht0
     have hvol' : ∀j,j≤ xs.length → volume ((xs.take j).foldl (fun b a => f (a,b)) (f (a,b)))≤ V := by
       intro j hj
       have hh := hvol (j+1) (by simp only [List.length_cons]; omega)
       simpa only [List.take_succ_cons,List.foldl_cons] using hh
     have htime' : ∀j (hj : j< xs.length),R.time (xs[j],(xs.take j).foldl (fun b a => f (a,b)) (f (a,b)))≤ T := by
       intro j hj
       have hh := htime (j+1) (by simp only [List.length_cons]; omega)
       simpa only [List.take_succ_cons,List.foldl_cons,List.getElem_cons_succ] using hh
     have hh := ih (f (a,b)) hvol' htime'
     simp only [Realizer.foldTime,List.length_cons] at hh ⊢
     have hvolxs : volume xs≤ volume (a::xs) := by simp only [volume_cons]; omega
     have hbound : xs.length*(T+20*(volume xs+2*V+1))≤ xs.length*(T+20*(volume (a::xs)+2*V+1)) :=
       Nat.mul_le_mul_left _ (by omega)
     nlinarith only [hh,ht,hb,hb',hbound]

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {β : Type} [Coding β]

 theorem bit_fold_envelope {f : Bool×β → β} (R : Realizer f) (C q : ℕ)
    (htime : ∀x,R.time x≤ C*(volume x+1)^q)
    (xs : List Bool) (acc : β) (z : ℕ) (hz : 1≤ z) (hlen : xs.length≤ z)
    (hxs : volume xs≤5*z)
    (hvol : ∀j,j≤ xs.length → volume ((xs.take j).foldl (fun b a => f (a,b)) acc)≤12*z) :
    R.fold.time (xs,acc)≤(C*17^q+2000)*z^(q+2) := by
   have hT (j : ℕ) (hj : j< xs.length) : R.time (xs[j],(xs.take j).foldl (fun b a => f (a,b)) acc)≤ C*17^q*z^q := by
     have hh := htime (xs[j],(xs.take j).foldl (fun b a => f (a,b)) acc)
     have hb := volume_bool xs[j]
     have hs := hvol j hj.le
     have hv : volume (xs[j],(xs.take j).foldl (fun b a => f (a,b)) acc)+1≤17*z := by simp only [volume_pair]; omega
     have ht := hh.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hv q))
     simpa only [mul_pow,Nat.mul_assoc] using ht
   have hf := fold_prefix_bound R xs acc (C*17^q*z^q) (12*z) hvol hT
   have hq1 : z^(q+1)≤ z^(q+2) := Nat.pow_le_pow_right hz (by omega)
   have hq2 : z^2≤ z^(q+2) := Nat.pow_le_pow_right hz (by omega)
   have hzgrow : z≤ z^2 := by nlinarith
   have hmul : xs.length*(C*17^q*z^q+20*(volume xs+2*(12*z)+1))≤ z*(C*17^q*z^q+600*z) := Nat.mul_le_mul hlen (by omega)
   have hqprod : z*(C*17^q*z^q)=C*17^q*z^(q+1) := by rw [pow_succ]; ring
   have hf' : Realizer.foldTime R acc xs≤(C*17^q+1000)*z^(q+2) := by
     have ht := Nat.mul_le_mul_left (C*17^q) hq1
     have hc := Nat.mul_le_mul_left 1000 hq2
     simp only [Nat.mul_add,hqprod] at hmul
     nlinarith only [hf,hmul,ht,hc,hzgrow,hz]
   have hacc : volume acc≤12*z := by simpa only [List.take_zero,List.foldl_nil] using hvol 0 (by omega)
   have hpow : z≤ z^(q+2) := hzgrow.trans hq2
   rw [Realizer.time_fold]
   simp only [volume_pair]
   nlinarith only [hf',hxs,hacc,hpow,hz]

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem division_prefix_volume (A B : List Bool) (j : ℕ) (hj : j≤ A.length) :
     volume ((A.reverse.take j).foldl (fun s b => divideStep (b,s)) (B,([],[])))≤12*(A.length+B.length+1) := by
   let L := A.reverse.take j
   let s := L.foldl (fun s b => divideStep (b,s)) (B,([],[]))
   have hb := divide_fold_base L B [] []
   have hr := divide_fold_rlength L B [] []
   have hq := divide_fold_qlength L B [] []
   have hlen : L.length≤ A.length := by dsimp [L]; simp only [List.length_take,List.length_reverse]; omega
   change s.1=B at hb
   change s.2.1.length≤[].length+L.length at hr
   change s.2.2.length=[].length+L.length at hq
   simp only [List.length_nil,Nat.zero_add] at hr hq
   have hvB := BinaryAdder.volume_bits s.1
   have hvR := BinaryAdder.volume_bits s.2.1
   have hvQ := BinaryAdder.volume_bits s.2.2
   rw [hb] at hvB
   change volume (s.1,(s.2.1,s.2.2))≤ _
   simp only [volume_pair]
   rw [hb]
   omega

 theorem division_fold_time : ∃ C q : ℕ,0< C ∧ ∀ A B : List Bool,
     divideStepRealizer.fold.time (A.reverse,(B,([],[])))≤ C*(A.length+B.length+1)^q := by
   obtain ⟨C,q,hC,hR⟩ := divideStep_polynomial
   refine ⟨C*17^q+2000,q+2,by positivity,?_⟩
   intro A B
   apply bit_fold_envelope divideStepRealizer C q (fun x => (hR x).1)
   · omega
   · simp only [List.length_reverse]; omega
   · rw [volume_reverse]
     have hA := BinaryAdder.volume_bits A
     omega
   · intro j hj
     exact division_prefix_volume A B j (by simpa only [List.length_reverse] using hj)

 theorem divideInitial_polynomial : PolyBound divideInitial := by
   have hn : Linear (Realizer.nil : Realizer (fun _ : List Bool×List Bool => ([] : List Bool))) :=
     linear_of _ 3 (by omega) (fun _ => by change 2≤ _; omega) (fun _ => by simp; omega)
   exact polynomial_pair (polynomial_comp (linear_polynomial linear_fst) reverse_polynomial)
     (polynomial_pair (linear_polynomial linear_snd) (polynomial_pair (linear_polynomial hn) (linear_polynomial hn)))

 theorem divisionFinish_polynomial : PolyBound divisionFinish :=
   polynomial_pair (polynomial_comp (linear_polynomial (linear_comp linear_snd linear_snd)) trim_polynomial)
     (polynomial_comp (linear_polynomial (linear_comp linear_snd linear_fst)) trim_polynomial)

 theorem divide_time : ∃ C q : ℕ,0< C ∧ ∀ A B : List Bool,
     divideRealizer.time (A,B)≤ C*(A.length+B.length+1)^q := by
   obtain ⟨C,q,hC,hfold⟩ := division_fold_time
   obtain ⟨I,p,hI,hinit⟩ := divideInitial_polynomial
   obtain ⟨D,r,hD,hpost⟩ := divisionFinish_polynomial
   let e := p+q+r+2
   refine ⟨I*5^p+C+D*13^r+1000,e,by positivity,?_⟩
   intro A B
   let z := A.length+B.length+1
   let initial : List Bool×DivisionState := (A.reverse,(B,([],[])))
   let final := A.reverse.foldl (fun s b => divideStep (b,s)) (B,([],[]))
   have hz : 1≤ z := by dsimp [z]; omega
   have hp : z^p≤ z^e := Nat.pow_le_pow_right hz (by dsimp [e]; omega)
   have hq : z^q≤ z^e := Nat.pow_le_pow_right hz (by dsimp [e]; omega)
   have hr : z^r≤ z^e := Nat.pow_le_pow_right hz (by dsimp [e]; omega)
   have hze : z≤ z^e := by simpa only [pow_one] using Nat.pow_le_pow_right hz (by dsimp [e]; omega : 1≤ e)
   have hA := BinaryAdder.volume_bits A
   have hB := BinaryAdder.volume_bits B
   have hvx : volume (A,B)+1≤5*z := by simp only [volume_pair]; dsimp [z]; omega
   have hvi : volume initial≤7*z := by dsimp [initial]; simp only [volume_pair,volume_nil,volume_reverse]; dsimp [z]; omega
   have hvf : volume final≤12*z := by
     have hh := division_prefix_volume A B A.length le_rfl
     rw [← List.length_reverse (as := A), List.take_length] at hh
     simpa only [List.length_reverse] using hh
   have hi : divideInitial.time (A,B)≤ I*5^p*z^e := by
     have hh := ((hinit (A,B)).1).trans (Nat.mul_le_mul_left I (Nat.pow_le_pow_left hvx p))
     simp only [mul_pow] at hh
     exact hh.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (I*5^p) hp)
   have hf : divideStepRealizer.fold.time initial≤ C*z^e := (hfold A B).trans (Nat.mul_le_mul_left C hq)
   have ho : divisionFinish.time final≤ D*13^r*z^e := by
     have hh := ((hpost final).1).trans (Nat.mul_le_mul_left D (Nat.pow_le_pow_left (show volume final+1≤13*z by omega) r))
     simp only [mul_pow] at hh
     exact hh.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (D*13^r) hr)
   have hcopy : 10*(volume initial+1)+10*(volume final+1)≤1000*z^e := by omega
   have heq : divideRealizer.time (A,B)=divideInitial.time (A,B)+divideStepRealizer.fold.time initial+
       10*(volume initial+1)+divisionFinish.time final+10*(volume final+1) := by
     dsimp only [divideRealizer,divide]
     simp only [Realizer.time_congr,Realizer.time_comp,Function.comp_apply]
     rfl
   rw [heq]
   change _≤(I*5^p+C+D*13^r+1000)*z^e
   nlinarith only [hi,hf,ho,hcopy]

 theorem divide_lengths (A B : List Bool) :
     (divide A B).1.length≤ A.length ∧ (divide A B).2.length≤ A.length := by
   have hr := divide_fold_rlength A.reverse B [] []
   have hq := divide_fold_qlength A.reverse B [] []
   simp only [List.length_nil,Nat.zero_add,List.length_reverse] at hr hq
   exact ⟨(trim_length _).trans hq.le,(trim_length _).trans hr⟩

 theorem divide_polynomial : PolyBound divideRealizer := by
   obtain ⟨C,q,hC,hT⟩ := divide_time
   refine ⟨C+12,q+1,by omega,?_⟩
   rintro ⟨A,B⟩
   let z := volume (A,B)+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hA := bits_length_volume A
   have hB := bits_length_volume B
   have hbase : A.length+B.length+1≤ z := by dsimp [z]; simp only [volume_pair]; omega
   have hp : (A.length+B.length+1)^q≤ z^(q+1) := (Nat.pow_le_pow_left hbase q).trans (Nat.pow_le_pow_right hz (by omega))
   have ht := (hT A B).trans (Nat.mul_le_mul_left C hp)
   have hvQ := BinaryAdder.volume_bits (divide A B).1
   have hvR := BinaryAdder.volume_bits (divide A B).2
   have hlen := divide_lengths A B
   have hpow : z≤ z^(q+1) := by simpa only [pow_one] using Nat.pow_le_pow_right hz (by omega : 1≤ q+1)
   constructor
   · exact ht.trans (Nat.mul_le_mul_right _ (by omega))
   · change volume ((divide A B).1,(divide A B).2)≤ _
     simp only [volume_pair]
     have hv : volume (divide A B).1+volume (divide A B).2+1≤12*z^(q+1) := by omega
     simpa only [z,volume_pair] using hv.trans (Nat.mul_le_mul_right (z^(q+1)) (show 12≤ C+12 from Nat.le_add_left _ _))

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α : Type} [Coding α]

 theorem polynomial_iterate_bounded {f : α → α} {R : Realizer f} (hR : PolyBound R) (E : ℕ)
    (hg : ∀x j,volume (f^[j] x)≤ E*(volume x+1)) : PolyBound R.iterate := by
   obtain ⟨C,q,hC,hR⟩ := hR
   let F := C*(E+1)^q
   refine ⟨100000*(F+E+10),q+2,by dsimp [F]; positivity,?_⟩
   rintro ⟨n,a⟩
   let z := volume (n,a)+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hn : n+1≤ z := by dsimp [z]; simp only [volume_pair,volume_nat]; omega
   have ha : volume a+1≤ z := by dsimp [z]; simp only [volume_pair]; omega
   have hV (j : ℕ) (_hj : j≤ n) : volume (f^[j] a)≤ E*z :=
     (hg a j).trans (Nat.mul_le_mul_left E ha)
   have hT (j : ℕ) (hj : j< n) : R.time (f^[j] a)≤ F*z^q := by
     have hh := (hR (f^[j] a)).1
     have hv := hV j hj.le
     have hbase : volume (f^[j] a)+1≤(E+1)*z := by nlinarith
     have ht := hh.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hbase q))
     simpa only [F,mul_pow,Nat.mul_assoc] using ht
   have ht := Realizer.time_iterate_le R n a (F*z^q) (E*z) hT hV
   have hq : z^(q+1)≤ z^(q+2) := Nat.pow_le_pow_right hz (by omega)
   have hq2 : z^2≤ z^(q+2) := Nat.pow_le_pow_right hz (by omega)
   have hze : z≤ z^(q+2) := (show z≤ z^2 by nlinarith).trans hq2
   constructor
   · change _≤100000*(F+E+10)*z^(q+2)
     have hmul : (n+1)*(F*z^q+E*z+n+1)≤ z*(F*z^q+(E+3)*z) := Nat.mul_le_mul hn (by nlinarith)
     have hmul' := Nat.mul_le_mul_left 10000 hmul
     have hp1 := Nat.mul_le_mul_left (10000*F) hq
     have hp2 := Nat.mul_le_mul_left (10000*(E+3)) hq2
     have hs : R.iterate.time (n,a)≤(10000*F+10000*(E+3))*z^(q+2) := by
       rw [pow_succ] at hp1
       nlinarith only [ht,hmul',hp1,hp2]
     exact hs.trans (Nat.mul_le_mul_right _ (iterate_coefficient F E))
   · change volume (f^[n] a)≤100000*(F+E+10)*z^(q+2)
     exact (hV n le_rfl).trans ((Nat.mul_le_mul_left E hze).trans
       (Nat.mul_le_mul_right _ (by have := iterate_output_coefficient F E; omega)))

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack.BinaryGcd
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem step_polynomial : PolyBound stepRealizer := by
   unfold stepRealizer
   apply polynomial_congr
   exact polynomial_comp
     (polynomial_pair (linear_polynomial (linear_comp linear_snd nonempty_linear)) (linear_polynomial linear_id))
     (polynomial_choose (polynomial_pair (linear_polynomial linear_snd)
       (polynomial_comp divide_polynomial (linear_polynomial linear_snd))) (linear_polynomial linear_id))

 theorem iterate_volume (s : List Bool×List Bool) (t : ℕ) : volume (step^[t] s)≤5*(volume s+1) := by
   rcases s with ⟨A,B⟩
   have hlen := length_iter (A,B) t
   dsimp only at hlen
   have hA := bits_length_volume A
   have hB := bits_length_volume B
   have hvA := BinaryAdder.volume_bits (step^[t] (A,B)).1
   have hvB := BinaryAdder.volume_bits (step^[t] (A,B)).2
   change volume ((step^[t] (A,B)).1,(step^[t] (A,B)).2)≤ _
   simp only [volume_pair]
   omega

 theorem iterate_polynomial : PolyBound stepRealizer.iterate :=
   polynomial_iterate_bounded step_polynomial 5 iterate_volume

theorem wordLength_polynomial : PolyBound BinaryAdder.wordLength := by
   refine ⟨1000002,2,by omega,?_⟩
   intro A
   have ht := BinaryAdder.wordLength_time A
   have hlen := bits_length_volume A
   have hp := Nat.pow_le_pow_left (show A.length+1≤ volume A+1 by omega) 2
   have hz : 1≤ volume A+1 := by omega
   have hpow : volume A+1≤(volume A+1)^2 := by nlinarith
   constructor
   · exact ht.trans ((Nat.mul_le_mul_left 1000000 hp).trans (Nat.mul_le_mul_right _ (by omega)))
   · simp only [volume_nat]
     omega

 theorem nat_add_polynomial : PolyBound Realizer.add := by
   refine ⟨10000001,2,by omega,?_⟩
   rintro ⟨a,b⟩
   have ht := Realizer.time_add_le a b
   have hbase : a+b+1≤ volume (a,b)+1 := by simp only [volume_pair,volume_nat]; omega
   have hp := Nat.pow_le_pow_left hbase 2
   have hv : volume (a+b)≤2*(volume (a,b)+1)^2 := by
     simp only [volume_nat,volume_pair]
     nlinarith
   constructor
   · exact ht.trans ((Nat.mul_le_mul_left 10000000 hp).trans (Nat.mul_le_mul_right _ (by omega)))
   · exact hv.trans (Nat.mul_le_mul_right _ (by omega))

 theorem iterationCount_polynomial : PolyBound iterationCount := by
   unfold iterationCount
   apply polynomial_congr
   exact polynomial_comp
     (polynomial_pair (polynomial_comp (linear_polynomial linear_snd) wordLength_polynomial)
       (polynomial_comp (linear_polynomial linear_snd) wordLength_polynomial))
     nat_add_polynomial

 theorem initial_polynomial : PolyBound initialRealizer :=
   polynomial_pair (polynomial_comp (linear_polynomial linear_fst) trim_polynomial)
     (polynomial_comp (linear_polynomial linear_snd) trim_polynomial)

 theorem gcd_polynomial : PolyBound gcdRealizer := by
   apply polynomial_comp _ (linear_polynomial linear_fst)
   unfold runRealizer
   apply polynomial_congr
   exact polynomial_comp (polynomial_pair iterationCount_polynomial initial_polynomial) iterate_polynomial

end EdgeSublinearMWIS.Main.RawStack.BinaryGcd
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem normalizeWords_polynomial : PolyBound normalizeWordsRealizer := by
   have h1 : PolyBound normalizeFirst := polynomial_comp
     (polynomial_comp (polynomial_pair (linear_polynomial (linear_comp linear_fst linear_fst)) (linear_polynomial linear_snd)) divide_polynomial)
     (linear_polynomial linear_fst)
   have h2 : PolyBound normalizeSecond := polynomial_comp
     (polynomial_comp (polynomial_pair (linear_polynomial (linear_comp linear_fst linear_snd)) (linear_polynomial linear_snd)) divide_polynomial)
     (linear_polynomial linear_fst)
   unfold normalizeWordsRealizer
   apply polynomial_congr
   exact polynomial_comp (polynomial_pair (linear_polynomial linear_id) BinaryGcd.gcd_polynomial) (polynomial_pair h1 h2)

 theorem normalizeWords_values (A B : List Bool) (hB : 0< value B) :
     value (normalizeWords A B).1=value A/(value A).gcd (value B) ∧
     value (normalizeWords A B).2=value B/(value A).gcd (value B) := by
   have hD : 0< value (BinaryGcd.gcd A B) := by rw [BinaryGcd.gcd_value]; exact Nat.gcd_pos_of_pos_right _ hB
   exact ⟨(divide_value A _ hD).1.trans (by rw [BinaryGcd.gcd_value]),
     (divide_value B _ hD).1.trans (by rw [BinaryGcd.gcd_value])⟩

 theorem normalizeWords_canonical (A B : List Bool) :
     trim (normalizeWords A B).1=(normalizeWords A B).1 ∧ trim (normalizeWords A B).2=(normalizeWords A B).2 :=
   ⟨trim_idem _,trim_idem _⟩

theorem signedValue_natAbs (b : Bool) (A : List Bool) : (signedValue b A).natAbs=value A := by
   cases b <;> simp [signedValue]

 theorem normalized_rat_num_den (z : ℤ) (d : ℕ) (hd : 0< d) :
     ((z : ℚ)/d).num.natAbs=z.natAbs/(z.natAbs.gcd d) ∧
     ((z : ℚ)/d).den=d/(z.natAbs.gcd d) := by
   have he : (z : ℚ)/(d : ℚ)=Rat.normalize z d (by omega) := by
     rw [Rat.normalize_eq_mkRat,Rat.mkRat_eq_divInt,Rat.divInt_eq_div]
     norm_cast
   rw [he,Rat.num_normalize,Rat.den_normalize]
   constructor
   · rw [Int.natAbs_ediv_of_dvd]
     · simp
     · exact Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
   · rfl

 theorem normalizeWords_rat (b : Bool) (A B : List Bool) (hB : 0< value B) :
     (normalizeWords A B).1=natBits (((signedValue b A : ℚ)/value B).num.natAbs) ∧
     (normalizeWords A B).2=natBits (((signedValue b A : ℚ)/value B).den) := by
   have hv := normalizeWords_values A B hB
   have hr := normalized_rat_num_den (signedValue b A) (value B) hB
   rw [signedValue_natAbs] at hr
   have hc := normalizeWords_canonical A B
   constructor
   · rw [canonical_eq_natBits _ hc.1,hv.1,← hr.1]
   · rw [canonical_eq_natBits _ hc.2,hv.2,← hr.2]

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem cons_fold_polynomial : PolyBound (Realizer.cons : Realizer (fun x : Bool×List Bool => x.1::x.2)).fold := by
   refine ⟨100000,3,by omega,?_⟩
   rintro ⟨A,B⟩
   let z := A.length+B.length+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hvol : ∀j,j≤ A.length → volume ((A.take j).foldl (fun s b => b::s) B)≤12*z := by
     intro j hj
     rw [Realizer.fold_cons_eq]
     have hv := BinaryAdder.volume_bits ((A.take j).reverse++B)
     simp only [List.length_append,List.length_reverse,List.length_take] at hv
     dsimp [z]
     omega
   have ht := bit_fold_envelope (Realizer.cons : Realizer (fun x : Bool×List Bool => x.1::x.2)) 3 1
     (fun x => by change volume x+2≤3*(volume x+1)^1; simp only [pow_one]; omega) A B z hz (by dsimp [z]; omega)
     (by have hh := BinaryAdder.volume_bits A; dsimp [z]; omega) hvol
   have hbase : z≤ volume (A,B)+1 := by
     have hA := bits_length_volume A
     have hB := bits_length_volume B
     dsimp [z]; simp only [volume_pair]; omega
   have hp := Nat.pow_le_pow_left hbase 3
   constructor
   · have he : 3*17^1+2000≤100000 := by norm_num
     exact ht.trans ((Nat.mul_le_mul_left _ hp).trans (Nat.mul_le_mul_right _ he))
   · change volume (A.foldl (fun s b => b::s) B)≤ _
     have hv := hvol A.length le_rfl
     rw [List.take_length] at hv
     have hh : z≤(volume (A,B)+1)^3 := hbase.trans (by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1≤ volume (A,B)+1) (by omega : 1≤3))
     have hs : volume (A.foldl (fun s b => b::s) B)≤12*(volume (A,B)+1)^3 := by omega
     exact hs.trans (Nat.mul_le_mul_right _ (by omega))

 theorem appendBits_polynomial : PolyBound appendBits := by
   unfold appendBits
   apply polynomial_congr
   exact polynomial_comp (polynomial_pair (polynomial_comp (linear_polynomial linear_fst) reverse_polynomial)
     (linear_polynomial linear_snd)) cons_fold_polynomial

theorem prependTrue_linear : Linear prependTrue := by
   have ht : Linear (Realizer.constant true : Realizer (fun _ : List Bool => true)) := linear_bool _ 2000 (fun L => by change (2*3+1)*(20*volume L+50*3+50)≤ _; omega)
   exact linear_comp (linear_pair ht linear_id) linear_cons
 
 theorem replicateTrue_polynomial : PolyBound replicateTrue := by
   have hn : Linear (Realizer.nil : Realizer (fun _ : ℕ => ([] : List Bool))) :=
     linear_of _ 3 (by omega) (fun _ => by change 2≤ _; omega) (fun _ => by simp; omega)
   unfold replicateTrue
   apply polynomial_congr
   apply polynomial_comp (polynomial_pair (linear_polynomial linear_id) (linear_polynomial hn))
   exact polynomial_iterate (linear_polynomial prependTrue_linear) 4 (fun L => by simp only [volume_cons,volume_bool_true]; omega)

theorem falseCons_linear : Linear falseCons := by
   have ht : Linear (Realizer.false : Realizer (fun _ : List Bool => false)) := linear_bool _ 3 (fun _ => by change 2≤ _; omega)
   exact linear_comp (linear_pair ht linear_id) linear_cons
 
 theorem prefix_polynomial : PolyBound prefixRealizer :=
   polynomial_comp (polynomial_pair (polynomial_comp BinaryGcd.wordLength_polynomial replicateTrue_polynomial)
     (linear_polynomial falseCons_linear)) appendBits_polynomial

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem rationalBits_polynomial : PolyBound rationalBitsRealizer := by
   have hs : PolyBound signRealizer := polynomial_comp
     (polynomial_pair (linear_polynomial linear_fst)
       (polynomial_comp (polynomial_comp (linear_polynomial (linear_comp linear_snd linear_fst)) trim_polynomial)
         (linear_polynomial nonempty_linear))) (linear_polynomial linear_and)
   have hn : PolyBound normalizedRealizer := polynomial_comp (linear_polynomial linear_snd) normalizeWords_polynomial
   have hu : PolyBound unsignedBitsRealizer := polynomial_comp
     (polynomial_pair (polynomial_comp (linear_polynomial linear_fst) prefix_polynomial)
       (polynomial_comp (linear_polynomial linear_snd) prefix_polynomial)) appendBits_polynomial
   exact polynomial_comp (polynomial_pair hs (polynomial_comp hn hu)) (linear_polynomial linear_cons)

 theorem rational_sign (b : Bool) (A B : List Bool) (hB : 0< value B) :
     rationalSign (b,(A,B))=decide ((((signedValue b A : ℚ)/value B).num)<0) := by
   have hv : (trim A).isEmpty=false ↔ 0< value A := by
     constructor
     · intro h
       have hn : trim A≠[] := by intro he; simp [he] at h
       have hh := BinaryGcd.value_positive (trim A) (trim_idem A) hn
       rwa [trim_value] at hh
     · intro h
       cases he : trim A with
       | nil => have hh := trim_value A; rw [he] at hh; simp [value] at hh; omega
       | cons a L => rfl
   have hneg : (((signedValue b A : ℚ)/value B).num<0) ↔ b=true ∧ 0< value A := by
     have hp : (0 : ℚ)< value B := by exact_mod_cast hB
     rw [Rat.num_neg,div_neg_iff]
     cases b <;> simp [signedValue,hp,not_lt_of_gt hp]
   cases b <;> cases he : (trim A).isEmpty <;> simp_all [rationalSign]

 theorem rationalBits_correct (b : Bool) (A B : List Bool) (hB : 0< value B) :
     rationalBits (b,(A,B))=encodeRat ((signedValue b A : ℚ)/value B) := by
   have hn := normalizeWords_rat b A B hB
   dsimp only [rationalBits]
   rw [hn.1,hn.2,prefix_natBits,prefix_natBits,rational_sign b A B hB]
   rfl

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem takeWordStep_linear : Linear takeWordStepRealizer := by
   unfold takeWordStepRealizer
   apply linear_congr
   exact linear_comp (linear_pair (linear_comp linear_fst nonempty_linear) linear_id)
     (linear_choose (linear_pair (linear_comp linear_fst BinaryAdder.tailBits_linear)
       (linear_comp (linear_pair (linear_comp linear_fst BinaryAdder.headBit_linear) linear_snd) linear_cons)) linear_id)

 theorem takeWordStep_volume (s : List Bool×List Bool) : volume (takeWordStep s)≤ volume s := by
   rcases s with ⟨L,R⟩
   cases L with
   | nil => rfl
   | cons a L => simp only [takeWordStep,List.isEmpty_cons,Bool.false_eq_true,if_false,List.tail_cons,List.headD_cons,volume_pair,volume_cons]; omega

theorem splitWord_polynomial : PolyBound splitWordRealizer := by
   have hn : Linear (Realizer.nil : Realizer (fun _ : List Bool×ℕ => ([] : List Bool))) :=
     linear_of _ 3 (by omega) (fun _ => by change 2≤ _; omega) (fun _ => by simp; omega)
   have hi := polynomial_iterate (linear_polynomial takeWordStep_linear) 0 (fun x => by simpa only [Nat.add_zero] using takeWordStep_volume x)
   unfold splitWordRealizer
   apply polynomial_congr
   exact polynomial_comp
     (polynomial_comp (polynomial_pair (linear_polynomial linear_snd)
       (polynomial_pair (linear_polynomial linear_fst) (linear_polynomial hn))) hi)
     (polynomial_pair (polynomial_comp (linear_polynomial linear_snd) reverse_polynomial) (linear_polynomial linear_fst))

theorem readWord_prefix (A rest : List Bool) : readWord (prefixBits A++rest)=(A,rest) := by
   have hk : ((prefixBits A++rest).takeWhile id).length=A.length := by
     simp only [prefixBits,List.append_assoc]
     have h (n : ℕ) : ((List.replicate n true++false::(A++rest)).takeWhile id).length=n := by
       induction n with
       | zero => simp
       | succ n ih => simpa using congrArg Nat.succ ih
     exact h A.length
   dsimp only [readWord]
   rw [hk]
   have hd : (prefixBits A++rest).drop (A.length+1)=A++rest := by
     simp only [prefixBits,List.append_assoc]
     rw [← List.drop_drop,List.drop_left' (by simp)]
     rfl
   rw [hd]
   simp only [splitWord,List.take_left,List.drop_left]

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α β : Type} [Coding α] [Coding β]

 theorem linear_constant (b : β) : Linear (Realizer.constant b : Realizer (fun _ : α => b)) := by
   let C := (2*volume b+1)*(50*volume b+70)+volume b+1
   refine linear_of _ C (by dsimp [C]; positivity) ?_ ?_
   · intro x
     change (2*volume b+1)*(20*volume x+50*volume b+50)≤ C*(volume x+1)
     have hb : 20*volume x+50*volume b+50≤(50*volume b+70)*(volume x+1) := by
       nlinarith [Nat.zero_le (volume b*volume x)]
     have hh := Nat.mul_le_mul_left (2*volume b+1) hb
     have hc : (2*volume b+1)*(50*volume b+70)≤ C := by dsimp [C]; omega
     exact hh.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (volume x+1) hc)
   · intro x
     change volume b≤ C*(volume x+1)
     have hc : volume b≤ C := by dsimp [C]; omega
     exact hc.trans (Nat.le_mul_of_pos_right _ (by omega))

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem leadingStep_polynomial : PolyBound leadingStepRealizer := by
   obtain ⟨C,hC⟩ := Costs.leadingStepCost
   refine ⟨C+10,1,by omega,?_⟩
   rintro ⟨a,b,k⟩
   have ht := hC (a,(b,k))
   simp only [pow_one] at ht
   have hbase : k+2≤ volume (a,(b,k))+1 := by simp only [volume_pair,volume_nat]; omega
   have hv : volume (Binary.leadingStep (a,(b,k)))≤ volume (a,(b,k))+5 := by
     cases a <;> cases b <;> simp [Binary.leadingStep,volume_pair,volume_nat] <;> omega
   constructor
   · change _≤(C+10)*(volume (a,(b,k))+1)^1
     rw [pow_one]
     exact ht.trans ((Nat.mul_le_mul_left C hbase).trans (by nlinarith))
   · rw [pow_one]
     nlinarith

 theorem leading_fold_volume (L : List Bool) (b : Bool) (k : ℕ) :
     volume (L.foldl (fun s a => Binary.leadingStep (a,s)) (b,k))≤2*(k+L.length)+5 := by
   have hc := Binary.leading_fold L b k
   have hlen : Binary.leading L≤ L.length := by exact (List.takeWhile_sublist _).length_le
   have hb := volume_bool (L.foldl (fun s a => Binary.leadingStep (a,s)) (b,k)).1
   change volume ((L.foldl (fun s a => Binary.leadingStep (a,s)) (b,k)).1,
     (L.foldl (fun s a => Binary.leadingStep (a,s)) (b,k)).2)≤ _
   simp only [volume_pair,volume_nat,hc]
   split_ifs <;> omega

 theorem leading_fold_polynomial : PolyBound leadingStepRealizer.fold := by
   obtain ⟨C,q,hC,hR⟩ := leadingStep_polynomial
   refine ⟨C*17^q+2010,q+2,by positivity,?_⟩
   rintro ⟨L,b,k⟩
   let z := volume (L,(b,k))+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hL := bits_length_volume L
   have hbase : k+L.length+1≤ z := by dsimp [z]; simp only [volume_pair,volume_nat]; omega
   have hvol : ∀j,j≤ L.length → volume ((L.take j).foldl (fun s a => Binary.leadingStep (a,s)) (b,k))≤12*z := by
     intro j hj
     have hh := leading_fold_volume (L.take j) b k
     simp only [List.length_take] at hh
     omega
   have ht := bit_fold_envelope leadingStepRealizer C q (fun x => (hR x).1) L (b,k) z hz
     (by omega) (by dsimp [z]; simp only [volume_pair]; omega) hvol
   have hv := hvol L.length le_rfl
   rw [List.take_length] at hv
   have hp : z≤ z^(q+2) := by simpa only [pow_one] using Nat.pow_le_pow_right hz (by omega : 1≤ q+2)
   constructor
   · exact ht.trans (Nat.mul_le_mul_right _ (by omega))
   · change volume (L.foldl (fun s a => Binary.leadingStep (a,s)) (b,k))≤ _
     exact hv.trans ((Nat.mul_le_mul_left 12 hp).trans (Nat.mul_le_mul_right _ (by omega)))

theorem leading_polynomial : PolyBound leadingRealizer := by
   unfold leadingRealizer
   apply polynomial_congr
   exact polynomial_comp (polynomial_comp (polynomial_pair (linear_polynomial linear_id)
     (linear_polynomial (linear_constant (true,0)))) leading_fold_polynomial) (linear_polynomial linear_snd)

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem succ_linear : Linear Realizer.succ := by
   refine linear_of _ 300 (by omega) (fun n => (Realizer.time_succ_le n).trans (by simp only [volume_nat]; omega)) ?_
   intro n
   simp only [volume_nat]
   omega

theorem skipPrefix_polynomial : PolyBound skipPrefixRealizer := by
   unfold skipPrefixRealizer
   apply polynomial_congr
   exact polynomial_comp (polynomial_comp
     (polynomial_pair (linear_polynomial linear_id) (polynomial_comp leading_polynomial (linear_polynomial succ_linear)))
     splitWord_polynomial) (linear_polynomial linear_snd)
 theorem readWord_polynomial : PolyBound readWordRealizer := by
   unfold readWordRealizer
   apply polynomial_congr
   exact polynomial_comp (polynomial_pair skipPrefix_polynomial leading_polynomial) splitWord_polynomial

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem readRational_polynomial : PolyBound readRationalRealizer := by
   have hn : PolyBound numeratorRealizer := polynomial_comp (linear_polynomial BinaryAdder.tailBits_linear) readWord_polynomial
   have hd : PolyBound denominatorRealizer := polynomial_comp (polynomial_comp hn (linear_polynomial linear_snd)) readWord_polynomial
   exact polynomial_pair (polynomial_pair (linear_polynomial BinaryAdder.headBit_linear)
     (polynomial_pair (polynomial_comp hn (linear_polynomial linear_fst)) (polynomial_comp hd (linear_polynomial linear_fst))))
     (polynomial_comp hd (linear_polynomial linear_snd))

 theorem readRational_prefix (b : Bool) (A B rest : List Bool) :
     readRational (b::(prefixBits A++prefixBits B++rest))=((b,(A,B)),rest) := by
   simp only [readRational,List.tail_cons,List.headD_cons,List.append_assoc,readWord_prefix]

 theorem readRational_code (q : RationalCode) (rest : List Bool) :
     readRational (q.bits++rest)=((decide (q.numerator<0),(natBits q.numerator.natAbs,natBits q.denominator)),rest) := by
   have he : q.bits++rest=decide (q.numerator<0)::
       (prefixBits (natBits q.numerator.natAbs)++prefixBits (natBits q.denominator)++rest) := by
     simp only [RationalCode.bits,encodeInt,prefix_natBits,List.singleton_append,List.cons_append,List.append_assoc,List.nil_append]
   rw [he,readRational_prefix]

 theorem signedValue_encode (z : ℤ) : signedValue (decide (z<0)) (natBits z.natAbs)=z := by
   cases z <;> simp [signedValue,value_natBits] <;> omega

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem boolNat_linear : Linear boolNat := by
   refine linear_of _ 3 (by omega) (fun b => by change volume b+2≤ _; omega) ?_
   intro b
   cases b <;> decide

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped BigOperators
open EdgeSublinearMWIS.Main
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.EncodingBounds

 theorem natBits_length (n : ℕ) : (natBits n).length ≤ n := by
  simpa only [natBits, List.length_map] using
    (Nat.digits_length_le_iff (by decide : 1 < 2) n).mpr (show n < 2 ^ n from Nat.lt_two_pow_self)

end EdgeSublinearMWIS.Main.EncodingBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem readWord_encoded (n : ℕ) (rest : List Bool) : readWord (encodeNat n++rest)=(natBits n,rest) := by
   rw [← prefix_natBits,readWord_prefix]

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem volume_take_drop (L : List Bool) (k : ℕ) : volume (L.take k)+volume (L.drop k)=volume L+1 := by
   have hh := volume_append (L.take k) (L.drop k)
   rw [List.take_append_drop] at hh
   omega
 theorem volume_drop_le (L : List Bool) (k : ℕ) : volume (L.drop k)≤ volume L := by
   have hh := volume_take_drop L k
   have hp := volume_pos (L.take k)
   omega
 theorem readWord_volume (L : List Bool) : volume (readWord L).1+volume (readWord L).2≤ volume L+1 := by
   dsimp only [readWord,splitWord]
   have hh := volume_take_drop (L.drop ((L.takeWhile id).length+1)) ((L.takeWhile id).length)
   have hd := volume_drop_le L ((L.takeWhile id).length+1)
   omega
 theorem readRational_volume (L : List Bool) : volume (readRational L).1+volume (readRational L).2≤ volume L+7 := by
   have hA := readWord_volume L.tail
   have hB := readWord_volume (readWord L.tail).2
   have ht : volume L.tail≤ volume L := by cases L <;> simp [volume_cons] <;> omega
   have hs := volume_bool (L.headD false)
   dsimp only [readRational]
   simp only [volume_pair]
   omega

theorem batchStep_polynomial : PolyBound batchStepRealizer :=
   polynomial_pair (polynomial_comp (polynomial_comp (linear_polynomial linear_fst) readRational_polynomial) (linear_polynomial linear_snd))
     (polynomial_comp (polynomial_pair
       (polynomial_comp (polynomial_comp (linear_polynomial linear_fst) readRational_polynomial) (linear_polynomial linear_fst))
       (linear_polynomial linear_snd)) (linear_polynomial linear_cons))
 theorem batchStep_volume (s : BatchState) : volume (batchStep s)≤ volume s+8 := by
   rcases s with ⟨L,R⟩
   have hv := readRational_volume L
   simp only [batchStep,volume_pair,volume_cons]
   omega

theorem readMany_polynomial : PolyBound readManyRealizer := by
   have hn : Linear (Realizer.nil : Realizer (fun _ : ℕ×List Bool => ([] : List SignedWords))) :=
     linear_of _ 3 (by omega) (fun _ => by change 2≤ _; omega) (fun _ => by simp; omega)
   unfold readManyRealizer
   refine polynomial_comp (polynomial_comp (polynomial_pair (linear_polynomial linear_fst)
     (polynomial_pair (linear_polynomial linear_snd) (linear_polynomial hn)))
       (polynomial_iterate batchStep_polynomial 8 batchStep_volume))
     (polynomial_pair (polynomial_comp (linear_polynomial linear_snd) ?_) (linear_polynomial linear_fst))
   
   refine ⟨201,2,by omega,?_⟩
   intro L
   have hlen : L.length≤ volume L := by
     induction L with
     | nil => simp
     | cons a L ih => simp only [List.length_cons,volume_cons]; omega
   have ht := Uniform.time_reverse (I:=Unit) (α:=fun _ => SignedWords) () L
   have hp : L.length+1≤ volume L+1 := by omega
   have hm := Nat.mul_le_mul_right (200*(volume L+1)) hp
   constructor
   · change Realizer.reverse.time L≤ _
     have he : 200*(L.length+1)*(volume L+1)≤200*(volume L+1)^2 := by nlinarith only [hm]
     exact ht.trans (he.trans (Nat.mul_le_mul_right _ (by omega)))
   · rw [volume_reverse]
     nlinarith

end EdgeSublinearMWIS.Main.RawStack

namespace EdgeSublinearMWIS.Main.RawStack
 
 theorem batchStep_codes (qs : List RationalCode) (rest : List Bool) (acc : List SignedWords) :
     batchStep^[qs.length] (qs.flatMap RationalCode.bits++rest,acc)=
       (rest,(qs.map codeWords).reverse++acc) := by
   induction qs generalizing acc with
   | nil => simp
   | cons q qs ih =>
     rw [List.length_cons,Function.iterate_succ_apply]
     simp only [List.flatMap_cons,List.append_assoc,batchStep,readRational_code]
     rw [ih,List.map_cons,List.reverse_cons]
     simp only [List.append_assoc,List.singleton_append,codeWords]
 theorem readMany_codes (qs : List RationalCode) (rest : List Bool) :
     readMany qs.length (qs.flatMap RationalCode.bits++rest)=(qs.map codeWords,rest) := by
   dsimp only [readMany]
   rw [batchStep_codes]
   simp
end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α : Type} [Coding α]

 theorem growth_coefficient (F E : ℕ) : 10000*F+10000*E+10000≤100000*(F+E+10) := by omega
 theorem growth_output_coefficient (F E : ℕ) : E≤100000*(F+E+10) := by omega

 theorem polynomial_iterate_growth {f : α → α} {R : Realizer f} (hR : PolyBound R) (E r : ℕ)
    (hg : ∀x j,volume (f^[j] x)≤ E*(volume x+j+1)^r) : PolyBound R.iterate := by
   obtain ⟨C,q,hC,hR⟩ := hR
   let F := C*(E+1)^q
   let e := r*q+r+2
   refine ⟨100000*(F+E+10),e,by dsimp [F]; positivity,?_⟩
   rintro ⟨n,a⟩
   let z := volume (n,a)+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hn : n+1≤ z := by dsimp [z]; simp only [volume_pair,volume_nat]; omega
   have ha : volume a+n+1≤ z := by dsimp [z]; simp only [volume_pair,volume_nat]; omega
   have hV (j : ℕ) (hj : j≤ n) : volume (f^[j] a)≤ E*z^r :=
     (hg a j).trans (Nat.mul_le_mul_left E (Nat.pow_le_pow_left (by omega) r))
   have hT (j : ℕ) (hj : j< n) : R.time (f^[j] a)≤ F*z^(r*q) := by
     have hh := (hR (f^[j] a)).1
     have hv := hV j hj.le
     have hp : 1≤ z^r := one_le_pow₀ hz
     have hbase : volume (f^[j] a)+1≤(E+1)*z^r := by nlinarith
     have ht := hh.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hbase q))
     simpa only [F,mul_pow,pow_mul,Nat.mul_assoc] using ht
   have ht := Realizer.time_iterate_le R n a (F*z^(r*q)) (E*z^r) hT hV
   have hq : z^(r*q+1)≤ z^e := Nat.pow_le_pow_right hz (by dsimp [e]; omega)
   have hr : z^(r+1)≤ z^e := Nat.pow_le_pow_right hz (by dsimp [e]; omega)
   have h2 : z^2≤ z^e := Nat.pow_le_pow_right hz (by dsimp [e]; omega)
   constructor
   · change _≤100000*(F+E+10)*z^e
     have hm := Nat.mul_le_mul hn (show F*z^(r*q)+E*z^r+n+1≤ F*z^(r*q)+E*z^r+z by omega)
     have hm' := Nat.mul_le_mul_left 10000 hm
     have hpq := Nat.mul_le_mul_left (10000*F) hq
     have hpr := Nat.mul_le_mul_left (10000*E) hr
     have hp2 := Nat.mul_le_mul_left 10000 h2
     have hs : R.iterate.time (n,a)≤(10000*F+10000*E+10000)*z^e := by
       rw [pow_succ] at hpq hpr
       nlinarith only [ht,hm',hpq,hpr,hp2]
     exact hs.trans (Nat.mul_le_mul_right _ (growth_coefficient F E))
   · change volume (f^[n] a)≤100000*(F+E+10)*z^e
     have hp := Nat.pow_le_pow_right hz (by dsimp [e]; omega : r≤ e)
     have hh := (hV n le_rfl).trans (Nat.mul_le_mul_left E hp)
     exact hh.trans (Nat.mul_le_mul_right _ (growth_output_coefficient F E))

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α β γ : Type} [Coding α] [Coding β] [Coding γ]

 theorem length_volume (L : List α) : L.length≤ volume L := by
   induction L with
   | nil => simp
   | cons a L ih => simp only [List.length_cons,volume_cons]; omega
 
 theorem mapEnvironment_time {f : α×γ → β} (R : Realizer f) (x : List α×γ) :
     (mapEnvironment R).time x=(R.uniform Unit).map.time () x := rfl

 theorem polynomial_mapEnvironment {f : α×γ → β} {R : Realizer f} (hR : PolyBound R) : PolyBound (mapEnvironment R) := by
   obtain ⟨C,q,hC,hR⟩ := hR
   refine ⟨100000*(C+10),q+2,by positivity,?_⟩
   rintro ⟨xs,e⟩
   let z := volume (xs,e)+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hlen := length_volume xs
   have hlenz : xs.length+1≤ z := by dsimp [z]; simp only [volume_pair]; omega
   have hvolz : volume xs+volume e+1≤ z := by dsimp [z]; simp only [volume_pair]; omega
   have hq : z^q≤ z^(q+1) := Nat.pow_le_pow_right hz (by omega)
   have hze : z≤ z^(q+1) := by simpa only [pow_one] using Nat.pow_le_pow_right hz (by omega : 1≤ q+1)
   have hp1 : 1≤ z^(q+1) := one_le_pow₀ hz
   have hbounds (a : α) (ha : a∈xs) : R.time (a,e)≤ C*z^q ∧ volume (f (a,e))≤ C*z^q := by
     have hv := volume_mem_le ha
     have hbase : volume (a,e)+1≤ z := by dsimp [z]; simp only [volume_pair]; omega
     have hh := hR (a,e)
     exact ⟨hh.1.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hbase q)),
       hh.2.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hbase q))⟩
   have hout : volume (xs.map (fun a => f (a,e)))≤(C+2)*z^(q+1) := by
     have hh := volume_list_le (xs.map (fun a => f (a,e))) (C*z^q) (by
       intro b hb
       obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
       exact (hbounds a ha).2)
     rw [List.length_map] at hh
     have hm := Nat.mul_le_mul (show xs.length≤ z by omega) (show C*z^q+1≤ C*z^q+1 by rfl)
     have he : z*(C*z^q+1)=C*z^(q+1)+z := by rw [pow_succ]; ring
     rw [he] at hm
     nlinarith only [hh,hm,hze,hp1]
   have ht := Uniform.time_map (R.uniform Unit) () xs e (C*z^q) (fun a ha => (hbounds a ha).1)
   rw [Nat.mul_assoc] at ht
   have hinner : C*z^q+volume xs+volume e+volume (xs.map (fun a => f (a,e)))+1≤(2*C+6)*z^(q+1) := by
     have htime := Nat.mul_le_mul_left C hq
     nlinarith only [htime,hout,hvolz,hze,hp1]
   have hmul := Nat.mul_le_mul_left 30000 (Nat.mul_le_mul hlenz hinner)
   have he : 30000*(z*((2*C+6)*z^(q+1)))=30000*(2*C+6)*z^(q+2) := by rw [pow_succ]; ring
   rw [he] at hmul
   have hcoef : 30000*(2*C+6)≤100000*(C+10) := by omega
   constructor
   · rw [mapEnvironment_time]
     change (R.uniform Unit).map.time () (xs,e)≤100000*(C+10)*z^(q+2)
     have hh : (R.uniform Unit).map.time () (xs,e)≤30000*(2*C+6)*z^(q+2) := ht.trans hmul
     exact hh.trans (Nat.mul_le_mul_right (z^(q+2)) hcoef)
   · change volume (xs.map (fun a => f (a,e)))≤ _
     have hp := Nat.pow_le_pow_right hz (by omega : q+1≤ q+2)
     exact hout.trans ((Nat.mul_le_mul_left (C+2) hp).trans (Nat.mul_le_mul_right _ (by omega)))

theorem polynomial_mapList {f : α → β} {R : Realizer f} (hR : PolyBound R) : PolyBound (mapList R) := by
   have hu : Linear (Realizer.unit : Realizer (fun _ : List α => ())) :=
     linear_of _ 3 (by omega) (fun _ => by change 2≤ _; omega) (fun _ => by simp; omega)
   unfold mapList
   apply polynomial_congr
   exact polynomial_comp (polynomial_pair (linear_polynomial linear_id) (linear_polynomial hu))
     (polynomial_mapEnvironment (polynomial_comp (linear_polynomial linear_fst) hR))

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem multiply_prefix_volume (A B : List Bool) (j : ℕ) (hj : j≤ B.length) :
     volume ((B.take j).foldl (fun s b => multiplyStep (b,s)) (A,[]))≤12*(A.length+B.length+1) := by
   let s := (B.take j).foldl (fun s b => multiplyStep (b,s)) (A,[])
   have hfirst := multiply_first_length A (B.take j) []
   have hsecond := multiply_prefix_length A B j
   have htake : (B.take j).length≤ B.length := by simpa only [List.length_take] using Nat.min_le_right j B.length
   have hvA := BinaryAdder.volume_bits s.1
   have hvB := BinaryAdder.volume_bits s.2
   change s.1.length=A.length+(B.take j).length at hfirst
   change s.2.length≤ A.length+B.length at hsecond
   change volume (s.1,s.2)≤ _
   simp only [volume_pair]
   omega

 theorem multiply_fold_time : ∃ C q : ℕ,0< C ∧ ∀ A B : List Bool,
     multiplyStepRealizer.fold.time (B,(A,[]))≤ C*(A.length+B.length+1)^q := by
   obtain ⟨C,q,hC,hpoly⟩ := multiplyStep_polynomial
   refine ⟨C*17^q+2000,q+2,by positivity,?_⟩
   intro A B
   let z := A.length+B.length+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hvB : volume B≤5*z := by have hh := BinaryAdder.volume_bits B; dsimp [z]; omega
   have hvA : volume A≤5*z := by have hh := BinaryAdder.volume_bits A; dsimp [z]; omega
   have hvol := multiply_prefix_volume A B
   have htime (j : ℕ) (hj : j< B.length) :
       multiplyStepRealizer.time (B[j],(B.take j).foldl (fun s b => multiplyStep (b,s)) (A,[]))≤ C*17^q*z^q := by
     have hh := (hpoly (B[j],(B.take j).foldl (fun s b => multiplyStep (b,s)) (A,[]))).1
     have hb := volume_bool B[j]
     have hs := hvol j hj.le
     have hv : volume (B[j],(B.take j).foldl (fun s b => multiplyStep (b,s)) (A,[]))+1≤17*z := by
       simp only [volume_pair]
       change _≤17*z
       change _≤12*z at hs
       omega
     have hp := Nat.pow_le_pow_left hv q
     have ht := hh.trans (Nat.mul_le_mul_left C hp)
     simpa only [mul_pow,Nat.mul_assoc] using ht
   have hf := fold_prefix_bound multiplyStepRealizer B (A,[]) (C*17^q*z^q) (12*z) hvol htime
   have hBL : B.length≤ z := by dsimp [z]; omega
   have hq1 : z^(q+1)≤ z^(q+2) := Nat.pow_le_pow_right hz (by omega)
   have hq2 : z^2≤ z^(q+2) := Nat.pow_le_pow_right hz (by omega)
   have hzgrow : z≤ z^2 := by nlinarith
   have hmul : B.length*(C*17^q*z^q+20*(volume B+2*(12*z)+1))≤ z*(C*17^q*z^q+600*z) := by
     apply Nat.mul_le_mul hBL
     omega
   have hqprod : z*(C*17^q*z^q)=C*17^q*z^(q+1) := by rw [pow_succ]; ring
   have hf' : Realizer.foldTime multiplyStepRealizer (A,[]) B≤(C*17^q+1000)*z^(q+2) := by
     have ht := Nat.mul_le_mul_left (C*17^q) hq1
     have hc := Nat.mul_le_mul_left 1000 hq2
     simp only [Nat.mul_add,hqprod] at hmul
     nlinarith only [hf,hmul,ht,hc,hzgrow,hz]
   rw [Realizer.time_fold]
   simp only [volume_pair,volume_nil]
   change _≤(C*17^q+2000)*z^(q+2)
   have hpow : z≤ z^(q+2) := hzgrow.trans hq2
   nlinarith only [hf',hvA,hvB,hpow,hz]

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem multiplyInitial_linear : Linear multiplyInitial := by
   have hn : Linear (Realizer.nil : Realizer (fun _ : List Bool×List Bool => ([] : List Bool))) :=
     linear_of _ 3 (by omega) (fun _ => by change 2≤ _; omega) (fun _ => by simp; omega)
   exact linear_pair linear_snd (linear_pair linear_fst hn)

 theorem multiply_time : ∃ C q : ℕ,0< C ∧ ∀ A B : List Bool,
     multiplyRealizer.time (A,B)≤ C*(A.length+B.length+1)^q := by
   obtain ⟨C,q,hC,hfold⟩ := multiply_fold_time
   obtain ⟨I,hI,hinit⟩ := multiplyInitial_linear
   let post := (Realizer.snd : Realizer (Prod.snd : List Bool×List Bool → List Bool)).comp trimRealizer
   have hp : PolyBound post := polynomial_comp (linear_polynomial linear_snd) trim_polynomial
   obtain ⟨D,r,hD,hpost⟩ := hp
   let e := q+r+2
   refine ⟨5*I+C+D*13^r+1000,e,by positivity,?_⟩
   intro A B
   let z := A.length+B.length+1
   let initial : List Bool×(List Bool×List Bool) := (B,(A,[]))
   let final := B.foldl (fun s b => multiplyStep (b,s)) (A,[])
   have hz : 1≤ z := by dsimp [z]; omega
   have he1 : 1≤ e := by dsimp [e]; omega
   have hq : z^q≤ z^e := Nat.pow_le_pow_right hz (by dsimp [e]; omega)
   have hr : z^r≤ z^e := Nat.pow_le_pow_right hz (by dsimp [e]; omega)
   have hze : z≤ z^e := by simpa only [pow_one] using Nat.pow_le_pow_right hz he1
   have hA := BinaryAdder.volume_bits A
   have hB := BinaryAdder.volume_bits B
   have hvx : volume (A,B)≤4*z := by simp only [volume_pair]; dsimp [z]; omega
   have hvi : volume initial≤6*z := by dsimp [initial]; simp only [volume_pair,volume_nil]; dsimp [z]; omega
   have hvf : volume final≤12*z := by
     have hh := multiply_prefix_volume A B B.length le_rfl
     simpa only [List.take_length] using hh
   have hi : multiplyInitial.time (A,B)≤5*I*z^e := by
     have hh := (hinit (A,B)).1
     have hh' := hh.trans (Nat.mul_le_mul_left I (show volume (A,B)+1≤5*z by omega))
     exact hh'.trans (by simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_left (5*I) hze)
   have hf : multiplyStepRealizer.fold.time initial≤ C*z^e := (hfold A B).trans (Nat.mul_le_mul_left C hq)
   have ho : post.time final≤ D*13^r*z^e := by
     have hh := (hpost final).1
     have hbase : volume final+1≤13*z := by omega
     have hh' := hh.trans (Nat.mul_le_mul_left D (Nat.pow_le_pow_left hbase r))
     simp only [mul_pow] at hh'
     exact hh'.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (D*13^r) hr)
   have hcopy : 10*(volume initial+1)+10*(volume final+1)≤1000*z^e := by omega
   have heq : multiplyRealizer.time (A,B)=multiplyInitial.time (A,B)+multiplyStepRealizer.fold.time initial+
       10*(volume initial+1)+post.time final+10*(volume final+1) := by
     dsimp only [multiplyRealizer,multiply]
     simp only [Realizer.time_congr,Realizer.time_comp,Function.comp_apply]
     dsimp only [post,initial,final]
     rw [Realizer.time_comp]
     ring
   rw [heq]
   change _≤(5*I+C+D*13^r+1000)*z^e
   nlinarith only [hi,hf,ho,hcopy]

 theorem multiply_polynomial : PolyBound multiplyRealizer := by
   obtain ⟨C,q,hC,hT⟩ := multiply_time
   refine ⟨C+5,q+1,by omega,?_⟩
   rintro ⟨A,B⟩
   let z := volume (A,B)+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hA := bits_length_volume A
   have hB := bits_length_volume B
   have hbase : A.length+B.length+1≤ z := by dsimp [z]; simp only [volume_pair]; omega
   have hp : (A.length+B.length+1)^q≤ z^(q+1) := (Nat.pow_le_pow_left hbase q).trans (Nat.pow_le_pow_right hz (by omega))
   have ht := (hT A B).trans (Nat.mul_le_mul_left C hp)
   have hv := BinaryAdder.volume_bits (multiply A B)
   have hlen := multiply_length A B
   have hpow : z≤ z^(q+1) := by simpa only [pow_one] using Nat.pow_le_pow_right hz (by omega : 1≤ q+1)
   constructor
   · exact ht.trans (Nat.mul_le_mul_right _ (by omega))
   · change volume (multiply A B)≤ _
     have hv' : volume (multiply A B)≤5*z^(q+1) := by omega
     exact hv'.trans (Nat.mul_le_mul_right _ (by omega))

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α : Type} [Coding α]

 theorem fold_select_mem (f : α×α → α) (h : ∀a b,f (a,b)=a ∨ f (a,b)=b) (xs : List α) (b : α) :
     xs.foldl (fun b a => f (a,b)) b=b ∨ xs.foldl (fun b a => f (a,b)) b∈xs := by
   induction xs generalizing b with
   | nil => exact Or.inl rfl
   | cons a xs ih =>
     rw [List.foldl_cons]
     rcases ih (f (a,b)) with he|hm
     · rw [he]
       rcases h a b with ha|hb
       · exact Or.inr (by simp [ha])
       · exact Or.inl hb
     · exact Or.inr (List.mem_cons_of_mem a hm)

 theorem polynomial_fold_select {f : α×α → α} {R : Realizer f} (hR : PolyBound R)
     (hf : ∀a b,f (a,b)=a ∨ f (a,b)=b) : PolyBound R.fold := by
   obtain ⟨C,q,hC,hR⟩ := hR
   refine ⟨C*3^q+1000,q+2,by positivity,?_⟩
   rintro ⟨xs,b⟩
   let z := volume (xs,b)+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hlen : xs.length≤ z := by have hh := length_volume xs; dsimp [z]; simp only [volume_pair]; omega
   have hbase : volume xs+volume b+1≤ z := by dsimp [z]; simp only [volume_pair]; omega
   have hv (j : ℕ) (_hj : j≤ xs.length) : volume ((xs.take j).foldl (fun b a => f (a,b)) b)≤ z := by
     rcases fold_select_mem f hf (xs.take j) b with he|hm
     · rw [he]; omega
     · have hm' : (xs.take j).foldl (fun b a => f (a,b)) b∈xs := List.mem_of_mem_take hm
       exact (volume_mem_le hm').trans (by omega)
   have ht (j : ℕ) (hj : j< xs.length) :
       R.time (xs[j],(xs.take j).foldl (fun b a => f (a,b)) b)≤ C*3^q*z^q := by
     have ha := volume_mem_le (List.getElem_mem hj)
     have hb := hv j hj.le
     have he : volume (xs[j],(xs.take j).foldl (fun b a => f (a,b)) b)+1≤3*z := by simp only [volume_pair]; omega
     have hh := ((hR _).1).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left he q))
     simpa only [mul_pow,Nat.mul_assoc] using hh
   have hh := fold_prefix_bound R xs b (C*3^q*z^q) z hv ht
   have hp1 : z^(q+1)≤ z^(q+2) := Nat.pow_le_pow_right hz (by omega)
   have hp2 : z^2≤ z^(q+2) := Nat.pow_le_pow_right hz (by omega)
   have hp : z≤ z^(q+2) := by simpa only [pow_one] using Nat.pow_le_pow_right hz (by omega : 1≤ q+2)
   change volume (xs,b)+1≤ z^(q+2) at hp
   have hm := Nat.mul_le_mul hlen (show C*3^q*z^q+20*(volume xs+2*z+1)≤ C*3^q*z^q+100*z by omega)
   have he : z*(C*3^q*z^q+100*z)=C*3^q*z^(q+1)+100*z^2 := by rw [pow_succ]; ring
   rw [he] at hm
   have htime := Nat.mul_le_mul_left (C*3^q) hp1
   have hcopy := Nat.mul_le_mul_left 100 hp2
   constructor
   · rw [Realizer.time_fold]
     change 2*volume (xs,b)+6+Realizer.foldTime R b xs≤(C*3^q+1000)*z^(q+2)
     nlinarith only [hh,hm,htime,hcopy,hp,hz]
   · change volume (xs.foldl (fun b a => f (a,b)) b)≤ _
     have hv' := hv xs.length le_rfl
     rw [List.take_length] at hv'
     exact hv'.trans (hp.trans (Nat.le_mul_of_pos_left _ (by positivity)))

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem valueStep_polynomial : PolyBound valueStepRealizer := by
   unfold valueStepRealizer
   apply polynomial_congr
   exact polynomial_comp (polynomial_pair
     (polynomial_comp (linear_polynomial (linear_pair linear_snd linear_snd)) BinaryGcd.nat_add_polynomial)
     (linear_polynomial (linear_comp linear_fst boolNat_linear))) BinaryGcd.nat_add_polynomial
 
 theorem value_drop_le (A : List Bool) (k : ℕ) : value (A.drop k)≤ value A := by
   induction k generalizing A with
   | zero => rfl
   | succ k ih =>
     cases A with
     | nil => simp [value]
     | cons b A => rw [List.drop_succ_cons]; exact (ih A).trans (by dsimp only [value]; omega)
 theorem valuePrefix (A : List Bool) (j : ℕ) :
     (A.reverse.take j).foldl (fun v b => valueStep (b,v)) 0≤ value A := by
   rw [valueFold,Nat.mul_zero,Nat.add_zero,List.reverse_take,List.reverse_reverse,List.length_reverse]
   exact value_drop_le A _

theorem valueInitial_polynomial : PolyBound valueInitial := polynomial_pair reverse_polynomial (linear_polynomial (linear_constant (0 : ℕ)))
 theorem value_time : ∃ C q : ℕ,0< C ∧ ∀ A : List Bool,
     valueRealizer.time A≤ C*(value A+A.length+1)^q := by
   obtain ⟨C,q,hC,hR⟩ := valueStep_polynomial
   obtain ⟨I,p,hI,hinit⟩ := valueInitial_polynomial
   let F := C*17^q+2000
   let e := p+q+3
   refine ⟨I*5^p+F+100,e,by dsimp [F]; positivity,?_⟩
   intro A
   let z := value A+A.length+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hL : A.length≤ z := by dsimp [z]; omega
   have hV : value A≤ z := by dsimp [z]; omega
   have hvolA := BinaryAdder.volume_bits A
   have hprefix : ∀j,j≤ A.reverse.length → volume ((A.reverse.take j).foldl (fun v b => valueStep (b,v)) 0)≤12*z := by
     intro j _
     have hh := valuePrefix A j
     simp only [volume_nat]
     omega
   have hfold := bit_fold_envelope valueStepRealizer C q (fun x => (hR x).1) A.reverse 0 z hz
     (by simpa only [List.length_reverse] using hL) (by rw [volume_reverse]; omega) hprefix
   have hp : z^p≤ z^e := Nat.pow_le_pow_right hz (by dsimp [e]; omega)
   have hq : z^(q+2)≤ z^e := Nat.pow_le_pow_right hz (by dsimp [e]; omega)
   have hze : z≤ z^e := by simpa only [pow_one] using Nat.pow_le_pow_right hz (by dsimp [e]; omega : 1≤ e)
   have hi : valueInitial.time A≤ I*5^p*z^e := by
     have hh := ((hinit A).1).trans (Nat.mul_le_mul_left I (Nat.pow_le_pow_left (show volume A+1≤5*z by omega) p))
     simp only [mul_pow] at hh
     exact hh.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (I*5^p) hp)
   have hf := hfold.trans (Nat.mul_le_mul_left F hq)
   have hcopy : 10*(volume (A.reverse,(0 : ℕ))+1)≤100*z^e := by
     simp only [volume_pair,volume_nat,volume_reverse]
     omega
   have heq : valueRealizer.time A=valueInitial.time A+valueStepRealizer.fold.time (A.reverse,0)+10*(volume (A.reverse,(0 : ℕ))+1) := by
     dsimp only [valueRealizer]
     simp only [Realizer.time_congr,Realizer.time_comp,Function.comp_apply]
   rw [heq]
   change _≤(I*5^p+F+100)*z^e
   nlinarith only [hi,hf,hcopy]

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α : Type} [Coding α]

 theorem reverse_polynomial_generic : PolyBound (Realizer.reverse : Realizer (fun L : List α => L.reverse)) := by
   refine ⟨201,2,by omega,?_⟩
   intro L
   have hlen := length_volume L
   have ht := Uniform.time_reverse (I:=Unit) (α:=fun _ => α) () L
   have hm := Nat.mul_le_mul_right (200*(volume L+1)) (show L.length+1≤ volume L+1 by omega)
   constructor
   · have he : 200*(L.length+1)*(volume L+1)≤200*(volume L+1)^2 := by nlinarith only [hm]
     exact ht.trans (he.trans (Nat.mul_le_mul_right _ (by omega)))
   · rw [volume_reverse]
     nlinarith
 theorem take_volume_le (L : List α) (j : ℕ) : volume (L.take j)≤ volume L := by
   have hh := volume_append (L.take j) (L.drop j)
   rw [List.take_append_drop] at hh
   have hp := volume_pos (L.drop j)
   omega
 theorem cons_fold_polynomial_generic : PolyBound (Realizer.cons : Realizer (fun x : α×List α => x.1::x.2)).fold := by
   refine ⟨200,2,by omega,?_⟩
   rintro ⟨A,B⟩
   let z := volume (A,B)+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hlen : A.length≤ z := by have hh := length_volume A; dsimp [z]; simp only [volume_pair]; omega
   have hbase : volume A+volume B+1≤ z := by dsimp [z]; simp only [volume_pair]; omega
   have hv (j : ℕ) (_hj : j≤ A.length) : volume ((A.take j).foldl (fun s a => a::s) B)≤ z := by
     rw [Realizer.fold_cons_eq]
     have hh := volume_append (A.take j).reverse B
     rw [volume_reverse] at hh
     have ht := take_volume_le A j
     omega
   have ht (j : ℕ) (hj : j< A.length) :
       (Realizer.cons : Realizer (fun x : α×List α => x.1::x.2)).time (A[j],(A.take j).foldl (fun s a => a::s) B)≤5*z := by
     have ha := volume_mem_le (List.getElem_mem hj)
     have hb := hv j hj.le
     change volume (A[j],(A.take j).foldl (fun s a => a::s) B)+2≤ _
     simp only [volume_pair]
     omega
   have hh := fold_prefix_bound (Realizer.cons : Realizer (fun x : α×List α => x.1::x.2)) A B (5*z) z hv ht
   have hm := Nat.mul_le_mul hlen (show 5*z+20*(volume A+2*z+1)≤100*z by omega)
   have hp : z≤ z^2 := by nlinarith
   constructor
   · rw [Realizer.time_fold]
     change 2*volume (A,B)+6+Realizer.foldTime Realizer.cons B A≤200*z^2
     have he : volume (A,B)+1=z := rfl
     nlinarith only [hh,hm,hp,he,hz]
   · change volume (A.foldl (fun s a => a::s) B)≤ _
     have ho := hv A.length le_rfl
     rw [List.take_length] at ho
     exact ho.trans (hp.trans (Nat.le_mul_of_pos_left _ (by omega)))

theorem appendList_polynomial : PolyBound (appendList : Realizer (fun x : List α×List α => x.1++x.2)) := by
   unfold appendList
   apply polynomial_congr
   exact polynomial_comp (polynomial_pair (polynomial_comp (linear_polynomial linear_fst) reverse_polynomial_generic)
     (linear_polynomial linear_snd)) cons_fold_polynomial_generic

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α β : Type} [Coding α] [Coding β]

 theorem polynomial_fold_bounded {f : α×β → β} {R : Realizer f} (hR : PolyBound R) (E : ℕ)
     (hV : ∀ (xs : List α) b j,j≤ xs.length → volume ((xs.take j).foldl (fun b a => f (a,b)) b)≤ E*(volume (xs,b)+1)) :
     PolyBound R.fold := by
   obtain ⟨C,q,hC,hR⟩ := hR
   let F := C*(E+3)^q
   refine ⟨F+100*E+200,q+2,by dsimp [F]; positivity,?_⟩
   rintro ⟨xs,b⟩
   let z := volume (xs,b)+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hlen : xs.length≤ z := by have hh := length_volume xs; dsimp [z]; simp only [volume_pair]; omega
   have hxs : volume xs≤ z := by dsimp [z]; simp only [volume_pair]; omega
   have hv (j : ℕ) (hj : j≤ xs.length) : volume ((xs.take j).foldl (fun b a => f (a,b)) b)≤ E*z := hV xs b j hj
   have ht (j : ℕ) (hj : j< xs.length) : R.time (xs[j],(xs.take j).foldl (fun b a => f (a,b)) b)≤ F*z^q := by
     have ha := volume_mem_le (List.getElem_mem hj)
     have hb := hv j hj.le
     have hbase : volume (xs[j],(xs.take j).foldl (fun b a => f (a,b)) b)+1≤(E+3)*z := by simp only [volume_pair]; nlinarith
     have hh := ((hR _).1).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hbase q))
     simpa only [F,mul_pow,Nat.mul_assoc] using hh
   have hh := fold_prefix_bound R xs b (F*z^q) (E*z) hv ht
   have hp1 : z^(q+1)≤ z^(q+2) := Nat.pow_le_pow_right hz (by omega)
   have hp2 : z^2≤ z^(q+2) := Nat.pow_le_pow_right hz (by omega)
   have hp : z≤ z^(q+2) := by simpa only [pow_one] using Nat.pow_le_pow_right hz (by omega : 1≤ q+2)
   have hm := Nat.mul_le_mul hlen (show F*z^q+20*(volume xs+2*(E*z)+1)≤ F*z^q+(40*E+40)*z by nlinarith)
   have he : z*(F*z^q+(40*E+40)*z)=F*z^(q+1)+(40*E+40)*z^2 := by rw [pow_succ]; ring
   rw [he] at hm
   have htime := Nat.mul_le_mul_left F hp1
   have hcopy := Nat.mul_le_mul_left (40*E+40) hp2
   constructor
   · rw [Realizer.time_fold]
     change 2*volume (xs,b)+6+Realizer.foldTime R b xs≤(F+100*E+200)*z^(q+2)
     have hinput : volume (xs,b)+1=z := rfl
     nlinarith only [hh,hm,htime,hcopy,hp,hinput,hz]
   · change volume (xs.foldl (fun b a => f (a,b)) b)≤ _
     have hv' := hv xs.length le_rfl
     rw [List.take_length] at hv'
     have hout := hv'.trans (Nat.mul_le_mul_left E hp)
     have hcoef : E≤ F+100*E+200 := by omega
     exact hout.trans (Nat.mul_le_mul_right _ hcoef)

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α : Type} [Coding α]

theorem flattenStep_polynomial : PolyBound (flattenStepRealizer (α:=α)) :=
   polynomial_comp (linear_polynomial (linear_pair linear_snd linear_fst)) appendList_polynomial
 
 theorem flatten_fold_polynomial : PolyBound (flattenStepRealizer (α:=α)).fold := by
   apply polynomial_fold_bounded flattenStep_polynomial 1
   intro xs acc j _
   rw [flattenFold]
   have hflat := volume_flatten (xs.take j)
   have ht := take_volume_le xs j
   have ha := volume_append acc (xs.take j).flatten
   simp only [volume_pair,one_mul]
   omega
 
 theorem flattenList_polynomial : PolyBound (flattenList (α:=α)) := by
   have hn : Linear (Realizer.nil : Realizer (fun _ : List (List α) => ([] : List α))) :=
     linear_of _ 3 (by omega) (fun _ => by change 2≤ _; omega) (fun _ => by simp; omega)
   unfold flattenList
   apply polynomial_congr
   exact polynomial_comp (polynomial_pair (linear_polynomial linear_id) (linear_polynomial hn)) flatten_fold_polynomial

theorem repeatStep_linear : Linear (repeatStepRealizer (α:=α)) := linear_pair linear_fst linear_cons
 
 theorem volume_replicate (n : ℕ) (a : α) : volume (List.replicate n a)=n*(volume a+1)+1 := by
   induction n with
   | zero => simp
   | succ n ih => rw [List.replicate_succ,volume_cons,ih]; ring
 theorem repeatStep_growth (s : α×List α) (j : ℕ) : volume (repeatStep^[j] s)≤3*(volume s+j+1)^2 := by
   rcases s with ⟨a,L⟩
   let z := volume (a,L)+j+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hbase : volume a+volume L+j+1≤ z := by dsimp [z]; simp only [volume_pair]; omega
   have hp : j*(volume a+1)≤ z*z := Nat.mul_le_mul (by omega) (by omega)
   have ha := volume_append (List.replicate j a) L
   rw [volume_replicate] at ha
   rw [repeatStep_iterate,volume_pair]
   change _≤3*z^2
   nlinarith
 
 theorem replicateList_polynomial : PolyBound (replicateList (α:=α)) := by
   have hn : Linear (Realizer.nil : Realizer (fun _ : ℕ×α => ([] : List α))) :=
     linear_of _ 3 (by omega) (fun _ => by change 2≤ _; omega) (fun _ => by simp; omega)
   unfold replicateList
   apply polynomial_congr
   exact polynomial_comp (polynomial_comp (polynomial_pair (linear_polynomial linear_fst)
     (polynomial_pair (linear_polynomial linear_snd) (linear_polynomial hn)))
       (polynomial_iterate_growth (linear_polynomial repeatStep_linear) 3 2 repeatStep_growth)) (linear_polynomial linear_snd)

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RawStack

 theorem rangeStep_first (i : ℕ) (L : List ℕ) (j : ℕ) :
     ((fun s : ℕ×List ℕ => (s.1+1,s.1::s.2))^[j] (i,L)).1=i+j := by
   induction j with
   | zero => rfl
   | succ j ih => rw [Function.iterate_succ_apply']; dsimp only; omega
 theorem rangeStep_list_volume (i : ℕ) (L : List ℕ) (j : ℕ) :
     volume ((fun s : ℕ×List ℕ => (s.1+1,s.1::s.2))^[j] (i,L)).2≤ volume L+j*(2*i+2*j+2) := by
   induction j with
   | zero => simp
   | succ j ih =>
     rw [Function.iterate_succ_apply']
     dsimp only
     rw [volume_cons,volume_nat,rangeStep_first]
     nlinarith
 theorem rangeStep_growth (s : ℕ×List ℕ) (j : ℕ) :
     volume ((fun s : ℕ×List ℕ => (s.1+1,s.1::s.2))^[j] s)≤10*(volume s+j+1)^2 := by
   rcases s with ⟨i,L⟩
   let z := volume (i,L)+j+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hbase : i+volume L+j+1≤ z := by dsimp [z]; simp only [volume_pair,volume_nat]; omega
   have hfirst := rangeStep_first i L j
   have hlist := rangeStep_list_volume i L j
   have hp : j*(2*i+2*j+2)≤ z*(2*z+2) := Nat.mul_le_mul (by omega) (by omega)
   change volume (((fun s : ℕ×List ℕ => (s.1+1,s.1::s.2))^[j] (i,L)).1,
     ((fun s : ℕ×List ℕ => (s.1+1,s.1::s.2))^[j] (i,L)).2)≤10*z^2
   rw [volume_pair,volume_nat,hfirst]
   nlinarith
 theorem range_polynomial : PolyBound Realizer.range := by
   have hs : Linear Realizer.rangeStep := linear_pair (linear_comp linear_fst succ_linear) linear_cons
   have hi : PolyBound Realizer.rangeStep.iterate := polynomial_iterate_growth (linear_polynomial hs) 10 2 rangeStep_growth
   have hz : Linear (Realizer.zero : Realizer (fun _ : ℕ => (0 : ℕ))) :=
     linear_of _ 3 (by omega) (fun _ => by change 2≤ _; omega) (fun _ => by simp; omega)
   have hn : Linear (Realizer.nil : Realizer (fun _ : ℕ => ([] : List ℕ))) :=
     linear_of _ 3 (by omega) (fun _ => by change 2≤ _; omega) (fun _ => by simp; omega)
   unfold Realizer.range
   apply polynomial_congr
   exact polynomial_comp (polynomial_comp (polynomial_pair (linear_polynomial linear_id)
     (linear_polynomial (linear_pair hz hn))) hi)
     (polynomial_comp (linear_polynomial linear_snd) reverse_polynomial_generic)

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α γ : Type} [Coding α] [Coding γ]

theorem selectSingleton_polynomial {p : α×γ → Bool} {P : Realizer p} (hP : PolyBound P) : PolyBound (selectSingleton P) := by
   have hn : Linear (Realizer.nil : Realizer (fun _ : α×γ => ([] : List α))) :=
     linear_of _ 3 (by omega) (fun _ => by change 2≤ _; omega) (fun _ => by simp; omega)
   exact polynomial_comp (polynomial_pair hP (linear_polynomial linear_id))
     (polynomial_choose (linear_polynomial (linear_comp (linear_pair linear_fst hn) linear_cons)) (linear_polynomial hn))

theorem filterEnvironment_polynomial {p : α×γ → Bool} {P : Realizer p} (hP : PolyBound P) : PolyBound (filterEnvironment P) := by
   unfold filterEnvironment
   apply polynomial_congr
   exact polynomial_comp (polynomial_mapEnvironment (selectSingleton_polynomial hP)) flattenList_polynomial

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RawStack
variable {α : Type} [Coding α]

theorem tailList_linear : Linear (tailList (α:=α)) := by
   refine linear_of _ 3 (by omega) (fun L => by change volume L+2≤ _; omega) ?_
   intro L
   cases L with
   | nil => simp
   | cons a L => simp only [List.tail_cons,volume_cons]; omega
 theorem tailList_volume (L : List α) : volume L.tail≤ volume L := by
   cases L with
   | nil => rfl
   | cons a L => simp only [List.tail_cons,volume_cons]; omega

theorem dropList_polynomial : PolyBound (dropList (α:=α)) := by
   unfold dropList
   apply polynomial_congr
   exact polynomial_comp (linear_polynomial (linear_pair linear_snd linear_fst))
     (polynomial_iterate (linear_polynomial tailList_linear) 0 (fun L => by simpa only [Nat.add_zero] using tailList_volume L))

theorem headNat_linear : Linear headNat := by
   refine linear_of _ 3 (by omega) (fun L => by change volume L+2≤ _; omega) ?_
   intro L
   cases L with
   | nil => simp
   | cons a L => simp only [List.headD_cons,volume_cons]; omega

theorem countStep_fold_polynomial : PolyBound (countStep (α:=α)).fold := by
   apply polynomial_fold_bounded (linear_polynomial (linear_comp linear_snd succ_linear)) 3
   intro L k j hj
   dsimp only [Function.comp_apply]
   rw [count_fold]
   have hlen := length_volume L
   simp only [volume_nat,volume_pair,List.length_take]
   omega
 
 theorem listLength_polynomial : PolyBound (listLength (α:=α)) := by
   unfold listLength
   apply polynomial_congr
   exact polynomial_comp (polynomial_pair (linear_polynomial linear_id) (linear_polynomial (linear_constant (0 : ℕ)))) countStep_fold_polynomial

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem map_range_ofFn {α : Type} (n : ℕ) (f : ℕ → α) : (List.range n).map f=List.ofFn (fun i : Fin n => f i.val) := by
   rw [← finRange_val n,List.map_map]
   simp only [List.finRange,List.map_ofFn,Function.comp_def,id_eq]

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem eqNat_polynomial : PolyBound Realizer.eqNat := by
   refine ⟨10000000001,2,by omega,?_⟩
   rintro ⟨a,b⟩
   have ht := Realizer.time_eqNat_le a b
   have hbase : a+b+1≤ volume (a,b)+1 := by simp only [volume_pair,volume_nat]; omega
   have hp := Nat.pow_le_pow_left hbase 2
   have hv := volume_bool (decide (a=b))
   have hz : 1≤(volume (a,b)+1)^2 := one_le_pow₀ (by omega)
   constructor
   · exact ht.trans ((Nat.mul_le_mul_left 10000000000 hp).trans (Nat.mul_le_mul_right _ (by omega)))
   · change volume (decide (a=b))≤ _
     omega

end EdgeSublinearMWIS.Main.RawStack

end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem nonemptyNatList_linear : Linear nonemptyNatList := by
   apply linear_bool _ 10000
   intro L
   exact Realizer.time_test_le (fun L : List ℕ => !L.isEmpty) (by intro L; cases L <;> rfl) L

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem headList_polynomial {α : Type} [Coding α] (a : α) : PolyBound (headList a) := by
   unfold headList
   apply polynomial_congr
   exact polynomial_comp (polynomial_pair reverse_polynomial_generic (linear_polynomial (linear_constant a)))
     (polynomial_fold_select (linear_polynomial linear_fst) (fun _ _ => Or.inl rfl))

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem lookupList_polynomial {α : Type} [Coding α] (a : α) : PolyBound (lookupList a) :=
   polynomial_comp dropList_polynomial (headList_polynomial a)

end EdgeSublinearMWIS.Main.RawStack

end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem sumWords_value (A B : List Bool) : value (sumWords A B)=value A+value B := by
   rw [sumWords,trim_value,BinaryAdder.word_value]
 theorem sumWords_length (A B : List Bool) : (sumWords A B).length≤ max A.length B.length+1 := by
   unfold sumWords
   apply trim_length_of_lt
   rw [BinaryAdder.word_value,pow_succ]
   have hA := (value_lt A).trans_le (Nat.pow_le_pow_right (by decide : 1≤2) (Nat.le_max_left A.length B.length))
   have hB := (value_lt B).trans_le (Nat.pow_le_pow_right (by decide : 1≤2) (Nat.le_max_right A.length B.length))
   omega
 
 theorem sumWords_polynomial : PolyBound sumWordsRealizer := polynomial_comp word_polynomial trim_polynomial

theorem fractionWidth_le_volume (s : FractionWords) : fractionWidth s≤ volume s := by
   have ha := bits_length_volume s.1
   have hb := bits_length_volume s.2
   change fractionWidth s≤ volume (s.1,s.2)
   simp only [fractionWidth,volume_pair]
   omega
 theorem fractionVolume_le_width (s : FractionWords) : volume s≤10*fractionWidth s := by
   have ha := BinaryAdder.volume_bits s.1
   have hb := BinaryAdder.volume_bits s.2
   change volume (s.1,s.2)≤10*fractionWidth s
   simp only [volume_pair,fractionWidth]
   omega

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem xorBits_linear : Linear BinaryAdder.xorBits := by
   unfold BinaryAdder.xorBits
   apply linear_congr
   exact linear_choose linear_not linear_id
 
 theorem oppositeSigns_polynomial : PolyBound oppositeSigns := linear_polynomial (linear_comp linear_fst xorBits_linear)
 
 theorem signedPairLess_polynomial : PolyBound signedPairLess := polynomial_comp (linear_polynomial linear_snd) BinarySubtract.less_polynomial
 
 theorem signedFirstDifference_polynomial : PolyBound signedFirstDifference := polynomial_pair
   (linear_polynomial (linear_comp linear_fst linear_fst)) (polynomial_comp (linear_polynomial linear_snd) BinarySubtract.difference_polynomial)
 
 theorem signedSecondDifference_polynomial : PolyBound signedSecondDifference := polynomial_pair
   (linear_polynomial (linear_comp linear_fst linear_snd))
   (polynomial_comp (linear_polynomial (linear_pair (linear_comp linear_snd linear_snd) (linear_comp linear_snd linear_fst))) BinarySubtract.difference_polynomial)
 
 theorem signedMixedSum_polynomial : PolyBound signedMixedSum := polynomial_comp
   (polynomial_pair signedPairLess_polynomial (linear_polynomial linear_id))
   (polynomial_choose signedSecondDifference_polynomial signedFirstDifference_polynomial)
 
 theorem signedSameSum_polynomial : PolyBound signedSameSum := polynomial_pair (linear_polynomial (linear_comp linear_fst linear_fst))
   (polynomial_comp (linear_polynomial linear_snd) sumWords_polynomial)
 
 theorem signedNumeratorSum_polynomial : PolyBound signedNumeratorSumRealizer := by
   unfold signedNumeratorSumRealizer
   apply polynomial_congr
   exact polynomial_comp (polynomial_pair oppositeSigns_polynomial (linear_polynomial linear_id))
     (polynomial_choose signedMixedSum_polynomial signedSameSum_polynomial)

theorem signedCrossLeft_polynomial : PolyBound signedCrossLeft := polynomial_comp
   (linear_polynomial (linear_pair (linear_comp (linear_comp linear_fst linear_snd) linear_fst)
     (linear_comp (linear_comp linear_snd linear_snd) linear_snd))) multiply_polynomial
 theorem signedCrossRight_polynomial : PolyBound signedCrossRight := polynomial_comp
   (linear_polynomial (linear_pair (linear_comp (linear_comp linear_snd linear_snd) linear_fst)
     (linear_comp (linear_comp linear_fst linear_snd) linear_snd))) multiply_polynomial
 
 theorem signedCommonDen_polynomial : PolyBound signedCommonDen := polynomial_comp
   (linear_polynomial (linear_pair (linear_comp (linear_comp linear_fst linear_snd) linear_snd)
     (linear_comp (linear_comp linear_snd linear_snd) linear_snd))) multiply_polynomial

theorem signedSumNumerator_polynomial : PolyBound signedSumNumeratorRealizer := polynomial_comp
   (polynomial_pair (linear_polynomial (linear_pair (linear_comp linear_fst linear_fst) (linear_comp linear_snd linear_fst)))
     (polynomial_pair signedCrossLeft_polynomial signedCrossRight_polynomial)) signedNumeratorSum_polynomial

theorem signedFractionAdd_polynomial : PolyBound signedFractionAddRealizer := polynomial_pair
   (polynomial_comp signedSumNumerator_polynomial (linear_polynomial linear_fst))
   (polynomial_pair (polynomial_comp signedSumNumerator_polynomial (linear_polynomial linear_snd)) signedCommonDen_polynomial)
end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem signedNumeratorSum_value (s : SignedPairWords) :
     signedValue (signedNumeratorSum s).1 (signedNumeratorSum s).2=
       signedValue s.1.1 s.2.1+signedValue s.1.2 s.2.2 := by
   rcases s with ⟨⟨a,b⟩,L,R⟩
   have hless : BinarySubtract.less L R=decide (value L< value R) := by
     apply Bool.eq_iff_iff.mpr
     simpa only [decide_eq_true_eq] using BinarySubtract.less_iff L R
   cases a <;> cases b <;> by_cases h : value L< value R <;>
     simp [signedNumeratorSum,signedValue,hless,h,sumWords_value,BinarySubtract.difference_value] <;> omega
 theorem signedValue_multiply (a : Bool) (L D : List Bool) :
     signedValue a (multiply L D)=signedValue a L*(value D:ℤ) := by
   cases a <;> simp [signedValue,multiply_value] <;> ring
 
 theorem signedFractionValue_code (q : RationalCode) : signedFractionValue (codeWords q)=q.value := by
   simp only [signedFractionValue,codeWords,signedValue_encode,value_natBits,RationalCode.value]
 theorem signedSumNumerator_value (s : SignedWords×SignedWords) :
     signedValue (signedSumNumerator s).1 (signedSumNumerator s).2=
       signedValue s.1.1 s.1.2.1*(value s.2.2.2:ℤ)+signedValue s.2.1 s.2.2.1*(value s.1.2.2:ℤ) := by
   rw [signedSumNumerator,signedNumeratorSum_value,signedValue_multiply,signedValue_multiply]
 theorem signedFractionAdd_denpos (a b : SignedWords) (ha : 0< value a.2.2) (hb : 0< value b.2.2) :
     0< value (signedFractionAdd (a,b)).2.2 := by
   change 0< value (multiply a.2.2 b.2.2)
   rw [multiply_value]
   exact Nat.mul_pos ha hb
 theorem signedFractionAdd_value (a b : SignedWords) (ha : 0< value a.2.2) (hb : 0< value b.2.2) :
     signedFractionValue (signedFractionAdd (a,b))=signedFractionValue a+signedFractionValue b := by
   have hA : (value a.2.2:ℚ)≠0 := by exact_mod_cast ha.ne'
   have hB : (value b.2.2:ℚ)≠0 := by exact_mod_cast hb.ne'
   unfold signedFractionAdd signedFractionValue
   rw [signedSumNumerator_value,multiply_value]
   push_cast
   field_simp
   <;> ring
end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem signedFractionNeg_polynomial : PolyBound signedFractionNegRealizer := linear_polynomial (linear_pair (linear_comp linear_fst linear_not) linear_snd)
 
 theorem signedProductSign_polynomial : PolyBound signedProductSign := linear_polynomial
   (linear_comp (linear_pair (linear_comp linear_fst linear_fst) (linear_comp linear_snd linear_fst)) xorBits_linear)
 
 theorem signedProductNum_polynomial : PolyBound signedProductNum := polynomial_comp
   (linear_polynomial (linear_pair (linear_comp (linear_comp linear_fst linear_snd) linear_fst)
     (linear_comp (linear_comp linear_snd linear_snd) linear_fst))) multiply_polynomial

theorem signedFractionMul_polynomial : PolyBound signedFractionMulRealizer := polynomial_pair signedProductSign_polynomial
   (polynomial_pair signedProductNum_polynomial signedCommonDen_polynomial)

theorem signedFractionDiv_polynomial : PolyBound signedFractionDivRealizer := polynomial_pair signedProductSign_polynomial
   (polynomial_pair signedCrossLeft_polynomial signedCrossRight_polynomial)
 theorem signedFractionNeg_value (s : SignedWords) : signedFractionValue (signedFractionNeg s)= -signedFractionValue s := by
   rcases s with ⟨b,N,D⟩
   cases b <;> simp [signedFractionValue,signedFractionNeg,signedValue] <;> ring
 theorem signedFractionMul_value (a b : SignedWords) : signedFractionValue (signedFractionMul (a,b))=signedFractionValue a*signedFractionValue b := by
   rcases a with ⟨sa,na,da⟩
   rcases b with ⟨sb,nb,db⟩
   cases sa <;> cases sb <;> simp [signedFractionMul,signedFractionValue,signedValue,multiply_value] <;> ring
 theorem signedFractionDiv_value (a b : SignedWords) : signedFractionValue (signedFractionDiv (a,b))=signedFractionValue a/signedFractionValue b := by
   rcases a with ⟨sa,na,da⟩
   rcases b with ⟨sb,nb,db⟩
   cases sa <;> cases sb <;> simp [signedFractionDiv,signedFractionValue,signedValue,multiply_value,
     div_eq_mul_inv,mul_inv_rev,inv_inv] <;> ring
 theorem signedFractionMul_denpos (a b : SignedWords) (ha : 0< value a.2.2) (hb : 0< value b.2.2) :
     0< value (signedFractionMul (a,b)).2.2 := by
   change 0< value (multiply a.2.2 b.2.2)
   rw [multiply_value]
   exact Nat.mul_pos ha hb
 theorem signedFractionDiv_denpos (a b : SignedWords) (ha : 0< value a.2.2) (hb : 0< value b.2.1) :
     0< value (signedFractionDiv (a,b)).2.2 := by
   change 0< value (multiply b.2.1 a.2.2)
   rw [multiply_value]
   exact Nat.mul_pos hb ha
end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem signedReduced_polynomial : PolyBound signedReducedRealizer :=
   polynomial_pair
     (polynomial_comp (polynomial_pair (linear_polynomial linear_fst)
       (polynomial_comp (polynomial_comp (linear_polynomial (linear_comp linear_snd linear_fst)) trim_polynomial)
         (linear_polynomial nonempty_linear))) (linear_polynomial linear_and))
     (polynomial_comp (linear_polynomial linear_snd) normalizeWords_polynomial)
 theorem signedReduced_canonical (s : SignedWords) (hd : 0< value s.2.2) :
     signedReduced s=(decide ((signedFractionValue s).num<0),
       (natBits (signedFractionValue s).num.natAbs,natBits (signedFractionValue s).den)) := by
   rcases s with ⟨b,N,D⟩
   have hn := normalizeWords_rat b N D hd
   dsimp only [signedReduced,signedFractionValue,Prod.fst,Prod.snd]
   exact Prod.ext (rational_sign b N D hd) (Prod.ext hn.1 hn.2)
 theorem signedReduced_denpos (s : SignedWords) (hd : 0< value s.2.2) :
     0< value (signedReduced s).2.2 := by
   rw [signedReduced_canonical s hd]
   simpa only [value_natBits] using (signedFractionValue s).den_pos
 theorem signedReduced_value (s : SignedWords) (hd : 0< value s.2.2) :
     signedFractionValue (signedReduced s)=signedFractionValue s := by
   rw [signedReduced_canonical s hd]
   let q := signedFractionValue s
   change (signedValue (decide (q.num<0)) (natBits q.num.natAbs):ℚ)/value (natBits q.den)=q
   rw [signedValue_encode,value_natBits]
   exact Rat.num_div_den q

theorem canonicalAdd_polynomial : PolyBound canonicalAddRealizer :=
   polynomial_comp signedFractionAdd_polynomial signedReduced_polynomial
 theorem canonicalAdd_denpos (a b : SignedWords) (ha : 0< value a.2.2) (hb : 0< value b.2.2) :
     0< value (canonicalAdd (a,b)).2.2 := signedReduced_denpos _ (signedFractionAdd_denpos a b ha hb)
 theorem canonicalAdd_value (a b : SignedWords) (ha : 0< value a.2.2) (hb : 0< value b.2.2) :
     signedFractionValue (canonicalAdd (a,b))=signedFractionValue a+signedFractionValue b := by
   rw [canonicalAdd,signedReduced_value _ (signedFractionAdd_denpos a b ha hb),signedFractionAdd_value a b ha hb]

theorem canonicalMul_polynomial : PolyBound canonicalMulRealizer :=
   polynomial_comp signedFractionMul_polynomial signedReduced_polynomial
 theorem canonicalMul_denpos (a b : SignedWords) (ha : 0< value a.2.2) (hb : 0< value b.2.2) :
     0< value (canonicalMul (a,b)).2.2 := signedReduced_denpos _ (signedFractionMul_denpos a b ha hb)
 theorem canonicalMul_value (a b : SignedWords) (ha : 0< value a.2.2) (hb : 0< value b.2.2) :
     signedFractionValue (canonicalMul (a,b))=signedFractionValue a*signedFractionValue b := by
   rw [canonicalMul,signedReduced_value _ (signedFractionMul_denpos a b ha hb),signedFractionMul_value]

theorem canonicalDiv_polynomial : PolyBound canonicalDivRealizer :=
   polynomial_comp signedFractionDiv_polynomial signedReduced_polynomial
 theorem canonicalDiv_denpos (a b : SignedWords) (ha : 0< value a.2.2) (hb : 0< value b.2.1) :
     0< value (canonicalDiv (a,b)).2.2 := signedReduced_denpos _ (signedFractionDiv_denpos a b ha hb)
 theorem canonicalDiv_value (a b : SignedWords) (ha : 0< value a.2.2) (hb : 0< value b.2.1) :
     signedFractionValue (canonicalDiv (a,b))=signedFractionValue a/signedFractionValue b := by
   rw [canonicalDiv,signedReduced_value _ (signedFractionDiv_denpos a b ha hb),signedFractionDiv_value]
end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem signedNumeratorSum_length (s : SignedPairWords) :
     (signedNumeratorSum s).2.length ≤ max s.2.1.length s.2.2.length+1 := by
   unfold signedNumeratorSum
   split_ifs
   · exact (BinarySubtract.difference_length _ _).trans (by omega)
   · exact (BinarySubtract.difference_length _ _).trans (by omega)
   · exact sumWords_length _ _

 theorem signedAdd_width (a b : SignedWords) :
     fractionWidth (signedFractionAdd (a,b)).2 ≤ fractionWidth a.2+fractionWidth b.2 := by
   have hn := signedNumeratorSum_length
     ((a.1,b.1),(multiply a.2.1 b.2.2,multiply b.2.1 a.2.2))
   have h1 := multiply_length a.2.1 b.2.2
   have h2 := multiply_length b.2.1 a.2.2
   have hd := multiply_length a.2.2 b.2.2
   dsimp only [fractionWidth,signedFractionAdd,signedSumNumerator]
   dsimp only [Prod.fst,Prod.snd] at hn
   omega

 theorem normalizeWords_width (a : FractionWords) :
     fractionWidth (normalizeWords a.1 a.2)≤ fractionWidth a := by
   have h1 := (divide_lengths a.1 (BinaryGcd.gcd a.1 a.2)).1
   have h2 := (divide_lengths a.2 (BinaryGcd.gcd a.1 a.2)).1
   dsimp only [normalizeWords,fractionWidth]
   omega

 theorem canonicalAdd_width (a b : SignedWords) :
     fractionWidth (canonicalAdd (a,b)).2≤ fractionWidth a.2+fractionWidth b.2 := by
   exact (normalizeWords_width (signedFractionAdd (a,b)).2).trans (signedAdd_width a b)

 theorem signedWidth_volume (a : SignedWords) : fractionWidth a.2≤ volume a := by
   have h := fractionWidth_le_volume a.2
   have h1 := volume_bool a.1
   have hp : volume a=volume a.1+volume a.2+1 := by cases a; exact volume_pair _ _
   omega

 theorem signedVolume_width (a : SignedWords) : volume a≤14*fractionWidth a.2 := by
   have h := fractionVolume_le_width a.2
   have h1 := volume_bool a.1
   have hp : volume a=volume a.1+volume a.2+1 := by cases a; exact volume_pair _ _
   have hw : 1≤ fractionWidth a.2 := by simp [fractionWidth]
   omega

 theorem canonicalAdd_fold_width (xs : List SignedWords) (s : SignedWords) :
     fractionWidth (xs.foldl (fun s a => canonicalAdd (a,s)) s).2≤
       fractionWidth s.2+(xs.map (fun a => fractionWidth a.2)).sum := by
   induction xs generalizing s with
   | nil => simp
   | cons a xs ih =>
     rw [List.foldl_cons]
     have hh := ih (canonicalAdd (a,s))
     have ha := canonicalAdd_width a s
     simp only [List.map_cons,List.sum_cons]
     omega

 theorem signedWidths_sum (xs : List SignedWords) :
     (xs.map (fun a => fractionWidth a.2)).sum≤ volume xs := by
   induction xs with
   | nil => simp
   | cons a xs ih =>
     simp only [List.map_cons,List.sum_cons,volume_cons]
     have hh := signedWidth_volume a
     omega

 theorem canonicalAdd_fold_polynomial : PolyBound canonicalAddRealizer.fold := by
   apply polynomial_fold_bounded canonicalAdd_polynomial 14
   intro xs s j hj
   have hv := signedVolume_width ((xs.take j).foldl (fun s a => canonicalAdd (a,s)) s)
   have hw := canonicalAdd_fold_width (xs.take j) s
   have hs := signedWidth_volume s
   have hx := signedWidths_sum (xs.take j)
   have ht := take_volume_le xs j
   simp only [volume_pair]
   nlinarith

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem vectorPairAt_polynomial : PolyBound vectorPairAt :=
   polynomial_pair
     (polynomial_comp (linear_polynomial (linear_pair (linear_comp linear_snd linear_fst) linear_fst)) (lookupList_polynomial signedZero))
     (polynomial_comp (linear_polynomial (linear_pair (linear_comp linear_snd linear_snd) linear_fst)) (lookupList_polynomial signedZero))

theorem vectorPairs_polynomial : PolyBound vectorPairsRealizer :=
   polynomial_comp (polynomial_pair
     (polynomial_comp (polynomial_comp (linear_polynomial linear_fst) listLength_polynomial) range_polynomial)
     (linear_polynomial linear_id)) (polynomial_mapEnvironment vectorPairAt_polynomial)

theorem vectorProducts_polynomial : PolyBound vectorProductsRealizer :=
   polynomial_comp vectorPairs_polynomial (polynomial_mapList canonicalMul_polynomial)

theorem signedSum_polynomial : PolyBound signedSumRealizer :=
   polynomial_comp (linear_polynomial (linear_pair linear_id (linear_constant signedZero))) canonicalAdd_fold_polynomial

theorem signedDot_polynomial : PolyBound signedDotRealizer :=
   polynomial_comp vectorProducts_polynomial signedSum_polynomial

 theorem zero_denpos : 0< value signedZero.2.2 := by decide
 theorem zero_value : signedFractionValue signedZero=0 := by
   norm_num [signedFractionValue,signedZero,signedValue,value]

 theorem signed_fold_sum (xs : SignedVector) (s : SignedWords)
     (hx : ∀ a∈xs,0< value a.2.2) (hs : 0< value s.2.2) :
     0< value (xs.foldl (fun a b => canonicalAdd (b,a)) s).2.2 ∧
     signedFractionValue (xs.foldl (fun a b => canonicalAdd (b,a)) s)=
       signedFractionValue s+(xs.map signedFractionValue).sum := by
   induction xs generalizing s with
   | nil => simpa using hs
   | cons a xs ih =>
     have ha := hx a (by simp)
     have hh := ih (canonicalAdd (a,s)) (fun b hb => hx b (by simp [hb])) (canonicalAdd_denpos a s ha hs)
     rw [List.foldl_cons]
     constructor
     · exact hh.1
     · rw [hh.2,canonicalAdd_value a s ha hs]
       simp only [List.map_cons,List.sum_cons]
       ring

 theorem vectorPairs_ofFn {n : ℕ} (a b : Fin n → SignedWords) :
     vectorPairs (List.ofFn a,List.ofFn b)=List.ofFn (fun i => (a i,b i)) := by
   apply List.ext_getElem
   · simp [vectorPairs]
   · intro j hj hk
     have hjn : j< n := by simpa using hk
     simp only [vectorPairs,List.getElem_map,List.getElem_range]
     rw [List.headD_eq_head?_getD,List.head?_drop,List.getElem?_eq_getElem (by simpa using hjn)]
     rw [List.headD_eq_head?_getD,List.head?_drop,List.getElem?_eq_getElem (by simpa using hjn)]
     simp

 theorem signedDot_ofFn {n : ℕ} (a b : Fin n → SignedWords)
     (ha : ∀ i,0< value (a i).2.2) (hb : ∀ i,0< value (b i).2.2) :
     0< value (signedDot (List.ofFn a,List.ofFn b)).2.2 ∧
     signedFractionValue (signedDot (List.ofFn a,List.ofFn b))=
       ∑ i, signedFractionValue (a i)*signedFractionValue (b i) := by
   have he : vectorProducts (List.ofFn a,List.ofFn b)=List.ofFn (fun i => canonicalMul (a i,b i)) := by
     rw [vectorProducts,vectorPairs_ofFn,List.map_ofFn]
     rfl
   have hd : ∀ q∈vectorProducts (List.ofFn a,List.ofFn b),0< value q.2.2 := by
     rw [he]
     intro q hq
     obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
     exact canonicalMul_denpos _ _ (ha i) (hb i)
   have hh := signed_fold_sum (vectorProducts (List.ofFn a,List.ofFn b)) signedZero hd zero_denpos
   refine ⟨hh.1,?_⟩
   rw [signedDot,signedSum,hh.2,zero_value,zero_add,he,List.map_ofFn,List.sum_ofFn]
   apply Finset.sum_congr rfl
   intro i hi
   exact canonicalMul_value (a i) (b i) (ha i) (hb i)

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem canonicalSub_polynomial : PolyBound canonicalSubRealizer := polynomial_comp
   (polynomial_pair (linear_polynomial linear_fst)
     (polynomial_comp (linear_polynomial linear_snd) signedFractionNeg_polynomial)) canonicalAdd_polynomial
 theorem canonicalSub_denpos (a b : SignedWords) (ha : 0< value a.2.2) (hb : 0< value b.2.2) :
     0< value (canonicalSub (a,b)).2.2 := canonicalAdd_denpos a _ ha hb
 theorem canonicalSub_value (a b : SignedWords) (ha : 0< value a.2.2) (hb : 0< value b.2.2) :
     signedFractionValue (canonicalSub (a,b))=signedFractionValue a-signedFractionValue b := by
   change signedFractionValue (canonicalAdd (a,signedFractionNeg b))=_
   rw [canonicalAdd_value a (signedFractionNeg b) ha hb,signedFractionNeg_value,sub_eq_add_neg]

theorem vectorSub_polynomial : PolyBound vectorSubRealizer :=
   polynomial_comp vectorPairs_polynomial (polynomial_mapList canonicalSub_polynomial)

theorem vectorSub_ofFn {n : ℕ} (a b : Fin n → SignedWords) :
     vectorSub (List.ofFn a,List.ofFn b)=List.ofFn (fun i => canonicalSub (a i,b i)) := by
   rw [vectorSub,vectorPairs_ofFn,List.map_ofFn]
   rfl

theorem signed_num_positive_of_nonzero (s : SignedWords) (h : signedFractionValue s≠0) : 0< value s.2.1 := by
   by_contra hn
   have hz : value s.2.1=0 := by omega
   apply h
   cases hb : s.1 <;> simp [signedFractionValue,signedValue,hb,hz]

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped BigOperators Classical
open LLLFactor.RedBasis
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack

theorem represents_sub {n : ℕ} {A B : SignedVector} {v w : Vec n}
     (hA : RepresentsVector A v) (hB : RepresentsVector B w) :
     RepresentsVector (vectorSub (A,B)) (v-w) := by
   obtain ⟨a,rfl,ha,hv⟩ := hA
   obtain ⟨b,rfl,hb,hw⟩ := hB
   refine ⟨fun i => canonicalSub (a i,b i),vectorSub_ofFn a b,?_,?_⟩
   · intro i
     exact canonicalSub_denpos _ _ (ha i) (hb i)
   · intro i
     rw [canonicalSub_value _ _ (ha i) (hb i),Rat.cast_sub,hv,hw]
     rfl

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem difference_canonical (A B : List Bool) : trim (BinarySubtract.difference A B)=BinarySubtract.difference A B := by
   unfold BinarySubtract.difference
   split_ifs <;> simp only [trim,trim_idem]

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

namespace EdgeSublinearMWIS.Main.LLLBounds.GS
open LLLFactor.RedBasis LLLFactor.Reduction
section GS
variable {n : ℕ}

end GS
end EdgeSublinearMWIS.Main.LLLBounds.GS
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem signedReduced_idempotent (s : SignedWords) (hd : 0< value s.2.2) :
     SignedCanonical (signedReduced s) := by
   change signedReduced (signedReduced s)=signedReduced s
   rw [signedReduced_canonical _ (signedReduced_denpos s hd),signedReduced_value s hd,
     signedReduced_canonical s hd]

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem natPred_linear : Linear Realizer.pred := by
   refine linear_of _ 3 (by omega) ?_ ?_
   · intro n
     change volume n+2≤ _
     omega
   · intro n
     have h:=Nat.pred_le n
     simp only [volume_nat]
     omega

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds LLLFactor.RedBasis

theorem normalizeVector_polynomial : PolyBound normalizeVectorRealizer := polynomial_mapList signedReduced_polynomial

theorem normalizeMatrix_polynomial : PolyBound normalizeMatrixRealizer := polynomial_mapList normalizeVector_polynomial
 theorem normalizeVector_rep {n : ℕ} {A : SignedVector} {v : Vec n} (hA : RepresentsVector A v) :
     RepresentsVector (normalizeVector A) v ∧ VectorCanonical (normalizeVector A) := by
   obtain ⟨a,rfl,ha,hv⟩ := hA
   have he : normalizeVector (List.ofFn a)=List.ofFn (fun i => signedReduced (a i)) := by
     simp only [normalizeVector,List.map_ofFn]; rfl
   rw [he]
   constructor
   · refine ⟨fun i => signedReduced (a i),rfl,?_,?_⟩
     · intro i; exact signedReduced_denpos (a i) (ha i)
     · intro i; rw [signedReduced_value (a i) (ha i)]; exact hv i
   · intro s hs
     obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
     exact signedReduced_idempotent (a i) (ha i)
 theorem normalizeMatrix_rep {n : ℕ} {bs : SignedMatrix} {A : Matrix (Fin n) (Fin n) ℚ}
     (hA : RepresentsMatrix bs A) :
     RepresentsMatrix (normalizeMatrix bs) A ∧ ∀ row∈normalizeMatrix bs,VectorCanonical row := by
   obtain ⟨rows,rfl,hrows⟩ := hA
   have he : normalizeMatrix (List.ofFn rows)=List.ofFn (fun i => normalizeVector (rows i)) := by
     simp only [normalizeMatrix,List.map_ofFn]; rfl
   rw [he]
   refine ⟨⟨fun i => normalizeVector (rows i),rfl,fun i => (normalizeVector_rep (hrows i)).1⟩,?_⟩
   intro row hrow
   obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hrow
   exact (normalizeVector_rep (hrows i)).2

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem diagonalWord_polynomial : PolyBound diagonalWordRealizer := by
   unfold diagonalWordRealizer
   apply polynomial_congr
   exact polynomial_comp (polynomial_pair (polynomial_comp
     (linear_polynomial (linear_pair linear_fst (linear_comp linear_snd linear_fst))) eqNat_polynomial)
       (linear_polynomial linear_id))
     (polynomial_choose (linear_polynomial (linear_comp linear_snd linear_snd))
       (linear_polynomial (linear_constant zeroSignedWord)))

theorem approximationRowEnvironment_linear : Linear approximationRowEnvironment :=
   linear_pair (linear_comp linear_snd linear_fst) (linear_pair linear_fst (linear_comp linear_snd linear_snd))

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
open LLLFactor.RedBasis
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack

theorem represents_lookup {n : ℕ} (A : SignedVector) (x : Vec n) (h : RepresentsVector A x)
     (i : Fin n) (default : SignedWords) :
     0< value ((A.drop i.val).headD default).2.2 ∧
       (signedFractionValue ((A.drop i.val).headD default):ℝ)=x i := by
   obtain ⟨a,rfl,ha,hv⟩ := h
   rw [List.headD_eq_head?_getD,List.head?_drop,List.getElem?_ofFn]
   simp only [i.isLt,dif_pos,Option.getD_some]
   exact ⟨ha i,hv i⟩

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α : Type} [Coding α]
 theorem volume_pair_eta {β γ : Type} [Coding β] [Coding γ] (s : β×γ) : volume s=volume s.1+volume s.2+1 := by cases s;exact volume_pair _ _

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem readWord_rest_volume (L : List Bool) : volume (readWord L).2≤ volume L := by
   have hh := readWord_volume L
   have hp := volume_pos (readWord L).1
   omega
 
 theorem readRational_rest_volume (L : List Bool) : volume (readRational L).2≤ volume L := by
   exact (readWord_rest_volume (readWord L.tail).2).trans ((readWord_rest_volume L.tail).trans (tailList_volume L))

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem readMany_remaining_volume (n : ℕ) (L : List Bool) : volume (readMany n L).2≤ volume L := by
   have h (j : ℕ) (s : BatchState) : volume (batchStep^[j] s).1≤ volume s.1 := by
     induction j with
     | zero => exact le_rfl
     | succ j ih =>
       rw [Function.iterate_succ_apply']
       exact (readRational_rest_volume (batchStep^[j] s).1).trans ih
   exact h n (L,[])

theorem readMatrixRow_polynomial : PolyBound readMatrixRow := polynomial_comp
   (linear_polynomial (linear_pair linear_fst (linear_comp linear_snd linear_fst))) readMany_polynomial

theorem readMatrixStep_polynomial : PolyBound readMatrixStepRealizer := polynomial_pair
   (linear_polynomial linear_fst)
   (polynomial_pair (polynomial_comp readMatrixRow_polynomial (linear_polynomial linear_snd))
     (polynomial_comp (polynomial_pair (polynomial_comp readMatrixRow_polynomial (linear_polynomial linear_fst))
       (linear_polynomial (linear_comp linear_snd linear_snd))) (linear_polynomial linear_cons)))

 theorem readMatrix_iterate_bound (C q : ℕ)
     (hrow : ∀ n L,volume (readMany n L).1≤ C*(volume n+volume L+2)^q)
     (s : MatrixReadState) (j : ℕ) :
     (readMatrixStep^[j] s).1=s.1 ∧ volume (readMatrixStep^[j] s).2.1≤ volume s.2.1 ∧
       volume (readMatrixStep^[j] s)≤ volume s+j*(C*(volume s.1+volume s.2.1+2)^q+1) := by
   induction j with
   | zero => simp
   | succ j ih =>
     let t := readMatrixStep^[j] s
     have hr := readMany_remaining_volume t.1 t.2.1
     have he := hrow t.1 t.2.1
     have he' : volume (readMany t.1 t.2.1).1≤ C*(volume s.1+volume s.2.1+2)^q := by
       rw [ih.1] at he ⊢
       exact he.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_left ih.2.1 _) _) q))
     rw [Function.iterate_succ_apply']
     refine ⟨ih.1,hr.trans ih.2.1,?_⟩
     have hi := ih.2.2
     have ht : volume t=volume t.1+volume t.2.1+volume t.2.2+2 := by rw [volume_pair_eta t,volume_pair_eta t.2]; omega
     have hn : volume (readMatrixStep t)=volume t.1+volume (readMany t.1 t.2.1).2+
         volume (readMany t.1 t.2.1).1+volume t.2.2+3 := by simp only [readMatrixStep,volume_pair,volume_cons]; omega
     change volume (readMatrixStep t)≤ _
     nlinarith

 theorem readMatrix_iterate_polynomial : PolyBound readMatrixStepRealizer.iterate := by
   obtain ⟨C,q,hC,hR⟩ := readMany_polynomial
   have hrow : ∀ n L,volume (readMany n L).1≤ C*(volume n+volume L+2)^q := by
     intro n L
     have h := (hR (n,L)).2
     rw [volume_pair_eta (readMany n L)] at h
     simp only [volume_pair] at h
     have heq : volume n+volume L+1+1=volume n+volume L+2 := by omega
     rw [heq] at h
     omega
   apply polynomial_iterate_growth readMatrixStep_polynomial (C+10) (q+2)
   intro s j
   have h := (readMatrix_iterate_bound C q hrow s j).2.2
   let z := volume s+j+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hs : volume s≤ z := by dsimp [z]; omega
   have hj : j≤ z := by dsimp [z]; omega
   have hbase : volume s.1+volume s.2.1+2≤ z := by
     dsimp [z]
     rw [volume_pair_eta s,volume_pair_eta s.2]
     omega
   have hq := Nat.pow_le_pow_left hbase q
   have h1 : 1≤ z^q := one_le_pow₀ hz
   have hm := Nat.mul_le_mul hj (show C*(volume s.1+volume s.2.1+2)^q+1≤(C+1)*z^q by nlinarith)
   have he : z*((C+1)*z^q)=(C+1)*z^(q+1) := by rw [pow_succ]; ring
   rw [he] at hm
   have hp : z^(q+1)≤ z^(q+2) := Nat.pow_le_pow_right hz (by omega)
   have hl : z≤ z^(q+2) := by simpa only [pow_one] using Nat.pow_le_pow_right hz (by omega : 1≤ q+2)
   change volume (readMatrixStep^[j] s)≤(C+10)*z^(q+2)
   nlinarith [Nat.mul_le_mul_left (C+1) hp]

theorem readMatrixRows_polynomial : PolyBound readMatrixRowsRealizer := polynomial_comp
   (polynomial_comp (linear_polynomial (linear_pair linear_fst (linear_pair linear_fst
     (linear_pair linear_snd (linear_constant ([] : List (List SignedWords))))))) readMatrix_iterate_polynomial)
   (polynomial_pair (polynomial_comp (linear_polynomial (linear_comp linear_snd linear_snd)) reverse_polynomial_generic)
     (linear_polynomial (linear_comp linear_snd linear_fst)))

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds LLLBounds

theorem serializeRow_polynomial : PolyBound serializeRowRealizer := by
   unfold serializeRowRealizer
   apply polynomial_congr
   exact polynomial_comp (polynomial_mapList rationalBits_polynomial) flattenList_polynomial

theorem serializePayload_polynomial : PolyBound serializePayloadRealizer := by
   unfold serializePayloadRealizer
   apply polynomial_congr
   exact polynomial_comp (polynomial_mapList serializeRow_polynomial) flattenList_polynomial

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem readMatrixStep_codes (n : ℕ) (rows : List (List RationalCode))
     (hlen : ∀ row∈rows,row.length=n) (rest : List Bool) (acc : List SignedVector) :
     readMatrixStep^[rows.length] (n,(rows.flatMap (fun row => row.flatMap RationalCode.bits)++rest,acc))=
       (n,(rest,(rows.map (List.map codeWords)).reverse++acc)) := by
   induction rows generalizing acc with
   | nil => simp
   | cons row rows ih =>
     have hr := hlen row (by simp)
     have hs : ∀ a∈rows,a.length=n := by intro a ha; exact hlen a (by simp [ha])
     rw [List.length_cons,Function.iterate_succ_apply]
     simp only [List.flatMap_cons,List.append_assoc,readMatrixStep]
     rw [← hr,readMany_codes,hr]
     rw [ih hs,List.map_cons,List.reverse_cons]
     simp only [List.append_assoc,List.singleton_append]

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
open LLLFactor.RedBasis
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.RawStack
open LLLBounds

 theorem unsignedInteger_den (A : List Bool) : 0< value (unsignedIntegerWord A).2.2 := by change 0< value [true]; decide
 theorem unsignedInteger_value (A : List Bool) : signedFractionValue (unsignedIntegerWord A)=(value A:ℚ) := by
   simp [unsignedIntegerWord,signedFractionValue,signedValue,value]
 theorem zeroSigned_den : 0< value zeroSignedWord.2.2 := by decide
 theorem zeroSigned_value : signedFractionValue zeroSignedWord=0 := by
   simp [zeroSignedWord,signedFractionValue,signedValue,value]

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack

 theorem scalarOne_den : 0< value scalarOne.2.2 := unsignedInteger_den _

 theorem scalarOne_value : signedFractionValue scalarOne=1 := by simp [scalarOne,unsignedInteger_value,value]

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
open LLLFactor.RedBasis
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem rationalCode_value (q : ℚ) : (rationalCode q).value=q := Rat.num_div_den q

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem diagonalRow_polynomial : PolyBound diagonalRowRealizer := polynomial_comp
   (polynomial_pair (polynomial_comp (linear_polynomial linear_fst) range_polynomial) (linear_polynomial linear_snd))
     (polynomial_mapEnvironment diagonalWord_polynomial)

theorem matrixDiagonal_polynomial : PolyBound matrixDiagonalRealizer := polynomial_comp
   (polynomial_pair (polynomial_comp (linear_polynomial linear_fst) range_polynomial) (linear_polynomial linear_id))
   (polynomial_mapEnvironment (polynomial_comp (linear_polynomial approximationRowEnvironment_linear) diagonalRow_polynomial))

 theorem diagonalRow_correct {n : ℕ} (s : SignedWords) (hs : 0< value s.2.2) (i : Fin n) :
     RepresentsVector (diagonalRow (n,(i.val,s)))
       (rationalVector (fun j => if j=i then signedFractionValue s else 0)) := by
   refine ⟨fun j => if j=i then s else zeroSignedWord,?_,?_,?_⟩
   · simp only [diagonalRow]
     rw [map_range_ofFn]
     congr 1
     funext j
     simp only [diagonalWord,Fin.ext_iff]
   · intro j
     dsimp only
     by_cases h : j=i
     · simp only [if_pos h]; exact hs
     · simp only [if_neg h]; exact zeroSigned_den
   · intro j
     simp only [rationalVector,WithLp.ofLp_toLp]
     by_cases h : j=i
     · simp only [if_pos h]
     · simp only [if_neg h,zeroSigned_value,Rat.cast_zero]

 theorem matrixDiagonal_correct (n : ℕ) (s : SignedWords) (hs : 0< value s.2.2) :
     RepresentsMatrix (matrixDiagonal (n,s)) (signedFractionValue s • (1:Matrix (Fin n) (Fin n) ℚ)) := by
   refine ⟨fun i => diagonalRow (n,(i.val,s)),?_,?_⟩
   · simp only [matrixDiagonal]
     rw [map_range_ofFn]
   · intro i
     have hh := diagonalRow_correct s hs i
     have he : (fun j => if j=i then signedFractionValue s else 0)=
         (signedFractionValue s • (1:Matrix (Fin n) (Fin n) ℚ)) i := by
       funext j
       simp only [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
       by_cases h : j=i
       · subst j; simp
       · simp [h,Ne.symm h]
     rw [he] at hh
     exact hh

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem fractionValue_abs (s : SignedWords) : fractionValue s.2=|signedFractionValue s| := by
   rcases s with ⟨b,N,D⟩
   cases b <;> simp [fractionValue,signedFractionValue,signedValue,abs_div,
     abs_of_nonneg (Nat.cast_nonneg (value N): (0:ℚ)≤ value N),
     abs_of_nonneg (Nat.cast_nonneg (value D): (0:ℚ)≤ value D)]

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
open LLLFactor.RedBasis Matrix
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem normalizeEllipsoidState_polynomial : PolyBound normalizeEllipsoidStateRealizer := polynomial_pair
   (polynomial_comp (linear_polynomial linear_fst) normalizeMatrix_polynomial)
   (polynomial_comp (linear_polynomial linear_snd) normalizeVector_polynomial)

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem phaseInitialRaw_polynomial : PolyBound phaseInitialRawRealizer := polynomial_pair
   (polynomial_comp (linear_polynomial (linear_pair linear_id (linear_constant scalarOne))) matrixDiagonal_polynomial)
   (polynomial_comp (linear_polynomial (linear_pair linear_id (linear_constant signedZero))) replicateList_polynomial)

theorem phaseInitial_polynomial : PolyBound phaseInitialRealizer := polynomial_pair
   (linear_polynomial (linear_pair linear_id (linear_constant (0:ℕ))))
   (polynomial_comp phaseInitialRaw_polynomial normalizeEllipsoidState_polynomial)

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem zeroWord_iff (A : List Bool) : (trim A).isEmpty=true ↔ value A=0 := by
   constructor
   · intro h
     have hn : trim A=[] := List.isEmpty_iff.mp h
     rw [← trim_value,hn]
     rfl
   · intro h
     by_cases hn : trim A=[]
     · simp [hn]
     · have hp := BinaryGcd.value_positive (trim A) (trim_idem A) hn
       rw [trim_value,h] at hp
       omega

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
open LLLFactor.RedBasis
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem wordNonzero_polynomial : PolyBound wordNonzeroRealizer := polynomial_comp
   (polynomial_comp (linear_polynomial (linear_comp linear_snd linear_fst)) trim_polynomial) (linear_polynomial nonempty_linear)
 theorem wordNonzero_correct (s : SignedWords) (hd : 0 < value s.2.2) :
     wordNonzero s=true ↔ signedFractionValue s≠0 := by
   have hdQ : (value s.2.2:ℚ)≠0 := by exact_mod_cast (ne_of_gt hd)
   have hn : signedFractionValue s=0 ↔ value s.2.1=0 := by
     rcases s with ⟨b,N,D⟩
     cases b <;> simp [signedFractionValue,signedValue,div_eq_zero_iff,hdQ]
   have hz := zeroWord_iff s.2.1
   cases hb : (trim s.2.1).isEmpty <;> simp_all [wordNonzero]

theorem nonzeroCoordinate_polynomial : PolyBound nonzeroCoordinateRealizer := polynomial_comp
   (polynomial_comp (linear_polynomial (linear_pair linear_snd linear_fst)) (lookupList_polynomial signedZero)) wordNonzero_polynomial

theorem nonzeroIndices_polynomial : PolyBound nonzeroIndicesRealizer := polynomial_comp
   (polynomial_pair (polynomial_comp listLength_polynomial range_polynomial) (linear_polynomial linear_id))
   (filterEnvironment_polynomial nonzeroCoordinate_polynomial)

theorem findNonzero_polynomial : PolyBound findNonzeroRealizer := polynomial_comp
   nonzeroIndices_polynomial (linear_polynomial (linear_pair nonemptyNatList_linear headNat_linear))
 theorem nonzeroIndices_mem {n : ℕ} (ps : SignedVector) (p : Fin n → ℚ)
     (hps : RepresentsVector ps (rationalVector p)) (i : ℕ) :
     i∈nonzeroIndices ps ↔ ∃ j : Fin n,i=j.val ∧ p j≠0 := by
   have hn : ps.length=n := by obtain ⟨words,rfl,hD,hv⟩ := hps; simp
   simp only [nonzeroIndices,List.mem_filter,List.mem_range,hn]
   constructor
   · rintro ⟨hi,h⟩
     have hh := represents_lookup ps (rationalVector p) hps ⟨i,hi⟩ signedZero
     have hv : signedFractionValue ((ps.drop i).headD signedZero)=p ⟨i,hi⟩ := Rat.cast_injective (α:=ℝ) hh.2
     exact ⟨⟨i,hi⟩,rfl,by rw [←hv]; exact (wordNonzero_correct _ hh.1).mp h⟩
   · rintro ⟨j,rfl,hj⟩
     have hh := represents_lookup ps (rationalVector p) hps j signedZero
     have hv : signedFractionValue ((ps.drop j.val).headD signedZero)=p j := Rat.cast_injective (α:=ℝ) hh.2
     exact ⟨j.isLt,(wordNonzero_correct _ hh.1).mpr (by rwa [hv])⟩
 theorem findNonzero_correct {n : ℕ} (ps : SignedVector) (p : Fin n → ℚ)
     (hps : RepresentsVector ps (rationalVector p)) (hp : p≠0) :
     (findNonzero ps).1=true ∧ ∃ j : Fin n,(findNonzero ps).2=j.val ∧ p j≠0 := by
   have hne : nonzeroIndices ps≠[] := by
     intro he
     apply hp
     funext j
     by_contra hj
     have hm := (nonzeroIndices_mem ps p hps j.val).mpr ⟨j,rfl,hj⟩
     rw [he] at hm; cases hm
   have hm : (nonzeroIndices ps).headD 0∈nonzeroIndices ps := by
     cases he : nonzeroIndices ps with
     | nil => exact (hne he).elim
     | cons a xs => simp
   refine ⟨?_,(nonzeroIndices_mem ps p hps _).mp hm⟩
   cases he : nonzeroIndices ps with
   | nil => exact (hne he).elim
   | cons a xs => simp [findNonzero,he]

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α β γ : Type} [Coding α] [Coding β] [Coding γ]

theorem polynomial_expanded {f : α → β} {R : Realizer f} (hR : PolyBound R) (N : α → ℕ) : Expanded R N := by
   obtain ⟨C,q,hC,hR⟩ := hR
   refine ⟨C,q,hC,?_⟩
   intro x
   have hp := Nat.pow_le_pow_left (show volume x+1≤ volume x+N x+1 by omega) q
   exact ⟨(hR x).1.trans (Nat.mul_le_mul_left C hp),(hR x).2.trans (Nat.mul_le_mul_left C hp)⟩
 theorem expanded_comp {f : α → β} {g : β → γ} {R : Realizer f} {S : Realizer g} {N : α → ℕ}
     (hR : Expanded R N) (hS : PolyBound S) : Expanded (R.comp S) N := by
   obtain ⟨C,q,hC,hR⟩ := hR
   obtain ⟨D,r,hD,hS⟩ := hS
   refine ⟨C+D*(C+1)^r+10*(C+1),q+q*r,by positivity,?_⟩
   intro x
   let z := volume x+N x+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hp : 1≤ z^q := one_le_pow₀ hz
   have h1 := hR x
   change R.time x≤ C*z^q ∧ volume (f x)≤ C*z^q at h1
   have h2 := hS (f x)
   have hv : volume (f x)+1≤(C+1)*z^q := by nlinarith
   have hVp := Nat.pow_le_pow_left hv r
   rw [mul_pow,← pow_mul] at hVp
   have hq := Nat.pow_le_pow_right hz (show q≤ q+q*r by omega)
   have hr := Nat.pow_le_pow_right hz (show q*r≤ q+q*r by omega)
   have ht1 := h1.1.trans (Nat.mul_le_mul_left C hq)
   have ht2 := h2.1.trans (Nat.mul_le_mul_left D hVp)
   have ht2 := ht2.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (D*(C+1)^r) hr)
   have hc := (Nat.mul_le_mul_left 10 hv).trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (10*(C+1)) hq)
   have ho := h2.2.trans (Nat.mul_le_mul_left D hVp)
   have ho := ho.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (D*(C+1)^r) hr)
   constructor
   · rw [Realizer.time_comp]
     change _≤(C+D*(C+1)^r+10*(C+1))*z^(q+q*r)
     nlinarith only [ht1,ht2,hc]
   · change volume (g (f x))≤(C+D*(C+1)^r+10*(C+1))*z^(q+q*r)
     have hcoef : D*(C+1)^r≤ C+D*(C+1)^r+10*(C+1) := by omega
     exact ho.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (z^(q+q*r)) hcoef)
 theorem polynomial_comp_expanded {f : α → β} {g : β → γ} {R : Realizer f} {S : Realizer g} {N : β → ℕ}
     (hR : PolyBound R) (hS : Expanded S N) : Expanded (R.comp S) (N ∘ f) := by
   obtain ⟨C,q,hC,hR⟩ := hR
   obtain ⟨D,r,hD,hS⟩ := hS
   let e := q+(q+1)*r+1
   refine ⟨C+D*(C+2)^r+10*(C+1),e,by positivity,?_⟩
   intro x
   let z := volume x+N (f x)+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hN : N (f x)≤ z := by dsimp [z]; omega
   have hp := Nat.pow_le_pow_left (show volume x+1≤ z by dsimp [z]; omega) q
   have h1 := hR x
   have ht : R.time x≤ C*z^q := h1.1.trans (Nat.mul_le_mul_left C hp)
   have hv : volume (f x)≤ C*z^q := h1.2.trans (Nat.mul_le_mul_left C hp)
   have hq : z^q≤ z^(q+1) := Nat.pow_le_pow_right hz (by omega)
   have hze : z≤ z^(q+1) := by simpa only [pow_one] using Nat.pow_le_pow_right hz (by omega : 1≤ q+1)
   have hv' := hv.trans (Nat.mul_le_mul_left C hq)
   have hbase : volume (f x)+N (f x)+1≤(C+2)*z^(q+1) := by nlinarith
   have h2 := hS (f x)
   have hbp := Nat.pow_le_pow_left hbase r
   rw [mul_pow,← pow_mul] at hbp
   have hqe : z^q≤ z^e := Nat.pow_le_pow_right hz (by dsimp [e]; omega)
   have hre : z^((q+1)*r)≤ z^e := Nat.pow_le_pow_right hz (by dsimp [e]; omega)
   have ht1 := ht.trans (Nat.mul_le_mul_left C hqe)
   have ht2 := h2.1.trans (Nat.mul_le_mul_left D hbp)
   have ht2 := ht2.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (D*(C+2)^r) hre)
   have ho := h2.2.trans (Nat.mul_le_mul_left D hbp)
   have ho := ho.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (D*(C+2)^r) hre)
   have hv1 : volume (f x)+1≤(C+1)*z^q := by have hh := one_le_pow₀ hz (n:=q); nlinarith
   have hc := (Nat.mul_le_mul_left 10 hv1).trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (10*(C+1)) hqe)
   constructor
   · rw [Realizer.time_comp]
     change _≤(C+D*(C+2)^r+10*(C+1))*z^e
     nlinarith only [ht1,ht2,hc]
   · change volume (g (f x))≤(C+D*(C+2)^r+10*(C+1))*z^e
     have hcoef : D*(C+2)^r≤ C+D*(C+2)^r+10*(C+1) := by omega
     exact ho.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (z^e) hcoef)

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α β γ : Type} [Coding α] [Coding β] [Coding γ]
 theorem expanded_pair {f : α → β} {g : α → γ} {R : Realizer f} {S : Realizer g} {N : α → ℕ}
     (hR : Expanded R N) (hS : Expanded S N) : Expanded (R.pair S) N := by
   obtain ⟨C,q,hC,hR⟩ := hR
   obtain ⟨D,r,hD,hS⟩ := hS
   refine ⟨21*C+21*D+40,q+r+1,by positivity,?_⟩
   intro x
   let z := volume x+N x+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hq : z^q≤ z^(q+r+1) := Nat.pow_le_pow_right hz (by omega)
   have hr : z^r≤ z^(q+r+1) := Nat.pow_le_pow_right hz (by omega)
   have hv : volume x+1≤ z^(q+r+1) := (show volume x+1≤ z by dsimp [z]; omega).trans
     (by simpa only [pow_one] using Nat.pow_le_pow_right hz (by omega : 1≤ q+r+1))
   have h1 := hR x
   have h2 := hS x
   change R.time x≤ C*z^q ∧ volume (f x)≤ C*z^q at h1
   change S.time x≤ D*z^r ∧ volume (g x)≤ D*z^r at h2
   have ht1 := h1.1.trans (Nat.mul_le_mul_left C hq)
   have ht2 := h2.1.trans (Nat.mul_le_mul_left D hr)
   have ho1 := h1.2.trans (Nat.mul_le_mul_left C hq)
   have ho2 := h2.2.trans (Nat.mul_le_mul_left D hr)
   constructor
   · rw [Realizer.time_pair]
     change _≤(21*C+21*D+40)*z^(q+r+1)
     nlinarith only [ht1,ht2,ho1,ho2,hv]
   · change volume (f x,g x)≤(21*C+21*D+40)*z^(q+r+1)
     rw [volume_pair]
     nlinarith only [ho1,ho2,hv]
end EdgeSublinearMWIS.Main.RealizerBounds

namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α β γ : Type} [Coding α] [Coding β] [Coding γ]
 theorem expanded_comp_expanded {f : α → β} {g : β → γ} {R : Realizer f} {S : Realizer g}
     {N : α → ℕ} {M : β → ℕ} (hR : Expanded R N) (hS : Expanded S M) :
     Expanded (R.comp S) (fun x => N x+M (f x)) := by
   obtain ⟨C,q,hC,hR⟩ := hR
   obtain ⟨D,r,hD,hS⟩ := hS
   let e := q+(q+1)*r+1
   refine ⟨C+D*(C+2)^r+10*(C+1),e,by positivity,?_⟩
   intro x
   let z := volume x+(N x+M (f x))+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hM : M (f x)≤ z := by dsimp [z]; omega
   have hp := Nat.pow_le_pow_left (show volume x+N x+1≤ z by dsimp [z]; omega) q
   have h1 := hR x
   have ht : R.time x≤ C*z^q := h1.1.trans (Nat.mul_le_mul_left C hp)
   have hv : volume (f x)≤ C*z^q := h1.2.trans (Nat.mul_le_mul_left C hp)
   have hq : z^q≤ z^(q+1) := Nat.pow_le_pow_right hz (by omega)
   have hze : z≤ z^(q+1) := by simpa only [pow_one] using Nat.pow_le_pow_right hz (by omega : 1≤ q+1)
   have hv' := hv.trans (Nat.mul_le_mul_left C hq)
   have hbase : volume (f x)+M (f x)+1≤(C+2)*z^(q+1) := by nlinarith
   have h2 := hS (f x)
   have hbp := Nat.pow_le_pow_left hbase r
   rw [mul_pow,← pow_mul] at hbp
   have hqe : z^q≤ z^e := Nat.pow_le_pow_right hz (by dsimp [e]; omega)
   have hre : z^((q+1)*r)≤ z^e := Nat.pow_le_pow_right hz (by dsimp [e]; omega)
   have ht1 := ht.trans (Nat.mul_le_mul_left C hqe)
   have ht2 := h2.1.trans (Nat.mul_le_mul_left D hbp)
   have ht2 := ht2.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (D*(C+2)^r) hre)
   have ho := h2.2.trans (Nat.mul_le_mul_left D hbp)
   have ho := ho.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (D*(C+2)^r) hre)
   have hv1 : volume (f x)+1≤(C+1)*z^q := by have hh := one_le_pow₀ hz (n:=q); nlinarith
   have hc := (Nat.mul_le_mul_left 10 hv1).trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (10*(C+1)) hqe)
   constructor
   · rw [Realizer.time_comp]
     change _≤(C+D*(C+2)^r+10*(C+1))*z^e
     nlinarith only [ht1,ht2,hc]
   · change volume (g (f x))≤(C+D*(C+2)^r+10*(C+1))*z^e
     exact ho.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (z^e) (show D*(C+2)^r≤ C+D*(C+2)^r+10*(C+1) by omega))
end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem value_expanded : Expanded valueRealizer value := by
   obtain ⟨C,q,hC,hT⟩ := value_time
   refine ⟨C+3,q+1,by omega,?_⟩
   intro A
   let z := volume A+value A+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hl := bits_length_volume A
   have hbase : value A+A.length+1≤ z := by dsimp [z]; omega
   have hp : z^q≤ z^(q+1) := Nat.pow_le_pow_right hz (by omega)
   have ht := (hT A).trans ((Nat.mul_le_mul_left C (Nat.pow_le_pow_left hbase q)).trans (Nat.mul_le_mul_left C hp))
   have hv : value A+1≤ z^(q+1) := (show value A+1≤ z by dsimp [z]; omega).trans
     (by simpa only [pow_one] using Nat.pow_le_pow_right hz (by omega : 1≤ q+1))
   constructor
   · exact ht.trans (Nat.mul_le_mul_right _ (by omega))
   · change volume (value A)≤(C+3)*z^(q+1)
     rw [volume_nat]
     nlinarith

theorem readUnboundedNatural_expanded : Expanded readUnboundedNaturalRealizer (fun L => value (readWord L).1) :=
   polynomial_comp_expanded readWord_polynomial (expanded_pair
     (polynomial_comp_expanded (linear_polynomial linear_fst) value_expanded)
     (polynomial_expanded (linear_polynomial linear_snd) (fun s : List Bool×List Bool => value s.1)))
 theorem readUnboundedNatural_encoded (n : ℕ) (rest : List Bool) : readUnboundedNatural (encodeNat n++rest)=(n,rest) := by
   simp only [readUnboundedNatural,readWord_encoded,value_natBits]
end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem rationalCode_bits (q : ℚ) : (rationalCode q).bits=encodeRat q := rfl

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical BigOperators
open LLLFactor.RedBasis Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.RawStack
open InverseMath GLS.EllipsoidSequence GLS.EllipsoidRounding GLS.Cast

 theorem phaseInitial_correct (n : ℕ) :
     (phaseInitial n).1=(n,0) ∧
       RepresentsMatrix (phaseInitial n).2.1 (1:Matrix (Fin n) (Fin n) ℚ) ∧
       RepresentsVector (phaseInitial n).2.2 (rationalVector (0:Fin n → ℚ)) ∧
       (∀ row∈(phaseInitial n).2.1,VectorCanonical row) ∧ VectorCanonical (phaseInitial n).2.2 := by
   have hm := matrixDiagonal_correct n scalarOne scalarOne_den
   rw [scalarOne_value,one_smul] at hm
   have hv : RepresentsVector (List.replicate n signedZero) (rationalVector (0:Fin n → ℚ)) := by
     refine ⟨fun _ => signedZero,?_,fun _ => zero_denpos,?_⟩
     · simp
     · intro i; simp only [zero_value,rationalVector,WithLp.ofLp_toLp,Pi.zero_apply,Rat.cast_zero]
   have hM := normalizeMatrix_rep hm
   have hV := normalizeVector_rep hv
   exact ⟨rfl,hM.1,hV.1,hM.2,hV.2⟩

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical BigOperators
open LLLFactor.RedBasis Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.RawStack
open GLS.EllipsoidSequence

theorem findNonzero_true_iff {n : ℕ} (ps : SignedVector) (p : Fin n → ℚ)
     (hps : RepresentsVector ps (rationalVector p)) : (findNonzero ps).1=true ↔ p≠0 := by
   constructor
   · intro hflag hp
     have he : nonzeroIndices ps=[] := by
       apply List.eq_nil_iff_forall_not_mem.mpr
       intro i hi
       obtain ⟨j,hj,hpj⟩ := (nonzeroIndices_mem ps p hps i).mp hi
       apply hpj
       rw [hp,Pi.zero_apply]
     simp only [findNonzero,he,List.isEmpty_nil,Bool.not_true] at hflag
     contradiction
   · intro hp
     exact (findNonzero_correct ps p hps hp).1

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical BigOperators
open LLLFactor.RedBasis Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.RawStack

theorem rationalWords_rep {n : ℕ} (a : Fin n → ℚ) : RepresentsVector (rationalWords a) (rationalVector a) := by
   refine ⟨fun i => codeWords (rationalCode (a i)),rfl,?_,?_⟩
   · intro i
     change 0 < value (natBits (a i).den)
     rw [value_natBits]
     exact (a i).den_pos
   · intro i
     rw [signedFractionValue_code,rationalCode_value]
     rfl

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical BigOperators
open LLLFactor.RedBasis Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.RawStack

 theorem serializeRationalVector_rep {n : ℕ} (xs : SignedVector) (a : Fin n → ℚ)
     (hx : RepresentsVector xs (rationalVector a)) : serializeRow xs=vectorBits a := by
   obtain ⟨words,rfl,hD,hv⟩ := hx
   have hval (i : Fin n) : signedFractionValue (words i)=a i := Rat.cast_injective (α:=ℝ) (hv i)
   simp only [serializeRow,List.flatMap_def,List.map_ofFn,vectorBits]
   congr 1
   congr 1
   funext i
   have hh := rationalBits_correct (words i).1 (words i).2.1 (words i).2.2 (hD i)
   change rationalBits (words i)=encodeRat (signedFractionValue (words i)) at hh
   simpa only [Function.comp_apply,hval i] using hh
 theorem rationalVectorCode_bits {n : ℕ} (a : Fin n → ℚ) :
     (List.ofFn (fun i => rationalCode (a i))).flatMap RationalCode.bits=vectorBits a := by
   simp only [List.flatMap_def,List.map_ofFn,Function.comp_def,rationalCode_bits,vectorBits]

end EdgeSublinearMWIS.Main.RawStack
end
end

section
/-! The finite-state transport is adapted from the Apache-2.0 Prove2Me proof
of IntConeFPT.oracle_loop. Here every public word is Boolean and the time
and query bounds use HMBinPacking's ordinary and oracle TM2 semantics. -/
set_option autoImplicit false

open Turing HMBinPacking Function

namespace PackingShortDialog

attribute [local instance] FinTM2.kDecidableEq FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

inductive Aux | qs | ta | tb
  deriving DecidableEq

instance : Fintype Aux := ⟨{.qs, .ta, .tb}, fun x => by cases x <;> simp⟩

inductive WL | start | mark | U | U2 | V | ask | R | R2 | R3 | R4
  deriving DecidableEq

instance : Fintype WL :=
  ⟨{.start, .mark, .U, .U2, .V, .ask, .R, .R2, .R3, .R4}, fun x => by cases x <;> simp⟩

variable (M : Turing.TM2ComputableAux Bool Bool)

abbrev Key := M.tm.K ⊕ Aux
@[reducible] def GG : Key M → Type
  | .inl k => M.tm.Γ k
  | .inr _ => Bool
abbrev Lab := M.tm.Λ ⊕ WL
abbrev St := M.tm.σ × Option Bool
abbrev Code := TM2.Stmt (GG M) (Lab M) (St M)

def pack (s : ∀ k, List (M.tm.Γ k)) (qs ta tb : List Bool) : ∀ k, List (GG M k)
  | .inl k => s k
  | .inr .qs => qs
  | .inr .ta => ta
  | .inr .tb => tb

lemma upd_inl (s : ∀ k, List (M.tm.Γ k)) (qs ta tb : List Bool) (k : M.tm.K) (v : List (M.tm.Γ k)) :
    update (pack M s qs ta tb) (.inl k) v = pack M (update s k v) qs ta tb := by
  funext i; rcases i with i | a
  · by_cases h : i = k
    · subst i; simp [pack]
    · simp [pack, update, h]
  · cases a <;> rfl

lemma upd_qs (s : ∀ k, List (M.tm.Γ k)) (qs ta tb w : List Bool) :
    update (pack M s qs ta tb) (.inr .qs) w = pack M s w ta tb := by
  funext i; rcases i with i | a
  · rfl
  · cases a <;> rfl

lemma upd_ta (s : ∀ k, List (M.tm.Γ k)) (qs ta tb w : List Bool) :
    update (pack M s qs ta tb) (.inr .ta) w = pack M s qs w tb := by
  funext i; rcases i with i | a
  · rfl
  · cases a <;> rfl

lemma upd_tb (s : ∀ k, List (M.tm.Γ k)) (qs ta tb w : List Bool) :
    update (pack M s qs ta tb) (.inr .tb) w = pack M s qs ta w := by
  funext i; rcases i with i | a
  · rfl
  · cases a <;> rfl

def tr : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ → Code M
  | .push k f q => .push (.inl k) (fun v => f v.1) (tr q)
  | .peek k f q => .peek (.inl k) (fun v o => (f v.1 o, v.2)) (tr q)
  | .pop k f q => .pop (.inl k) (fun v o => (f v.1 o, v.2)) (tr q)
  | .load f q => .load (fun v => (f v.1, v.2)) (tr q)
  | .branch f q r => .branch (fun v => f v.1) (tr q) (tr r)
  | .goto f => .goto (fun v => .inl (f v.1))
  | .halt => .goto (fun _ => .inr .mark)

def loc : Option M.tm.Λ → Option (Lab M)
  | none => some (.inr .mark)
  | some l => some (.inl l)

def liftCfg (c : M.tm.Cfg) (qs ta tb : List Bool) : TM2.Cfg (GG M) (Lab M) (St M) :=
  ⟨loc M c.l, (c.var, none), pack M c.stk qs ta tb⟩

lemma trStep (q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ) (v : M.tm.σ) (s : ∀ k, List (M.tm.Γ k))
    (qs ta tb : List Bool) :
    TM2.stepAux (tr M q) (v, none) (pack M s qs ta tb) =
      liftCfg M (TM2.stepAux q v s) qs ta tb := by
  induction q generalizing v s with
  | push k f q ih =>
      simp only [tr, TM2.stepAux, upd_inl]
      exact ih v (update s k (f v :: s k))
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
      simp only [tr, TM2.stepAux, upd_inl, pack]
      exact ih _ _
  | load f q ih => exact ih _ _
  | branch f q r ih jh => cases h : f v <;> simp [tr, TM2.stepAux, h, ih, jh]
  | goto f => rfl
  | halt => rfl

def normalStart : Code M :=
  .load (fun v=>(v.1,none)) (.push (.inl M.tm.k₀) (fun _=>M.inputAlphabet.symm false) (.goto fun _=>.inl M.tm.main))
def tinyStart : Code M :=
  .peek (.inl M.tm.k₀) (fun v o=>(v.1,o.map M.inputAlphabet))
    (.branch (fun v=>v.2 == some false)
      (.pop (.inl M.tm.k₀) (fun v _=>(v.1,none))
        (.peek (.inl M.tm.k₀) (fun v o=>(v.1,o.map M.inputAlphabet))
          (.branch (fun v=>v.2 == some false)
            (.pop (.inl M.tm.k₀) (fun v _=>(v.1,none)) (.push (.inl M.tm.k₁) (fun _=>M.outputAlphabet.symm true) .halt))
            (.push (.inl M.tm.k₀) (fun _=>M.inputAlphabet.symm false) (normalStart M)))))
      (normalStart M))
def prog : Lab M → Code M
  | .inl l => tr M (M.tm.m l)
  | .inr .start => tinyStart M
  | .inr .mark =>
      .pop (.inl M.tm.k₁) (fun v o => (v.1, o.map M.outputAlphabet))
        (.branch (fun v => v.2 == some false)
          (.load (fun v => (v.1, none)) (.goto fun _ => .inr .U))
          (.load (fun v => (v.1, none)) .halt))
  | .inr .U =>
      .pop (.inl M.tm.k₁) (fun v o => (v.1, o.map M.outputAlphabet))
        (.branch (fun v => v.2 == some true) (.goto fun _ => .inr .U2)
          (.branch (fun v => v.2 == some false) (.load (fun v => (v.1, none)) (.goto fun _ => .inr .V))
            (.load (fun v => (v.1, none)) .halt)))
  | .inr .U2 =>
      .pop (.inl M.tm.k₁) (fun v o => (v.1, o.map M.outputAlphabet))
        (.push (.inr .ta) (fun v => v.2.getD true) (.load (fun v => (v.1, none)) (.goto fun _ => .inr .U)))
  | .inr .V =>
      .pop (.inr .ta) (fun v o => (v.1, o))
        (.branch (fun v => v.2.isSome)
          (.push (.inr .qs) (fun v => v.2.getD true) (.load (fun v => (v.1, none)) (.goto fun _ => .inr .V)))
          (.goto fun _ => .inr .ask))
  | .inr .ask => .halt
  | .inr .R =>
      .pop (.inl M.tm.k₁) (fun v o => (v.1, o.map M.outputAlphabet))
        (.branch (fun v => v.2.isSome)
          (.push (.inr .ta) (fun v => v.2.getD true) (.load (fun v => (v.1, none)) (.goto fun _ => .inr .R)))
          (.goto fun _ => .inr .R2))
  | .inr .R2 =>
      .pop (.inr .qs) (fun v o => (v.1, o))
        (.branch (fun v => v.2.isSome)
          (.push (.inr .tb) (fun v => v.2.getD true) (.load (fun v => (v.1, none)) (.goto fun _ => .inr .R2)))
          (.goto fun _ => .inr .R3))
  | .inr .R3 =>
      .pop (.inr .tb) (fun v o => (v.1, o))
        (.branch (fun v => v.2.isSome)
          (.push (.inl M.tm.k₀) (fun v => M.inputAlphabet.symm (v.2.getD true))
            (.load (fun v => (v.1, none)) (.goto fun _ => .inr .R3)))
          (.push (.inl M.tm.k₀) (fun _ => M.inputAlphabet.symm false) (.goto fun _ => .inr .R4)))
  | .inr .R4 =>
      .pop (.inr .ta) (fun v o => (v.1, o))
        (.branch (fun v => v.2.isSome)
          (.push (.inl M.tm.k₀) (fun v => M.inputAlphabet.symm (v.2.getD true))
            (.push (.inl M.tm.k₀) (fun _ => M.inputAlphabet.symm true)
              (.load (fun v => (v.1, none)) (.goto fun _ => .inr .R4))))
          (.goto fun _ => .inl M.tm.main))

abbrev loopMachine : Turing.TM2ComputableAux Bool Bool where
  tm :=
    { K := Key M
      k₀ := .inl M.tm.k₀
      k₁ := .inl M.tm.k₁
      Γ := GG M
      Λ := Lab M
      main := .inr .start
      σ := St M
      initialState := (M.tm.initialState, none)
      m := prog M }
  inputAlphabet := M.inputAlphabet
  outputAlphabet := M.outputAlphabet

noncomputable def loopOM : OracleMachine where
  M := loopMachine M
  qs := .inr .qs
  qsAlphabet := Equiv.refl _
  ask := .inr .ask
  resume := .inr .R
  decEqΛ := Classical.decEq _

variable (O : List Bool → List Bool)

abbrev OC := OCfg (loopOM M)

abbrev mk (l : Lab M) (v : St M) (stk : ∀ k, List (GG M k)) : OC M := ⟨some l, v, stk⟩

noncomputable def oIt (n : ℕ) (c : Option (OC M)) : Option (OC M) :=
  (flip Option.bind (oStep (loopOM M) O))^[n] c

def Reach (G : List Bool → Prop) (c c' : OC M) (m : ℕ) : Prop :=
  oIt M O m (some c) = some c' ∧
    ∀ j < m, ∀ e : OC M, oIt M O j (some c) = some e → e.l = some (.inr .ask) →
      G (e.stk (.inr .qs))

lemma oIt_add (m n : ℕ) (c : Option (OC M)) : oIt M O (n + m) c = oIt M O n (oIt M O m c) := by
  unfold oIt; rw [Function.iterate_add_apply]

lemma Reach.refl (G : List Bool → Prop) (c : OC M) : Reach M O G c c 0 :=
  ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩

lemma Reach.trans {G : List Bool → Prop} {c c' c'' : OC M} {m n : ℕ}
    (h1 : Reach M O G c c' m) (h2 : Reach M O G c' c'' n) : Reach M O G c c'' (m + n) := by
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, oIt_add, h1.1, h2.1]
  · intro j hj e he hl
    by_cases hjm : j < m
    · exact h1.2 j hjm e he hl
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + m := ⟨j - m, by omega⟩
      rw [oIt_add, h1.1] at he
      exact h2.2 j' (by omega) e he hl

lemma Reach.step_na {G : List Bool → Prop} {c c' : OC M} (h : oStep (loopOM M) O c = some c')
    (hl : c.l ≠ some (.inr .ask)) : Reach M O G c c' 1 := by
  refine ⟨h, ?_⟩
  intro j hj e he hle
  obtain rfl : j = 0 := by omega
  have : e = c := (Option.some.inj he).symm
  subst this
  exact absurd hle hl

lemma oStep_na (c : OC M) (hl : c.l ≠ some (.inr .ask)) :
    oStep (loopOM M) O c = (loopMachine M).tm.step c := by
  unfold oStep
  exact if_neg hl

lemma oStep_lab (L : Lab M) (hL : L ≠ .inr .ask) (v : St M) (stk : ∀ k, List (GG M k)) :
    oStep (loopOM M) O (mk M L v stk) = some (TM2.stepAux (prog M L) v stk) := by
  rw [oStep_na M O _ (fun h => hL (Option.some.inj h))]
  rfl

/-- one step from a non-ask label -/
lemma Reach.lab {G : List Bool → Prop} (L : Lab M) (hL : L ≠ .inr .ask) (v : St M)
    (stk : ∀ k, List (GG M k)) (c' : OC M) (h : TM2.stepAux (prog M L) v stk = c') :
    Reach M O G (mk M L v stk) c' 1 :=
  Reach.step_na M O (by rw [oStep_lab M O L hL]; exact congrArg some h) (fun h' => hL (Option.some.inj h'))

lemma nullIt : ∀ n, (flip Option.bind M.tm.step)^[n] none = none
  | 0 => rfl
  | n + 1 => by rw [Function.iterate_succ_apply]; exact nullIt n

lemma sim (G : List Bool → Prop) (qs ta tb : List Bool) :
    ∀ n (c d : M.tm.Cfg), (flip Option.bind M.tm.step)^[n] (some c) = some d → (∃ l, c.l = some l) ∨ n = 0 →
      Reach M O G (liftCfg M c qs ta tb) (liftCfg M d qs ta tb) n
  | 0, c, d, h, _ => by
      have he : c = d := Option.some.inj h
      subst d
      exact Reach.refl M O G _
  | n + 1, c, d, h, _ => by
      rw [Function.iterate_succ_apply] at h
      rcases c with ⟨l, v, s⟩
      cases l with
      | none =>
          change (flip Option.bind M.tm.step)^[n] none = some d at h
          rw [nullIt] at h
          contradiction
      | some l =>
          change (flip Option.bind M.tm.step)^[n] (some (TM2.stepAux (M.tm.m l) v s)) = some d at h
          have h1 : Reach M O G (liftCfg M ⟨some l, v, s⟩ qs ta tb)
              (liftCfg M (TM2.stepAux (M.tm.m l) v s) qs ta tb) 1 :=
            Reach.lab M O (.inl l) (by simp) (v, none) _ _ (trStep M _ v s qs ta tb)
          have h2 : Reach M O G (liftCfg M (TM2.stepAux (M.tm.m l) v s) qs ta tb) (liftCfg M d qs ta tb) n := by
            cases n with
            | zero =>
                have he : TM2.stepAux (M.tm.m l) v s = d := Option.some.inj h
                rw [he]; exact Reach.refl M O G _
            | succ n =>
                refine sim G qs ta tb (n + 1) _ d h (Or.inl ?_)
                rcases hc : TM2.stepAux (M.tm.m l) v s with ⟨l', v', s'⟩
                cases l' with
                | none =>
                    rw [hc, Function.iterate_succ_apply] at h
                    change (flip Option.bind M.tm.step)^[n] none = some d at h
                    rw [nullIt] at h
                    contradiction
                | some l' => exact ⟨l', rfl⟩
          have := Reach.trans M O h1 h2
          rwa [Nat.add_comm] at this

end PackingShortDialog

set_option autoImplicit false

open Turing HMBinPacking Function

namespace PackingShortDialog

attribute [local instance] FinTM2.kDecidableEq FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

variable (M : Turing.TM2ComputableAux Bool Bool) (O : List Bool → List Bool) (G : List Bool → Prop)

/-- stacks of `M` holding only an output word -/
def H (w : List Bool) : ∀ k, List (M.tm.Γ k) :=
  update (fun _ => []) M.tm.k₁ (w.map M.outputAlphabet.symm)

/-- stacks of `M` holding only an input word -/
def I (w : List Bool) : ∀ k, List (M.tm.Γ k) :=
  update (fun _ => []) M.tm.k₀ (w.map M.inputAlphabet.symm)

lemma H_k1 (w : List Bool) : H M w M.tm.k₁ = w.map M.outputAlphabet.symm := by simp [H]
lemma H_upd (w w' : List Bool) : update (H M w) M.tm.k₁ (w'.map M.outputAlphabet.symm) = H M w' := by
  simp [H]
lemma I_k0 (w : List Bool) : I M w M.tm.k₀ = w.map M.inputAlphabet.symm := by simp [I]
lemma I_upd (w w' : List Bool) : update (I M w) M.tm.k₀ (w'.map M.inputAlphabet.symm) = I M w' := by
  simp [I]
lemma H_nil : H M [] = fun _ => [] := by
  funext k; by_cases h : k = M.tm.k₁ <;> simp [H, h]
lemma I_nil : I M [] = fun _ => [] := by
  funext k; by_cases h : k = M.tm.k₀ <;> simp [I, h]

variable (v1 : M.tm.σ)

lemma U_zero (b : Bool) (w qs ta tb : List Bool) :
    Reach M O G (mk M (.inr .U) (v1, none) (pack M (H M (true :: b :: w)) qs ta tb))
      (mk M (.inr .U) (v1, none) (pack M (H M w) qs (b :: ta) tb)) 2 := by
  have h1 : Reach M O G (mk M (.inr .U) (v1, none) (pack M (H M (true :: b :: w)) qs ta tb))
      (mk M (.inr .U2) (v1, some true) (pack M (H M (b :: w)) qs ta tb)) 1 := by
    apply Reach.lab M O (.inr .U) (by simp)
    simp only [prog, TM2.stepAux, pack, H_k1, List.map_cons, List.head?_cons, List.tail_cons, Option.map_some,
      Equiv.apply_symm_apply, upd_inl]
    rw [show (M.outputAlphabet.symm b :: List.map (⇑M.outputAlphabet.symm) w) =
      (b :: w).map M.outputAlphabet.symm from rfl, H_upd]
    rfl
  have h2 : Reach M O G (mk M (.inr .U2) (v1, some true) (pack M (H M (b :: w)) qs ta tb))
      (mk M (.inr .U) (v1, none) (pack M (H M w) qs (b :: ta) tb)) 1 := by
    apply Reach.lab M O (.inr .U2) (by simp)
    simp only [prog, TM2.stepAux, pack, H_k1, List.map_cons, List.head?_cons, List.tail_cons, Option.map_some,
      Equiv.apply_symm_apply, upd_inl, H_upd, upd_ta, Option.getD_some]
    rfl
  exact Reach.trans M O h1 h2

lemma U_loop (q rest qs tb : List Bool) : ∀ ta : List Bool,
    Reach M O G (mk M (.inr .U) (v1, none) (pack M (H M (q.flatMap (fun a => [true, a]) ++ rest)) qs ta tb))
      (mk M (.inr .U) (v1, none) (pack M (H M rest) qs (q.reverse ++ ta) tb)) (2 * q.length) := by
  induction q with
  | nil => intro ta; exact Reach.refl M O G _
  | cons a q ih =>
    intro ta
    have h1 := U_zero M O G v1 a (q.flatMap (fun a => [true, a]) ++ rest) qs ta tb
    have h2 := ih (a :: ta)
    have := Reach.trans M O h1 h2
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.reverse_cons, List.append_assoc,
      List.length_cons] at this ⊢
    rw [show 2 * (q.length + 1) = 2 + 2 * q.length by ring]
    exact this

lemma U_one (w qs ta tb : List Bool) :
    Reach M O G (mk M (.inr .U) (v1, none) (pack M (H M (false :: w)) qs ta tb))
      (mk M (.inr .V) (v1, none) (pack M (H M w) qs ta tb)) 1 := by
  apply Reach.lab M O (.inr .U) (by simp)
  simp only [prog, TM2.stepAux, pack, H_k1, List.map_cons, List.head?_cons, List.tail_cons, Option.map_some,
    Equiv.apply_symm_apply, upd_inl, H_upd]
  rfl

lemma markDone (w : List Bool) :
    Reach M O G (mk M (.inr .mark) (v1, none) (pack M (H M (true :: w)) [] [] []))
      (⟨none, (v1, none), pack M (H M w) [] [] []⟩ : OC M) 1 := by
  apply Reach.lab M O (.inr .mark) (by simp)
  simp only [prog, TM2.stepAux, pack, H_k1, List.map_cons, List.head?_cons, List.tail_cons, Option.map_some,
    Equiv.apply_symm_apply, upd_inl, H_upd]
  rfl

lemma markMore (w : List Bool) :
    Reach M O G (mk M (.inr .mark) (v1, none) (pack M (H M (false :: w)) [] [] []))
      (mk M (.inr .U) (v1, none) (pack M (H M w) [] [] [])) 1 := by
  apply Reach.lab M O (.inr .mark) (by simp)
  simp only [prog, TM2.stepAux, pack, H_k1, List.map_cons, List.head?_cons, List.tail_cons, Option.map_some,
    Equiv.apply_symm_apply, upd_inl, H_upd]
  rfl

lemma V_loop (s : ∀ k, List (M.tm.Γ k)) (tb : List Bool) : ∀ ta qs : List Bool,
    Reach M O G (mk M (.inr .V) (v1, none) (pack M s qs ta tb))
      (mk M (.inr .ask) (v1, none) (pack M s (ta.reverse ++ qs) [] tb)) (ta.length + 1) := by
  intro ta
  induction ta with
  | nil =>
    intro qs
    apply Reach.lab M O (.inr .V) (by simp)
    simp only [prog, TM2.stepAux, pack, List.head?_nil, List.tail_nil, upd_ta]
    rfl
  | cons a ta ih =>
    intro qs
    have h1 : Reach M O G (mk M (.inr .V) (v1, none) (pack M s qs (a :: ta) tb))
        (mk M (.inr .V) (v1, none) (pack M s (a :: qs) ta tb)) 1 := by
      apply Reach.lab M O (.inr .V) (by simp)
      simp only [prog, TM2.stepAux, pack, List.head?_cons, List.tail_cons, upd_ta, upd_qs, Option.getD_some]
      rfl
    have := Reach.trans M O h1 (ih (a :: qs))
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append, List.length_cons] at this ⊢
    rw [show ta.length + 1 + 1 = 1 + (ta.length + 1) by ring]
    exact this

lemma ask_step (s : ∀ k, List (M.tm.Γ k)) (q ta tb : List Bool) (v : St M) (hG : G q) :
    Reach M O G (mk M (.inr .ask) v (pack M s q ta tb))
      (mk M (.inr .R) v (pack M s (O q) ta tb)) 1 := by
  refine ⟨?_, ?_⟩
  · show oStep (loopOM M) O (mk M (.inr .ask) v (pack M s q ta tb)) = _
    have h : oStep (loopOM M) O (mk M (.inr .ask) v (pack M s q ta tb)) =
        some ⟨some (.inr .R), v, update (pack M s q ta tb) (.inr .qs) ((O (q.map id)).map id)⟩ := by
      unfold oStep
      exact if_pos rfl
    refine h.trans (congrArg some ?_)
    show (⟨some (.inr .R), v, _⟩ : OC M) = ⟨some (.inr .R), v, _⟩
    congr 1
    funext i
    rcases i with i | a
    · show update (pack M s q ta tb) (.inr .qs) ((O (q.map id)).map id) (.inl i) = _
      refine (Function.update_of_ne (by simp) _ _).trans ?_
      rfl
    · cases a
      · show update (pack M s q ta tb) (.inr .qs) ((O (q.map id)).map id) (.inr .qs) = _
        rw [Function.update_self, List.map_id, List.map_id]
        rfl
      · show update (pack M s q ta tb) (.inr .qs) ((O (q.map id)).map id) (.inr .ta) = _
        refine (Function.update_of_ne (by simp) _ _).trans ?_
        rfl
      · show update (pack M s q ta tb) (.inr .qs) ((O (q.map id)).map id) (.inr .tb) = _
        refine (Function.update_of_ne (by simp) _ _).trans ?_
        rfl
  · intro j hj e he _
    obtain rfl : j = 0 := by omega
    have : e = mk M (.inr .ask) v (pack M s q ta tb) := (Option.some.inj he).symm
    subst this
    exact hG

lemma R_loop (qs tb : List Bool) : ∀ st ta : List Bool,
    Reach M O G (mk M (.inr .R) (v1, none) (pack M (H M st) qs ta tb))
      (mk M (.inr .R2) (v1, none) (pack M (H M []) qs (st.reverse ++ ta) tb)) (st.length + 1) := by
  intro st
  induction st with
  | nil =>
    intro ta
    apply Reach.lab M O (.inr .R) (by simp)
    simp only [prog, TM2.stepAux, pack, H_k1, List.map_nil, List.head?_nil, List.tail_nil, Option.map_none,
      upd_inl]
    rw [show ([] : List (M.tm.Γ M.tm.k₁)) = ([] : List Bool).map M.outputAlphabet.symm from rfl, H_upd]
    rfl
  | cons a st ih =>
    intro ta
    have h1 : Reach M O G (mk M (.inr .R) (v1, none) (pack M (H M (a :: st)) qs ta tb))
        (mk M (.inr .R) (v1, none) (pack M (H M st) qs (a :: ta) tb)) 1 := by
      apply Reach.lab M O (.inr .R) (by simp)
      simp only [prog, TM2.stepAux, pack, H_k1, List.map_cons, List.head?_cons, List.tail_cons, Option.map_some,
        Equiv.apply_symm_apply, upd_inl, H_upd, upd_ta, Option.getD_some]
      rfl
    have := Reach.trans M O h1 (ih (a :: ta))
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append, List.length_cons] at this ⊢
    rw [show st.length + 1 + 1 = 1 + (st.length + 1) by ring]
    exact this

lemma R2_loop (s : ∀ k, List (M.tm.Γ k)) (ta : List Bool) : ∀ qs tb : List Bool,
    Reach M O G (mk M (.inr .R2) (v1, none) (pack M s qs ta tb))
      (mk M (.inr .R3) (v1, none) (pack M s [] ta (qs.reverse ++ tb))) (qs.length + 1) := by
  intro qs
  induction qs with
  | nil =>
    intro tb
    apply Reach.lab M O (.inr .R2) (by simp)
    simp only [prog, TM2.stepAux, pack, List.head?_nil, List.tail_nil, upd_qs]
    rfl
  | cons a qs ih =>
    intro tb
    have h1 : Reach M O G (mk M (.inr .R2) (v1, none) (pack M s (a :: qs) ta tb))
        (mk M (.inr .R2) (v1, none) (pack M s qs ta (a :: tb))) 1 := by
      apply Reach.lab M O (.inr .R2) (by simp)
      simp only [prog, TM2.stepAux, pack, List.head?_cons, List.tail_cons, upd_qs, upd_tb, Option.getD_some]
      rfl
    have := Reach.trans M O h1 (ih (a :: tb))
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append, List.length_cons] at this ⊢
    rw [show qs.length + 1 + 1 = 1 + (qs.length + 1) by ring]
    exact this

lemma R3_loop (qs ta : List Bool) : ∀ tb w : List Bool,
    Reach M O G (mk M (.inr .R3) (v1, none) (pack M (I M w) qs ta tb))
      (mk M (.inr .R4) (v1, none) (pack M (I M (false :: (tb.reverse ++ w))) qs ta [])) (tb.length + 1) := by
  intro tb
  induction tb with
  | nil =>
    intro w
    apply Reach.lab M O (.inr .R3) (by simp)
    simp only [prog, TM2.stepAux, pack, List.head?_nil, List.tail_nil, upd_tb, upd_inl, I_k0]
    rw [show M.inputAlphabet.symm false :: List.map (⇑M.inputAlphabet.symm) w =
      (false :: w).map M.inputAlphabet.symm from rfl, I_upd]
    rfl
  | cons a tb ih =>
    intro w
    have h1 : Reach M O G (mk M (.inr .R3) (v1, none) (pack M (I M w) qs ta (a :: tb)))
        (mk M (.inr .R3) (v1, none) (pack M (I M (a :: w)) qs ta tb)) 1 := by
      apply Reach.lab M O (.inr .R3) (by simp)
      simp only [prog, TM2.stepAux, pack, List.head?_cons, List.tail_cons, upd_tb, upd_inl, I_k0,
        Option.getD_some]
      rw [show M.inputAlphabet.symm a :: List.map (⇑M.inputAlphabet.symm) w =
        (a :: w).map M.inputAlphabet.symm from rfl, I_upd]
      rfl
    have := Reach.trans M O h1 (ih (a :: w))
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append, List.length_cons] at this ⊢
    rw [show tb.length + 1 + 1 = 1 + (tb.length + 1) by ring]
    exact this

lemma R4_loop (qs tb : List Bool) : ∀ ta w : List Bool,
    Reach M O G (mk M (.inr .R4) (v1, none) (pack M (I M w) qs ta tb))
      (mk M (.inl M.tm.main) (v1, none)
        (pack M (I M (ta.reverse.flatMap (fun a => [true, a]) ++ w)) qs [] tb)) (ta.length + 1) := by
  intro ta
  induction ta with
  | nil =>
    intro w
    apply Reach.lab M O (.inr .R4) (by simp)
    simp only [prog, TM2.stepAux, pack, List.head?_nil, List.tail_nil, upd_ta]
    rfl
  | cons a ta ih =>
    intro w
    have h1 : Reach M O G (mk M (.inr .R4) (v1, none) (pack M (I M w) qs (a :: ta) tb))
        (mk M (.inr .R4) (v1, none) (pack M (I M (true :: a :: w)) qs ta tb)) 1 := by
      apply Reach.lab M O (.inr .R4) (by simp)
      simp only [prog, TM2.stepAux, pack, List.head?_cons, List.tail_cons, upd_ta, upd_inl, I_k0,
        Option.getD_some]
      rw [show M.inputAlphabet.symm a :: List.map (⇑M.inputAlphabet.symm) w =
        (a :: w).map M.inputAlphabet.symm from rfl, I_upd, I_k0,
        show M.inputAlphabet.symm true :: List.map (⇑M.inputAlphabet.symm) (a :: w) =
        (true :: a :: w).map M.inputAlphabet.symm from rfl, I_upd]
      rfl
    have := Reach.trans M O h1 (ih (true :: a :: w))
    simp only [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_assoc,
      List.cons_append, List.nil_append, List.length_cons, List.append_nil] at this ⊢
    rw [show ta.length + 1 + 1 = 1 + (ta.length + 1) by ring]
    exact this

end PackingShortDialog

set_option autoImplicit false

open Turing HMBinPacking Function

namespace PackingShortDialog

attribute [local instance] FinTM2.kDecidableEq FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

variable (M : Turing.TM2ComputableAux Bool Bool) (O : List Bool → List Bool) (G : List Bool → Prop)

def fr (x y : List Bool) : List Bool := x.flatMap (fun a => [true, a]) ++ false :: y

/-- configuration at the start of a round -/
abbrev roundCfg (σ : List Bool) : OC M :=
  mk M (.inl M.tm.main) (M.tm.initialState, none) (pack M (I M σ) [] [] [])

lemma initList_stk (σ : List Bool) : (initList M.tm (σ.map M.inputAlphabet.invFun)).stk = I M σ := by
  funext k
  by_cases h : k = M.tm.k₀
  · subst h; simp [initList, I]
  · simp [initList, I, h]

lemma haltList_stk (u : List Bool) : (haltList M.tm (u.map M.outputAlphabet.invFun)).stk = H M u := by
  funext k
  by_cases h : k = M.tm.k₁
  · subst h; simp [haltList, H]
  · simp [haltList, H, h]

lemma lift_init (σ : List Bool) :
    liftCfg M (initList M.tm (σ.map M.inputAlphabet.invFun)) [] [] [] = roundCfg M σ := by
  show (⟨loc M (some M.tm.main), (M.tm.initialState, none),
    pack M (initList M.tm (σ.map M.inputAlphabet.invFun)).stk [] [] []⟩ : OC M) = _
  rw [initList_stk]
  rfl

lemma lift_halt (u : List Bool) :
    liftCfg M (haltList M.tm (u.map M.outputAlphabet.invFun)) [] [] [] =
      mk M (.inr .mark) (M.tm.initialState, none) (pack M (H M u) [] [] []) := by
  show (⟨loc M none, (M.tm.initialState, none),
    pack M (haltList M.tm (u.map M.outputAlphabet.invFun)).stk [] [] []⟩ : OC M) = _
  rw [haltList_stk]
  rfl

lemma loop_halt_stk (out : List Bool) :
    (haltList (loopMachine M).tm (out.map (loopMachine M).outputAlphabet.symm)).stk =
      pack M (H M out) [] [] [] := by
  funext i
  rcases i with i | a
  · by_cases h : i = M.tm.k₁
    · subst h; simp [haltList, pack, H]
    · simp [haltList, pack, H, h]
  · cases a <;> simp [haltList, pack]

lemma loop_init_stk (inp : List Bool) :
    (initList (loopMachine M).tm (inp.map (loopMachine M).inputAlphabet.symm)).stk =
      pack M (I M inp) [] [] [] := by
  funext i
  rcases i with i | a
  · by_cases h : i = M.tm.k₀
    · subst h; simp [initList, pack, I]
    · simp [initList, pack, I, h]
  · cases a <;> simp [initList, pack]

theorem round (σ q st : List Bool) (n : ℕ)
    (hrun : (flip Option.bind M.tm.step)^[n] (some (initList M.tm (σ.map M.inputAlphabet.invFun))) =
      some (haltList M.tm ((false :: fr q st).map M.outputAlphabet.invFun)))
    (hG : G q) :
    Reach M O G (roundCfg M σ) (roundCfg M (fr st (O q)))
      ((n+1) + (2 * q.length + (1 + ((q.length + 1) + (1 + ((st.length + 1) + (((O q).length + 1) +
        (((O q).length + 1) + (st.length + 1))))))))) := by
  have h0 := sim M O G [] [] [] n _ _ hrun (Or.inl ⟨M.tm.main, rfl⟩)
  rw [lift_init, lift_halt] at h0
  have h0' := Reach.trans M O h0 (markMore M O G M.tm.initialState (fr q st))
  have h1 := U_loop M O G M.tm.initialState q (false :: st) [] [] []
  have h2 := U_one M O G M.tm.initialState st [] (q.reverse ++ []) []
  have h3 := V_loop M O G M.tm.initialState (H M st) [] (q.reverse ++ []) []
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h2 h3
  have h4 := ask_step M O G (H M st) q [] [] (M.tm.initialState, none) hG
  have h5 := R_loop M O G M.tm.initialState (O q) [] st []
  simp only [List.append_nil] at h1 h5
  rw [H_nil, ← I_nil] at h5
  have h6 := R2_loop M O G M.tm.initialState (I M []) st.reverse (O q) []
  have h7 := R3_loop M O G M.tm.initialState [] st.reverse ((O q).reverse ++ []) []
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h6 h7
  have h8 := R4_loop M O G M.tm.initialState [] [] st.reverse (false :: O q)
  simp only [List.reverse_reverse, List.length_reverse] at h8
  exact Reach.trans M O h0' (Reach.trans M O h1 (Reach.trans M O h2 (Reach.trans M O h3
    (Reach.trans M O h4 (Reach.trans M O h5 (Reach.trans M O h6 (Reach.trans M O h7 h8)))))))

theorem lastRound (σ out : List Bool) (n : ℕ)
    (hrun : (flip Option.bind M.tm.step)^[n] (some (initList M.tm (σ.map M.inputAlphabet.invFun))) =
      some (haltList M.tm ((true :: out).map M.outputAlphabet.invFun))) :
    Reach M O G (roundCfg M σ)
      (haltList (loopMachine M).tm (out.map (loopMachine M).outputAlphabet.symm)) (n + 1) := by
  have h0 := sim M O G [] [] [] n _ _ hrun (Or.inl ⟨M.tm.main, rfl⟩)
  rw [lift_init, lift_halt] at h0
  have h1 := markDone M O G M.tm.initialState out
  have hfin : (⟨none, (M.tm.initialState, none), pack M (H M out) [] [] []⟩ : OC M) =
      haltList (loopMachine M).tm (out.map (loopMachine M).outputAlphabet.symm) := by
    show (⟨none, (M.tm.initialState, none), pack M (H M out) [] [] []⟩ : OC M) =
      ⟨none, (M.tm.initialState, none),
        (haltList (loopMachine M).tm (out.map (loopMachine M).outputAlphabet.symm)).stk⟩
    rw [loop_halt_stk]
  rw [hfin] at h1
  exact Reach.trans M O h0 h1

lemma enter (inp : List Bool) : initList (loopMachine M).tm (inp.map (loopMachine M).inputAlphabet.symm) =
      mk M (.inr .start) (M.tm.initialState, none) (pack M (I M inp) [] [] []) := by
  show (⟨some (.inr .start), (M.tm.initialState, none),
      (initList (loopMachine M).tm (inp.map (loopMachine M).inputAlphabet.symm)).stk⟩ : OC M) = _
  rw [loop_init_stk]
lemma leave (out : List Bool) :
    (⟨none,(M.tm.initialState,none),pack M (H M out) [] [] []⟩ : OC M) =
      haltList (loopMachine M).tm (out.map (loopMachine M).outputAlphabet.symm) := by
  show (⟨none,(M.tm.initialState,none),pack M (H M out) [] [] []⟩ : OC M) =
    ⟨none,(M.tm.initialState,none),(haltList (loopMachine M).tm (out.map (loopMachine M).outputAlphabet.symm)).stk⟩
  rw [loop_halt_stk]
lemma pushInput (b : Bool) (w : List Bool) :
    update (I M w) M.tm.k₀ (M.inputAlphabet.symm b :: w.map M.inputAlphabet.symm) = I M (b::w) :=
  I_upd M w (b::w)
lemma pushOutput (b : Bool) (w : List Bool) :
    update (H M w) M.tm.k₁ (M.outputAlphabet.symm b :: w.map M.outputAlphabet.symm) = H M (b::w) :=
  H_upd M w (b::w)
theorem startStep (inp : List Bool) (hi : (∃ w,inp=true::w) ∨ ∃ w,inp=false::true::w) :
    Reach M O G (initList (loopMachine M).tm (inp.map (loopMachine M).inputAlphabet.symm))
      (roundCfg M (false :: inp)) 1 := by
  rw [enter]
  apply Reach.lab M O (.inr .start) (by simp)
  rcases hi with ⟨w,rfl⟩|⟨w,rfl⟩
  · simp [prog,tinyStart,normalStart,TM2.stepAux,pack,upd_inl,I_k0,pushInput,roundCfg,mk]
    exact congrArg (fun s=>mk M (.inl M.tm.main) (M.tm.initialState,none) (pack M s [] [] [])) (I_upd M (true::w) (false::true::w))
  · simp [prog,tinyStart,normalStart,TM2.stepAux,pack,upd_inl,I_k0,pushInput,roundCfg,mk,I_upd]
    exact congrArg (fun s=>mk M (.inl M.tm.main) (M.tm.initialState,none) (pack M s [] [] [])) (I_upd M (false::true::w) (false::false::true::w))
theorem tiny (O : List Bool→List Bool) : ORunsWithin (loopOM M) O [false,false] [true] 1 0 := by
  let G:=fun w : List Bool=>w.length≤0
  have r : Reach M O G (initList (loopMachine M).tm ([false,false].map (loopMachine M).inputAlphabet.symm))
      (haltList (loopMachine M).tm ([true].map (loopMachine M).outputAlphabet.symm)) 1 := by
    rw [enter,←leave]
    apply Reach.lab M O (.inr .start) (by simp)
    simp [prog,tinyStart,TM2.stepAux,pack,upd_inl,I_k0]
    rw [show update (I M [false,false]) M.tm.k₀ []=I M [] from I_upd M _ [],I_nil,←H_nil M,H_k1]
    exact congrArg (fun s => (⟨none,(M.tm.initialState,none),pack M s [] [] []⟩ : OC M)) (pushOutput M true [])
  exact ⟨1,le_rfl,r.1,r.2⟩

end PackingShortDialog

open Turing HMBinPacking Function PackingShortDialog

theorem PackingShortDialog.compile (M : Turing.TM2ComputableAux Bool Bool) :
    let frame := fun (x y : List Bool) => x.flatMap (fun b => [true,b]) ++ false::y
    ∃ OM : HMBinPacking.OracleMachine, (∀ O, HMBinPacking.ORunsWithin OM O [false,false] [true] 1 0) ∧
      ∀ (O : List Bool → List Bool) (inp out : List Bool) (R T Q S : ℕ)
        (σ q st : ℕ → List Bool), ((∃ w,inp=true::w) ∨ ∃ w,inp=false::true::w) → σ 0 = false::inp →
        (∀ i < R, HMBinPacking.OutputsWithin M (σ i) (false::frame (q i) (st i)) T ∧
          (q i).length ≤ Q ∧ (st i).length ≤ S ∧ (O (q i)).length ≤ S ∧
          σ (i+1) = frame (st i) (O (q i))) →
        HMBinPacking.OutputsWithin M (σ R) (true::out) T →
        HMBinPacking.ORunsWithin OM O inp out ((R+1)*(T+3*Q+4*S+12)+1) Q := by
  intro frame
  refine ⟨loopOM M,tiny M,?_⟩
  intro O inp out R T Q S σ q st hprefix hstart rounds last
  let G := fun w : List Bool=>w.length≤Q
  let B := T+3*Q+4*S+12
  have run (x y : List Bool) (h : OutputsWithin M x y T) :
      ∃ n ≤ T, (flip Option.bind M.tm.step)^[n] (some (initList M.tm (x.map M.inputAlphabet.invFun))) =
        some (haltList M.tm (y.map M.outputAlphabet.invFun)) := by
    obtain ⟨w⟩:=h; exact ⟨w.steps,w.steps_le_m,w.evals_in_steps⟩
  have roundsReach (i : ℕ) (hi : i≤R) : ∃ n ≤ i*B, Reach M O G (roundCfg M (σ 0)) (roundCfg M (σ i)) n := by
    induction i with
    | zero => exact ⟨0,by simp,Reach.refl M O G _⟩
    | succ i ih =>
      obtain ⟨nn,hN,hp⟩:= ih (by omega)
      obtain ⟨hw,hq,hs,ha,hnext⟩:=rounds i (by omega)
      obtain ⟨j,hj,hr⟩ := run _ _ hw
      have rr := round M O G (σ i) (q i) (st i) j hr hq
      change σ (i+1)=fr (st i) (O (q i)) at hnext
      rw [←hnext] at rr
      refine ⟨_,?_,Reach.trans M O hp rr⟩
      rw [show (i+1)*B=i*B+B by ring]; dsimp only [B] at *; omega
  obtain ⟨n,hn,hp⟩:=roundsReach R le_rfl
  obtain ⟨j,hj,hr⟩:=run _ _ last
  have finish:=lastRound M O G (σ R) out j hr
  have start:=startStep M O G inp hprefix
  rw [←hstart] at start
  have h:= Reach.trans M O start (Reach.trans M O hp finish)
  refine ⟨_,?_,h.1,h.2⟩
  change 1+(n+(j+1)) ≤ (R+1)*B+1
  rw [show (R+1)*B=R*B+B by ring]; dsimp only [B] at *; omega
end

section
open OAI.ThreeMachine.StackCompiler Matrix
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open EdgeSublinearMWIS.Main.GLS.EllipsoidCenter EdgeSublinearMWIS.Main.GLS.EllipsoidPrecision EdgeSublinearMWIS.Main.GLS.EllipsoidIteration

noncomputable section
namespace PackingPolarBits
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
abbrev W := List Bool
structure Fast {A B : Type} [Coding A] [Coding B] (f : A→B) where
  machine : Realizer f
  ok : PolyBound machine
def Fast.thenP {A B C : Type} [Coding A] [Coding B] [Coding C] {f : A→B} {g : B→C}
    (p : Fast f) (q : Fast g) : Fast (g ∘ f) := ⟨p.machine.comp q.machine,polynomial_comp p.ok q.ok⟩
def Fast.pairP {A B C : Type} [Coding A] [Coding B] [Coding C] {f : A→B} {g : A→C}
    (p : Fast f) (q : Fast g) : Fast (fun x=>(f x,g x)) := ⟨p.machine.pair q.machine,polynomial_pair p.ok q.ok⟩
def fstP {A B : Type} [Coding A] [Coding B] : Fast (Prod.fst : A×B→A) :=
  ⟨Realizer.fst,linear_polynomial linear_fst⟩
def sndP {A B : Type} [Coding A] [Coding B] : Fast (Prod.snd : A×B→B) :=
  ⟨Realizer.snd,linear_polynomial linear_snd⟩
def headU (w : W) := ((w.takeWhile id).length,w.drop ((w.takeWhile id).length+1))
def headUProgram : Fast headU := ⟨leadingRealizer.pair skipPrefixRealizer,polynomial_pair leading_polynomial skipPrefix_polynomial⟩

def idP {A : Type} [Coding A] : Fast (id : A→A) := ⟨Realizer.id,linear_polynomial linear_id⟩
def constP {A B : Type} [Coding A] [Coding B] (b : B) : Fast (fun _ : A=>b) :=
  ⟨Realizer.constant b,linear_polynomial (linear_constant b)⟩
def Fast.selectP {A B : Type} [Coding A] [Coding B] {f g : A→B} (p : Fast f) (q : Fast g) :
    Fast (fun x : Bool×A=>if x.1 then f x.2 else g x.2) :=
  ⟨p.machine.choose q.machine,polynomial_choose p.ok q.ok⟩
def Fast.extP {A B : Type} [Coding A] [Coding B] {f g : A→B} (p : Fast f) (h : ∀ a, f a=g a) :
    Fast g := ⟨p.machine.congr h,polynomial_congr p.machine h p.ok⟩
abbrev Rep {n : ℕ} (a : SignedVector) (q : Fin n→ℚ) := RepresentsVector a (rationalVector q)

def delta (p : SignedVector×SignedVector) : SignedVector := vectorSub p
def idx (L : SignedVector) := (findNonzero L).2
def mag (L : SignedVector) : SignedWords := (false,((L.drop (idx L)).headD signedZero).2)
def divideRows (x : SignedVector×SignedWords) := x.1.map (fun a=>canonicalDiv (a,x.2))
def normCut (a : SignedVector) := divideRows (a,mag a)
def magP : Fast mag := by
  let i : Fast idx := (⟨findNonzeroRealizer,findNonzero_polynomial⟩ : Fast findNonzero).thenP sndP
  let x := (idP.pairP i).thenP (⟨lookupList signedZero,lookupList_polynomial signedZero⟩ :
    Fast (fun s : SignedVector×ℕ=>(s.1.drop s.2).headD signedZero))
  exact (constP false).pairP (x.thenP sndP)
def normP : Fast normCut :=
  (idP.pairP magP).thenP ⟨mapEnvironment canonicalDivRealizer,polynomial_mapEnvironment canonicalDiv_polynomial⟩

theorem subRep {n : ℕ} {P Y : SignedVector} {p y : Fin n→ℚ} (hP : Rep P p) (hY : Rep Y y) :
    Rep (vectorSub (P,Y)) (p-y) := by
  have h:=represents_sub hP hY
  have e : rationalVector p - rationalVector y = rationalVector (p-y) := by ext i; simp [rationalVector]
  rwa [e] at h

theorem dotRep {n : ℕ} {C P : SignedVector} {c p : Fin n→ℚ} (hc : Rep C c) (hp : Rep P p) :
    0 < value (signedDot (C,P)).2.2 ∧ signedFractionValue (signedDot (C,P)) = c ⬝ᵥ p := by
  obtain ⟨a,rfl,ha,va⟩:=hc
  obtain ⟨b,rfl,hb,vb⟩:=hp
  have hh:=signedDot_ofFn a b ha hb
  refine ⟨hh.1,hh.2.trans ?_⟩
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg₂ (· * ·) (Rat.cast_injective (α:=ℝ) (va i)) (Rat.cast_injective (α:=ℝ) (vb i))

def signP : Fast rationalSign := by
  have h : PolyBound signRealizer := polynomial_comp
    (polynomial_pair (linear_polynomial linear_fst)
      (polynomial_comp (polynomial_comp (linear_polynomial (linear_comp linear_snd linear_fst)) trim_polynomial)
        (linear_polynomial nonempty_linear))) (linear_polynomial linear_and)
  exact ⟨_,h⟩
theorem signOK (a : SignedWords) (h : 0<value a.2.2) :
    rationalSign a=decide (signedFractionValue a<0) := by
  obtain ⟨b,N,D⟩:=a
  apply Bool.eq_iff_iff.mpr
  rw [rational_sign b N D h]
  simp [signedFractionValue,Rat.num_neg] <;> constructor
  · intro hneg; exact decide_eq_true hneg
  · intro hneg; exact of_decide_eq_true hneg

def firstIndex {n : ℕ} (q : Fin n→ℚ) :=
  (List.finRange n).find? (fun j=>decide (q j≠0))

theorem firstOK {n : ℕ} (L : SignedVector) (q : Fin n→ℚ) (h : Rep L q) :
    (nonzeroIndices L).head? = (firstIndex q).map Fin.val := by
  have hl : L.length=n := by obtain ⟨a,rfl,_,_⟩ := h; simp
  have test (i : Fin n) : nonzeroCoordinate (i.val,L) = decide (q i≠0) := by
    have hv:=represents_lookup L (rationalVector q) h i signedZero
    have hw : signedFractionValue ((L.drop i.val).headD signedZero)=q i := Rat.cast_injective (α:=ℝ) hv.2
    apply Bool.eq_iff_iff.mpr
    simpa only [nonzeroCoordinate,wordNonzero_correct _ hv.1,hw,decide_eq_true_eq]
  have eqr : (List.finRange n).map Fin.val=List.range n := by
    apply List.ext_getElem <;> simp
  simp only [nonzeroIndices,hl,← eqr,List.filter_map,firstIndex,←List.head?_filter]
  have hp : (fun x : Fin n => nonzeroCoordinate (x.val,L))=(fun x=>decide (q x≠0)) := funext test
  simp [Function.comp_def,hp]
theorem normOK {n : ℕ} (L : SignedVector) (q : Fin n→ℚ) (h : Rep L q) (i : Fin n)
    (hi : firstIndex q = some i) :
    Rep (normCut L) (fun j=>q j/|q i|) := by
  have a := firstOK L q h
  rw [hi] at a
  have he : idx L = i.val := by simp [idx,findNonzero,List.headD_eq_head?_getD,a]
  have raw := represents_lookup L (rationalVector q) h i signedZero
  let z := (L.drop i.val).headD signedZero
  have hz : signedFractionValue z=q i := Rat.cast_injective (α:=ℝ) raw.2
  have nz : q i≠0 := by simpa [firstIndex] using List.find?_some hi
  have hn := signed_num_positive_of_nonzero z (by rwa [hz])
  have vm : signedFractionValue (mag L)=|q i| := by
    rw [←hz,←fractionValue_abs]
    simp [mag,he,z,signedFractionValue,signedValue,fractionValue]
  have hm : 0<value (mag L).2.1 := by simpa only [mag,he,z] using hn
  obtain ⟨a,ha,hD,hv⟩:=h
  refine ⟨fun j=>canonicalDiv (a j,mag L),?_,fun j=>canonicalDiv_denpos _ _ (hD j) hm,?_⟩
  · simp [normCut,divideRows,ha,List.map_ofFn,Function.comp_def]
  · intro j
    have hv' : signedFractionValue (a j)=q j := Rat.cast_injective (α:=ℝ) (hv j)
    change ((signedFractionValue _ : ℚ):ℝ)=((q j/|q i|:ℚ):ℝ)
    rw [canonicalDiv_value _ _ (hD j) hm,hv',vm]

end PackingPolarBits
end
end

section
open OAI.ThreeMachine.StackCompiler Matrix
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open EdgeSublinearMWIS.Main.GLS.EllipsoidCenter EdgeSublinearMWIS.Main.GLS.EllipsoidPrecision EdgeSublinearMWIS.Main.GLS.EllipsoidIteration
noncomputable section
namespace PackingPolarBits
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000
def un (k : ℕ) := List.replicate k true++[false]
lemma unaryReads (n : ℕ) (w : W) : headU (un n++w)=(n,w) := by
  have ht : ∀ k, ((List.replicate k true ++ false::w).takeWhile id) = List.replicate k true := by
    intro k; induction k with
    | zero => simp
    | succ k ih => simp [List.replicate_succ,ih]
  simp [headU,un,List.append_assoc,ht,List.drop_append]
lemma bitsEq (n : ℕ) : natBits n = n.bits := by
  have h : (fun b : Bool => (cond b (1:ℕ) 0 == 1)) = id := by funext b; cases b <;> rfl
  simp [natBits,Nat.digits_two_eq_bits,List.map_map,Function.comp_def,h]
lemma ratEq (x : ℚ) : EdgeSublinearMWIS.Main.encodeRat x = ExponomialAssortment.FPTAS.encodeRat x := by
  simp [EdgeSublinearMWIS.Main.encodeRat,EdgeSublinearMWIS.Main.encodeInt,EdgeSublinearMWIS.Main.encodeNat,
    ExponomialAssortment.FPTAS.encodeRat,ExponomialAssortment.FPTAS.encodeInt,ExponomialAssortment.FPTAS.encodeNat,bitsEq]
lemma vecEq {n : ℕ} (z : Fin n→ℚ) : vectorBits z = HMBinPacking.encVec z := by
  simp [vectorBits,HMBinPacking.encVec,ratEq]
def matWire {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) := (List.ofFn (fun i=>HMBinPacking.encVec (A i))).flatten
def wordsMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) := List.ofFn (fun i=>rationalWords (A i))
lemma matrixRep {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : RepresentsMatrix (wordsMat A) A :=
  ⟨_,rfl,fun i=>rationalWords_rep (A i)⟩
lemma readsVec {n : ℕ} (z : Fin n→ℚ) (tail : W) :
    readMany n (HMBinPacking.encVec z++tail)=(rationalWords z,tail) := by
  have h:=readMany_codes (List.ofFn (fun i=>rationalCode (z i))) tail
  simpa [rationalVectorCode_bits,vecEq,rationalWords,Function.comp_def] using h
lemma readsMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (tail : W) :
    readMatrixRows (n,matWire A++tail)=(wordsMat A,tail) := by
  let rows := List.ofFn (fun i : Fin n=>List.ofFn (fun j : Fin n=>rationalCode (A i j)))
  have hl : ∀ r∈rows,r.length=n := by simp [rows]
  have h:=readMatrixStep_codes n rows hl tail []
  have eqw : rows.flatMap (fun r=>r.flatMap RationalCode.bits)=matWire A := by
    simp [rows,List.flatMap_def,List.map_ofFn,Function.comp_def,matWire,←vecEq,vectorBits,rationalCode_bits]
  have eqr : rows.map (List.map codeWords) = wordsMat A := by simp [rows,wordsMat,rationalWords,Function.comp_def]
  rw [eqw,eqr,show rows.length=n by simp [rows]] at h
  simp [readMatrixRows,h]
lemma matOutput {n : ℕ} (bs : SignedMatrix) (A : Matrix (Fin n) (Fin n) ℚ)
    (h : RepresentsMatrix bs A) : bs.flatMap serializeRow=matWire A := by
  obtain ⟨rows,rfl,hr⟩:=h
  simp only [List.flatMap_def,List.map_ofFn,Function.comp_def,matWire]
  congr 1; congr 1; funext i
  exact (serializeRationalVector_rep _ _ (hr i)).trans (vecEq _)

def Fast.join {A : Type} [Coding A] {f g : A→W} (p : Fast f) (q : Fast g) :
    Fast (fun x=>f x++g x) := (p.pairP q).thenP ⟨appendBits,appendBits_polynomial⟩
def Fast.pushBit {A : Type} [Coding A] {f : A→W} (p : Fast f) (b : Bool) : Fast (fun x=>b::f x) :=
  ((constP b).pairP p).thenP ⟨Realizer.cons,linear_polynomial linear_cons⟩
def unaryP : Fast un := ((⟨replicateTrue,replicateTrue_polynomial⟩ : Fast (fun k=>List.replicate k true)).join
  (constP [false]))
def quote (x : W) := x.flatMap (fun b=>[true,b])++[false]
def quoteP : Fast quote := by
  let one : Fast (fun b : Bool=>[true,b]) :=
    ((idP.pairP (constP ([]:W))).thenP (⟨Realizer.cons,linear_polynomial linear_cons⟩ : Fast (fun s : Bool×W=>s.1::s.2))).pushBit true
  let mapped : Fast (fun q : W=>q.map (fun b=>[true,b])) := ⟨mapList one.machine,polynomial_mapList one.ok⟩
  exact ((mapped.thenP ⟨flattenList,flattenList_polynomial⟩).join (constP [false])).extP
    (by intro x; simp [quote,List.flatMap_def,Function.comp_def])
def vecW : Fast serializeRow := ⟨serializeRowRealizer,serializeRow_polynomial⟩
def matW : Fast (fun s : SignedMatrix=>s.flatMap serializeRow) := ⟨serializePayloadRealizer,serializePayload_polynomial⟩
abbrev State := (ℕ×(ℕ×ℕ))×(SignedVector×(SignedMatrix×SignedVector))
abbrev StepIn := State×SignedVector
def packet (s : State) : W := un s.1.1 ++ un s.1.2.1 ++ un s.1.2.2 ++
  serializeRow s.2.1 ++ s.2.2.1.flatMap serializeRow ++ serializeRow s.2.2.2
def packetP : Fast packet := by
  let n : Fast (fun s : State=>un s.1.1) := (fstP.thenP fstP).thenP unaryP
  let k : Fast (fun s : State=>un s.1.2.1) := ((fstP.thenP sndP).thenP fstP).thenP unaryP
  let r : Fast (fun s : State=>un s.1.2.2) := ((fstP.thenP sndP).thenP sndP).thenP unaryP
  let y : Fast (fun s : State=>serializeRow s.2.1) := (sndP.thenP fstP).thenP vecW
  let a : Fast (fun s : State=>s.2.2.1.flatMap serializeRow) := ((sndP.thenP sndP).thenP fstP).thenP matW
  let u : Fast (fun s : State=>serializeRow s.2.2.2) := ((sndP.thenP sndP).thenP sndP).thenP vecW
  exact ((((n.join k).join r).join y).join a).join u
def askState (s : State) := false::(quote (serializeRow s.2.2.2)++packet s)
def askP : Fast askState := by
  let u : Fast (fun s : State=>serializeRow s.2.2.2) := ((sndP.thenP sndP).thenP sndP).thenP vecW
  exact ((u.thenP quoteP).join packetP).pushBit false

def nP : Fast (fun x : StepIn=>x.1.1.1) := (fstP.thenP fstP).thenP fstP
def kP : Fast (fun x : StepIn=>x.1.1.2.1) := ((fstP.thenP fstP).thenP sndP).thenP fstP
def rP : Fast (fun x : StepIn=>x.1.1.2.2) := ((fstP.thenP fstP).thenP sndP).thenP sndP
def yP : Fast (fun x : StepIn=>x.1.2.1) := (fstP.thenP sndP).thenP fstP
def aP : Fast (fun x : StepIn=>x.1.2.2.1) := ((fstP.thenP sndP).thenP sndP).thenP fstP
def cP : Fast (fun x : StepIn=>x.1.2.2.2) := ((fstP.thenP sndP).thenP sndP).thenP sndP
def pP : Fast (fun x : StepIn=>x.2) := sndP

def diff (x : StepIn) := vectorSub (x.2,x.1.2.1)
def diffP : Fast diff := (pP.pairP yP).thenP ⟨vectorSubRealizer,vectorSub_polynomial⟩
def optval (x : StepIn) := signedDot (x.1.2.2.2,x.2)
def optP : Fast optval := (cP.pairP pP).thenP ⟨signedDotRealizer,signedDot_polynomial⟩
def violates (x : StepIn) := rationalSign (signedDot (x.1.2.2.2,diff x))
def badP : Fast violates := ((cP.pairP diffP).thenP (⟨signedDotRealizer,signedDot_polynomial⟩ : Fast signedDot)).thenP signP
def cutWord (x : StepIn) := true::false::(serializeRow x.1.2.2.2 ++ rationalBits (optval x))
def cutP : Fast cutWord := ((((cP.thenP vecW).join (optP.thenP ⟨rationalBitsRealizer,rationalBits_polynomial⟩)).pushBit false).pushBit true)
def updateInput (x : StepIn) : EllipsoidUpdateInput :=
  ((x.1.1.1,x.1.1.2.1),(x.1.2.2.1,(normCut (diff x),x.1.2.2.2)))
def dataP : Fast updateInput :=
  (nP.pairP kP).pairP (aP.pairP ((diffP.thenP normP).pairP cP))
def nextState (x : StepIn) : State :=
  ((x.1.1.1,(x.1.1.2.1+1,x.1.1.2.2.pred)),(x.1.2.1,canonicalEllipsoidUpdate (updateInput x)))
def nextP : Fast nextState :=
  (nP.pairP ((kP.thenP ⟨Realizer.succ,linear_polynomial succ_linear⟩).pairP
    (rP.thenP ⟨Realizer.pred,linear_polynomial natPred_linear⟩))).pairP
    (yP.pairP (dataP.thenP ⟨canonicalEllipsoidUpdateRealizer,RationalEllipsoid.canonical_update_realizer.1⟩))
def more (x : StepIn) := (findNonzero (diff x)).1 && (un x.1.1.2.2).headD false
def moreP : Fast more := by
  let nz := (diffP.thenP (⟨_,findNonzero_polynomial⟩ : Fast findNonzero)).thenP fstP
  let rem := (rP.thenP unaryP).thenP (⟨BinaryAdder.headBit,linear_polynomial BinaryAdder.headBit_linear⟩ : Fast (fun L : W=>L.headD false))
  exact (nz.pairP rem).thenP ⟨Realizer.and,linear_polynomial linear_and⟩
def step (x : StepIn) := if violates x then cutWord x else if more x then askState (nextState x) else [true,true]
def stepP : Fast step := by
  let cont : Fast (fun x : StepIn=>if more x then askState (nextState x) else [true,true]) :=
    (moreP.pairP idP).thenP ((nextP.thenP askP).selectP (constP [true,true]))
  exact (badP.pairP idP).thenP (cutP.selectP cont)


end PackingPolarBits
end
end

section
open OAI.ThreeMachine.StackCompiler Matrix
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open EdgeSublinearMWIS.Main.GLS.EllipsoidCenter EdgeSublinearMWIS.Main.GLS.EllipsoidPrecision EdgeSublinearMWIS.Main.GLS.EllipsoidIteration
noncomputable section
namespace PackingPolarBits
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

def cutVector {n : ℕ} (p y : Fin n→ℚ) : Fin n→ℚ := match firstIndex (p-y) with
  | none=>fun j=>if j.val=0 then 1 else 0
  | some i=>fun j=>(p j-y j)/|p i-y i|

def wire {n : ℕ} (k r : ℕ) (y : Fin n→ℚ) (A : Matrix (Fin n) (Fin n) ℚ) (u : Fin n→ℚ) : W :=
  un n++un k++un r++HMBinPacking.encVec y++matWire A++HMBinPacking.encVec u

theorem packetRep {n : ℕ} (k r : ℕ) {ys : SignedVector} {as : SignedMatrix} {cs : SignedVector}
    (y : Fin n→ℚ) (A : Matrix (Fin n) (Fin n) ℚ) (c : Fin n→ℚ)
    (hy : Rep ys y) (ha : RepresentsMatrix as A) (hc : Rep cs c) :
    packet ((n,(k,r)),(ys,(as,cs)))=wire k r y A c := by
  simp only [packet,wire,matOutput _ _ ha,(serializeRationalVector_rep _ _ hy).trans (vecEq _),
    (serializeRationalVector_rep _ _ hc).trans (vecEq _)]

theorem askRep {n : ℕ} (k r : ℕ) {ys : SignedVector} {as : SignedMatrix} {cs : SignedVector}
    (y : Fin n→ℚ) (A : Matrix (Fin n) (Fin n) ℚ) (c : Fin n→ℚ)
    (hy : Rep ys y) (ha : RepresentsMatrix as A) (hc : Rep cs c) :
    askState ((n,(k,r)),(ys,(as,cs)))=false::(quote (HMBinPacking.encVec c)++wire k r y A c) := by
  dsimp only [askState,Prod.snd]; rw [(serializeRationalVector_rep _ _ hc).trans (vecEq _),packetRep k r y A c hy ha hc]

theorem cutAgrees {n : ℕ} (p y : Fin n→ℚ) : cutVector p y =
    (match (List.finRange n).find? (fun i=>decide (p i≠y i)) with
     | none=>fun j=>if (j:Fin n).val=0 then (1:ℚ) else 0
     | some i=>fun j=>(p j-y j)/|p i-y i|) := by
  simp [cutVector,firstIndex,Pi.sub_apply,sub_ne_zero]

theorem cutRep {n : ℕ} (p y : Fin n→ℚ) (a : SignedVector)
    (ha : Rep a (p-y)) (hne : p≠y) : Rep (normCut a) (cutVector p y) := by
  cases hh : firstIndex (p-y) with
  | none =>
    have hw := (List.find?_eq_none.mp hh)
    apply False.elim (hne ?_)
    ext i
    have z := hw i (List.mem_finRange i)
    exact sub_eq_zero.mp (by simpa using z)
  | some i =>
    simpa [cutVector,hh] using normOK a (p-y) ha i hh

def mathematicalStep {n : ℕ} (k r : ℕ) (y : Fin n→ℚ) (A : Matrix (Fin n) (Fin n) ℚ)
    (c p : Fin n→ℚ) : W :=
  let a := cutVector p y
  let g := gridDenominator (2*k+2) (2*n+4) n
  if c ⬝ᵥ p < c ⬝ᵥ y then true::false::(HMBinPacking.encVec c ++ ExponomialAssortment.FPTAS.encodeRat (c ⬝ᵥ p))
  else if p≠y ∧ 0<r then
    let B := roundedStepShape n A a g (stepAccuracy n)
    let u := roundedCenter n A a c g
    false::(quote (HMBinPacking.encVec u) ++ wire (k+1) r.pred y B u)
  else [true,true]

theorem stepOK {n : ℕ} (hn : 2≤n) (k r : ℕ) (y : Fin n→ℚ) (A : Matrix (Fin n) (Fin n) ℚ)
    (c p : Fin n→ℚ) (Y C P : SignedVector) (B : SignedMatrix)
    (hy : Rep Y y) (hc : Rep C c) (hp : Rep P p) (hB : RepresentsMatrix B A)
    (hq : p≠y → 0< cutVector p y ⬝ᵥ (A *ᵥ cutVector p y)) :
    step (((n,(k,r)),(Y,(B,C))),P) = mathematicalStep k r y A c p := by
  let x : StepIn := (((n,(k,r)),(Y,(B,C))),P)
  have hd : Rep (diff x) (p-y) := subRep hp hy
  have hz := dotRep hc hd
  have hv : violates x = decide (c ⬝ᵥ p < c ⬝ᵥ y) := by
    rw [violates,signOK _ hz.1]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,hz.2,dotProduct_sub,sub_neg]
  have hm : more x = decide (p≠y ∧ 0<r) := by
    have he : (un r).headD false = decide (0<r) := by cases r <;> simp [un,List.replicate_succ]
    apply Bool.eq_iff_iff.mpr
    change ((findNonzero (diff x)).1 && (un r).headD false) = true ↔ _
    rw [he]; simp only [Bool.and_eq_true,findNonzero_true_iff _ _ hd,decide_eq_true_eq,sub_ne_zero]
  change step x=_
  by_cases hout : c ⬝ᵥ p < c ⬝ᵥ y
  · simp only [step,hv,decide_eq_true hout,if_true,mathematicalStep,hout]
    have h := dotRep hc hp
    have rat : rationalBits (optval x)=ExponomialAssortment.FPTAS.encodeRat (c ⬝ᵥ p) := by
      have hr (s : SignedWords) (hs : 0<value s.2.2) : rationalBits s = ExponomialAssortment.FPTAS.encodeRat (signedFractionValue s) := by
        obtain ⟨b,N,D⟩:=s
        exact (rationalBits_correct b N D hs).trans (ratEq _)
      exact (hr _ h.1).trans (congrArg _ h.2)
    change true::false::(serializeRow C++rationalBits (optval x))=_
    rw [(serializeRationalVector_rep _ _ hc).trans (vecEq _),rat]
  · by_cases hmore : p≠y ∧ 0<r
    · have hu := cutRep p y (diff x) hd hmore.1
      obtain ⟨Ma,Mc,_⟩ := RationalEllipsoid.canonical_update_realizer.2 hn k B A hB (normCut (diff x)) C
        (cutVector p y) c hu hc (hq hmore.1)
      simp [step,hv,hm,mathematicalStep,hout,hmore.1,hmore.2]
      exact askRep (k+1) r.pred y _ _ hy Ma Mc
    · simp [step,hv,hm,hout,hmore,mathematicalStep]


end PackingPolarBits
end
end

section
open OAI.ThreeMachine.StackCompiler Matrix
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open EdgeSublinearMWIS.Main.GLS.EllipsoidCenter EdgeSublinearMWIS.Main.GLS.EllipsoidPrecision EdgeSublinearMWIS.Main.GLS.EllipsoidIteration
noncomputable section
namespace PackingPolarBits
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

abbrev encR := ExponomialAssortment.FPTAS.encodeRat
def getFlag : Fast (fun L : W => L.headD false) := ⟨BinaryAdder.headBit,linear_polynomial BinaryAdder.headBit_linear⟩
def tailP : Fast (fun L : W=> L.tail) := ⟨BinaryAdder.tailBits,linear_polynomial BinaryAdder.tailBits_linear⟩
def positiveN : Fast (fun n=> (un n).headD false) := unaryP.thenP getFlag
def bigN (n : ℕ) := (un n).tail.headD false
def bigP : Fast bigN := (unaryP.thenP tailP).thenP getFlag
theorem bigFlag {n : ℕ} (hn : 2≤n) : bigN n=true := by
  obtain ⟨j,rfl⟩ : ∃ j,n=j+2 := ⟨n-2,by omega⟩
  simp [bigN,un,List.replicate_succ]

def lineContext (second : Bool) (y : W) := false::second::y
def lineAsk (α : ℚ) (second : Bool) (y : W) :=
  false::(quote (encR α) ++ lineContext second y)
def lineCut (α : ℚ) (w : W) := true::false::(encR α++w)
def lineStart (s : ℕ×(ℕ×W)) := if (un s.1).headD false then lineAsk 1 false s.2.2 else [true,true]
def lineAskP (q : ℚ) (b : Bool) : Fast (lineAsk q b) :=
  ((constP (quote (encR q))).join ((idP.pushBit b).pushBit false)).pushBit false
def lineStartP : Fast lineStart := by
  let r : Fast (fun s : ℕ×(ℕ×W)=>lineAsk 1 false s.2.2) := (sndP.thenP sndP).thenP (lineAskP 1 false)
  exact ((fstP.thenP positiveN).pairP idP).thenP (r.selectP (constP [true,true]))
def firstRat (w : W) := (readRational w).1
def readRatP : Fast firstRat := (⟨readRationalRealizer,readRational_polynomial⟩ : Fast readRational).thenP fstP
def rawLess (x : SignedWords×SignedWords) := rationalSign (canonicalSub x)
def ltP : Fast rawLess := (⟨canonicalSubRealizer,canonicalSub_polynomial⟩ : Fast canonicalSub).thenP signP
def lineResponse (s : W×W) :=
  let y := s.1.tail.tail
  let z := s.2
  if s.1.tail.headD false then
    if rawLess (firstRat y,firstRat z) then lineCut (-1) (rationalBits (signedFractionNeg (firstRat z))) else [true,true]
  else if rawLess (firstRat z,firstRat y) then lineCut 1 z else lineAsk (-1) true y
def lineCutP (u : ℚ) : Fast (lineCut u) := (((constP (encR u)).join idP).pushBit false).pushBit true
def lineRespP : Fast lineResponse := by
  let y : Fast (fun s : W×W=>s.1.tail.tail) := (fstP.thenP tailP).thenP tailP
  let p : Fast (Prod.snd : W×W→W) := sndP
  let yr := y.thenP readRatP
  let pr := p.thenP readRatP
  let lt1 := (pr.pairP yr).thenP ltP
  let lt2 := (yr.pairP pr).thenP ltP
  let neg := (pr.thenP (⟨_,signedFractionNeg_polynomial⟩ : Fast signedFractionNeg)).thenP (⟨_,rationalBits_polynomial⟩ : Fast rationalBits)
  let lo := (lt2.pairP idP).thenP ((neg.thenP (lineCutP (-1))).selectP (constP [true,true]))
  let hi := (lt1.pairP idP).thenP ((p.thenP (lineCutP 1)).selectP (y.thenP (lineAskP (-1) true)))
  let flag : Fast (fun s : W×W=>s.1.tail.headD false) := (fstP.thenP tailP).thenP getFlag
  exact (flag.pairP idP).thenP (lo.selectP hi)

theorem ratRead (x : ℚ) : firstRat (encR x)=codeWords (rationalCode x) := by
  have h:=readRational_code (rationalCode x) []
  simpa [firstRat,rationalCode_bits,ratEq,codeWords] using congrArg Prod.fst h
theorem wordOK (x : ℚ) : 0<value (firstRat (encR x)).2.2 ∧ signedFractionValue (firstRat (encR x))=x := by
  rw [ratRead]; refine ⟨?_,(signedFractionValue_code _).trans (rationalCode_value _)⟩
  change 0 < value (natBits x.den);rw [value_natBits];exact x.den_pos
theorem ltOK (x y : ℚ) : rawLess (firstRat (encR x),firstRat (encR y))=decide (x<y) := by
  have hx:=wordOK x;have hy:=wordOK y
  rw [rawLess,signOK _ (canonicalSub_denpos _ _ hx.1 hy.1)]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,canonicalSub_value _ _ hx.1 hy.1,hx.2,hy.2,sub_neg]
theorem negOK (x : ℚ) : rationalBits (signedFractionNeg (firstRat (encR x)))=encR (-x) := by
  let w:=signedFractionNeg (firstRat (encR x))
  have h : 0<value w.2.2 := (wordOK x).1
  have hz : signedFractionValue w= -x := (signedFractionNeg_value _).trans (congrArg Neg.neg (wordOK x).2)
  have corr (s : SignedWords) (hd : 0<value s.2.2) : rationalBits s=encR (signedFractionValue s) := by
    obtain ⟨b,N,D⟩:=s;exact (rationalBits_correct b N D hd).trans (ratEq _)
  exact (corr w h).trans (congrArg encR hz)
theorem lineHi (y z : ℚ) : lineResponse (lineContext false (encR y),encR z) =
    (if z<y then lineCut 1 (encR z) else lineAsk (-1) true (encR y)) := by
  simp [lineResponse,lineContext,ltOK]
theorem lineLo (y z : ℚ) : lineResponse (lineContext true (encR y),encR z) =
    (if y<z then lineCut (-1) (encR (-z)) else [true,true]) := by
  simp [lineResponse,lineContext,ltOK,negOK]

end PackingPolarBits
end
end

section
open OAI.ThreeMachine.StackCompiler Matrix
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open EdgeSublinearMWIS.Main.GLS.EllipsoidCenter EdgeSublinearMWIS.Main.GLS.EllipsoidPrecision EdgeSublinearMWIS.Main.GLS.EllipsoidIteration
noncomputable section
namespace PackingPolarBits
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

def parsePacket (w : W) : State :=
  let n:=headU w
  let k:=headU n.2
  let r:=headU k.2
  let y:=readMany n.1 r.2
  let a:=readMatrixRows (n.1,y.2)
  let c:=readMany n.1 a.2
  ((n.1,(k.1,r.1)),(y.1,(a.1,c.1)))
def packetReader : Fast parsePacket := by
  let n := headUProgram.thenP fstP
  let k := (headUProgram.thenP sndP).thenP headUProgram
  let r := (k.thenP sndP).thenP headUProgram
  let y := (n.pairP (r.thenP sndP)).thenP (⟨readManyRealizer,readMany_polynomial⟩ :
    Fast (fun s : ℕ×W=>readMany s.1 s.2))
  let a := (n.pairP (y.thenP sndP)).thenP (⟨readMatrixRowsRealizer,readMatrixRows_polynomial⟩ : Fast readMatrixRows)
  let c := (n.pairP (a.thenP sndP)).thenP (⟨readManyRealizer,readMany_polynomial⟩ : Fast (fun s : ℕ×W=>readMany s.1 s.2))
  exact (n.pairP ((k.thenP fstP).pairP (r.thenP fstP))).pairP ((y.thenP fstP).pairP ((a.thenP fstP).pairP (c.thenP fstP)))
def readAnswer (w : W×W) : StepIn :=
  let s:=parsePacket w.1
  (s,(readMany s.1.1 w.2).1)
def answerReader : Fast readAnswer := by
  let s : Fast (fun z : W×W=>parsePacket z.1) := fstP.thenP packetReader
  let n := (s.thenP fstP).thenP fstP
  let p := ((n.pairP sndP).thenP (⟨readManyRealizer,readMany_polynomial⟩ : Fast (fun s : ℕ×W=>readMany s.1 s.2))).thenP fstP
  exact s.pairP p

def Fast.plus {A : Type} [Coding A] {f g : A→ℕ} (p : Fast f) (q : Fast g) :
    Fast (fun x=>f x+g x) := (p.pairP q).thenP ⟨Realizer.add,BinaryGcd.nat_add_polynomial⟩
theorem natProductBound : PolyBound naturalProductRealizer := by
  unfold naturalProductRealizer
  apply polynomial_congr
  exact polynomial_comp (polynomial_comp (polynomial_comp
    (polynomial_pair (linear_polynomial linear_fst) (polynomial_comp (linear_polynomial linear_snd) replicateTrue_polynomial))
    replicateList_polynomial) flattenList_polynomial) listLength_polynomial
def Fast.times {A : Type} [Coding A] {f g : A→ℕ} (p : Fast f) (q : Fast g) :
    Fast (fun x=>f x*g x) := (p.pairP q).thenP ⟨naturalProductRealizer,natProductBound⟩

abbrev Header := ℕ×(ℕ×W)
def rounds (n v l : ℕ) :=
  let k:=(n+1)*(n+1)+1+2*v*(n+1)
  let B:=6*(k+2*l+v+n+4)
  4*(n+1)*(B*n+1)
def quotaP : Fast (fun h : Header=>rounds h.1 h.2.1 h.2.2.length) := by
  let n : Fast (fun h : Header=>h.1) := fstP
  let v : Fast (fun h : Header=>h.2.1) := sndP.thenP fstP
  let l : Fast (fun h : Header=>h.2.2.length) := (sndP.thenP sndP).thenP ⟨listLength,listLength_polynomial⟩
  let u := n.plus (constP 1)
  let k := ((u.times u).plus (constP 1)).plus (((constP 2).times v).times u)
  let B := (constP 6).times ((((k.plus ((constP 2).times l)).plus v).plus n).plus (constP 4))
  exact ((constP 4).times u).times ((B.times n).plus (constP 1))

def initial (h : Header) : State :=
  ((h.1,(0,(rounds h.1 h.2.1 h.2.2.length).pred)),((readMany h.1 h.2.2).1,(phaseInitial h.1).2))
def initialP : Fast initial := by
  let n : Fast (fun h : Header=>h.1) := fstP
  let r := quotaP.thenP (⟨Realizer.pred,linear_polynomial natPred_linear⟩ : Fast Nat.pred)
  let y := ((n.pairP (sndP.thenP sndP)).thenP (⟨readManyRealizer,readMany_polynomial⟩ : Fast (fun s : ℕ×W=>readMany s.1 s.2))).thenP fstP
  let ac := (n.thenP (⟨phaseInitialRealizer,phaseInitial_polynomial⟩ : Fast phaseInitial)).thenP sndP
  exact (n.pairP ((constP 0).pairP r)).pairP (y.pairP ac)
def twoFields (w : W) := oracleCountHeader (readUnboundedNatural w)
def headerReader : Realizer twoFields := readUnboundedNaturalRealizer.comp oracleCountHeaderRealizer
def headerCost (w : W) := value (readWord w).1+value (readWord (readUnboundedNatural w).2).1
theorem countHeaderBound : Expanded oracleCountHeaderRealizer (fun s : ℕ×W => value (readWord s.2).1) := by
  exact expanded_pair (polynomial_expanded (linear_polynomial linear_fst) _) (polynomial_comp_expanded (linear_polynomial linear_snd) readUnboundedNatural_expanded)
theorem headerBound : Expanded headerReader headerCost :=
  expanded_comp_expanded readUnboundedNatural_expanded countHeaderBound

def available (w : W×W) := if w.1.isEmpty then w.2 else []
def flagP : Fast (fun w : W×W=>w.1.isEmpty) := by
  let h : Fast (fun w : W=> !w.isEmpty) := ⟨nonemptyBits,linear_polynomial nonempty_linear⟩
  exact ((fstP.thenP h).thenP (⟨Realizer.not,linear_polynomial linear_not⟩ : Fast Bool.not)).extP (by simp)
def availableP : Fast available := (flagP.pairP idP).thenP (sndP.selectP (constP []))
def args (w : W) := let z:=readWord w; (z,twoFields (available z))
def magnitude (w : W) := headerCost (available (readWord w))
def argsReader : Realizer args := readWordRealizer.pair ((readWordRealizer.comp availableP.machine).comp headerReader)
theorem argsBound : Expanded argsReader magnitude := by
  apply expanded_pair (polynomial_expanded readWord_polynomial _)
  exact polynomial_comp_expanded (polynomial_comp readWord_polynomial availableP.ok) headerBound
def startMode (h : Header) := if bigN h.1 then askState (initial h) else lineStart h
def replyMode (z : W×W) := if z.1.headD false then step (readAnswer z) else lineResponse z
def controller (w : W) := let a :=args w
  if a.1.1.isEmpty then startMode a.2 else replyMode a.1
def startModeP : Fast startMode :=
  ((fstP.thenP bigP).pairP idP).thenP ((initialP.thenP askP).selectP lineStartP)
def replyModeP : Fast replyMode :=
  ((fstP.thenP getFlag).pairP idP).thenP ((answerReader.thenP stepP).selectP lineRespP)
def afterP : Fast (fun a : (W×W)×Header=>if a.1.1.isEmpty then startMode a.2 else replyMode a.1) := by
  let i : Fast (fun x : (W×W)×Header=>startMode x.2) := sndP.thenP startModeP
  let r : Fast (fun x : (W×W)×Header=>replyMode x.1) := fstP.thenP replyModeP
  exact ((fstP.thenP flagP).pairP idP).thenP (i.selectP r)
def ctrlR : Realizer controller := argsReader.comp afterP.machine
theorem ctrlBound : Expanded ctrlR magnitude := expanded_comp argsBound afterP.ok

end PackingPolarBits
end
end

section
open OAI.ThreeMachine.StackCompiler Matrix
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open EdgeSublinearMWIS.Main.GLS.EllipsoidCenter EdgeSublinearMWIS.Main.GLS.EllipsoidPrecision EdgeSublinearMWIS.Main.GLS.EllipsoidIteration
noncomputable section
namespace PackingPolarBits
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

def problem {n : ℕ} (v : ℕ) (y : Fin n→ℚ) := ExponomialAssortment.FPTAS.encodeNat n ++
  ExponomialAssortment.FPTAS.encodeNat v ++ HMBinPacking.encVec y

theorem natEq (n : ℕ) : EdgeSublinearMWIS.Main.encodeNat n=ExponomialAssortment.FPTAS.encodeNat n := by
  simp [EdgeSublinearMWIS.Main.encodeNat,ExponomialAssortment.FPTAS.encodeNat,bitsEq]
theorem twoReads {n : ℕ} (v : ℕ) (y : Fin n→ℚ) :
    twoFields (problem v y)=(n,(v,HMBinPacking.encVec y)) := by
  simp only [twoFields,oracleCountHeader,problem,List.append_assoc,←natEq,readUnboundedNatural_encoded]
theorem costHeader (w : W) : headerCost w=(twoFields w).1+(twoFields w).2.1 := rfl
theorem emptyHeader : headerCost []=0 := by decide
theorem wireNonempty {n : ℕ} (k r : ℕ) (y : Fin n→ℚ) (A : Matrix (Fin n) (Fin n) ℚ) (c : Fin n→ℚ) :
    (wire k r y A c).isEmpty=false := by simp [wire,un]
theorem parseWire {n : ℕ} (k r : ℕ) (y : Fin n→ℚ) (A : Matrix (Fin n) (Fin n) ℚ) (c : Fin n→ℚ) :
    parsePacket (wire k r y A c)=((n,(k,r)),(rationalWords y,(wordsMat A,rationalWords c))) := by
  have hl := readsVec c []
  simp only [List.append_nil] at hl
  simp only [parsePacket,wire,List.append_assoc,unaryReads,readsVec,readsMatrix,hl]
theorem initOutput {n : ℕ} (hn : 2≤n) (v : ℕ) (y : Fin n→ℚ) :
    controller (prefixBits []++problem v y)= false::(quote (HMBinPacking.encVec (0:Fin n→ℚ))++
      wire 0 (rounds n v (HMBinPacking.encVec y).length).pred y 1 0) := by
  have hl:= readsVec y []
  simp only [List.append_nil] at hl
  have hr := phaseInitial_correct n
  simp only [controller,args,readWord_prefix,available,List.isEmpty_nil,if_true,twoReads,startMode,bigFlag hn,initial,hl]
  exact askRep _ _ _ _ _ (rationalWords_rep y) hr.2.1 hr.2.2.1
theorem initMagnitude {n : ℕ} (v : ℕ) (y : Fin n→ℚ) :
    magnitude (prefixBits []++problem v y)=n+v := by
  simp [magnitude,readWord_prefix,available,costHeader,twoReads]
theorem nextMagnitude {n : ℕ} (k r : ℕ) (y : Fin n→ℚ) (A : Matrix (Fin n) (Fin n) ℚ) (c p : Fin n→ℚ) :
    magnitude (prefixBits (wire k r y A c)++HMBinPacking.encVec p)=0 := by
  simp [magnitude,readWord_prefix,available,wireNonempty,emptyHeader]
theorem nextOutput {n : ℕ} (hn : 2≤n) (k r : ℕ) (y : Fin n→ℚ) (A : Matrix (Fin n) (Fin n) ℚ) (c p : Fin n→ℚ)
    (h : p≠y → 0 < cutVector p y ⬝ᵥ (A *ᵥ cutVector p y)) :
    controller (prefixBits (wire k r y A c)++HMBinPacking.encVec p)=mathematicalStep k r y A c p := by
  have hl:= readsVec p []
  simp only [List.append_nil] at hl
  have head : (wire k r y A c).headD false=true := by
    obtain ⟨j,rfl⟩ : ∃ j,n=j+1 := ⟨n-1,by omega⟩
    simp [wire,un,List.replicate_succ]
  simp only [controller,args,readWord_prefix,wireNonempty,Bool.false_eq_true,if_false,replyMode,head,if_true,readAnswer,parseWire,hl]
  exact stepOK hn k r y A c p _ _ _ _ (rationalWords_rep _) (rationalWords_rep _) (rationalWords_rep _) (matrixRep _) h

end PackingPolarBits
end
end

section
open OAI.ThreeMachine.StackCompiler Matrix
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open EdgeSublinearMWIS.Main.GLS.EllipsoidCenter EdgeSublinearMWIS.Main.GLS.EllipsoidPrecision EdgeSublinearMWIS.Main.GLS.EllipsoidIteration
noncomputable section
namespace PackingPolarBits
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

open OAI.ExactQuantumFactoring.BitStackProgram
def frame (x y : W) := quote x++y
def width (x y : W) := prefixBits x++y
def writer : Procedure (prodCode (id : W→W) (id : W→W)) (fun z : W×W=>width z.1 z.2) id := by
  let l : Procedure (prodCode (id : W→W) (id : W→W)) id (fun z=>List.replicate z.1.length true) :=
    (Procedure.length.comp (Procedure.first (id : W→W) (id : W→W))).result (fun _=>rfl)
  let pre : Procedure (id : W→W) id (fun w=>false::w) := (Procedure.prepend id [false]).result (fun _=>rfl)
  let b := pre.comp Procedure.append
  let p := Procedure.append.comp (l.pair b)
  exact p.result (fun z=>by simp [l,b,width,prefixBits,Function.comp_def,List.append_assoc])
theorem frameLengths (x y : W) : (frame x y).length=(width x y).length := by
  have h : (x.flatMap (fun b=>[true,b])).length = 2*x.length := by
    induction x with
    | nil => simp
    | cons a w ih => simp [ih]; omega
  simp [frame,width,quote,prefixBits,h]; omega
theorem realize : ∃ (C : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ), ∀ (x y : W) (S : ℕ),
    (frame x y).length + magnitude (width x y) ≤ S →
    HMBinPacking.OutputsWithin C (frame x y) (controller (width x y)) (p.eval S) ∧ (controller (width x y)).length ≤ p.eval S := by
  obtain ⟨U,hu⟩:=BinaryTM2.run_bitstack_procedure writer
  obtain ⟨P,F,hF,hP⟩:=EdgeSublinearMWIS.Main.realizer_native_program controller ctrlR
  obtain ⟨C,hC⟩:=BinaryTM2.compose_outputs_within U P.machine
  obtain ⟨K,e,hK,hR⟩:=ctrlBound
  let p : Polynomial ℕ := writer.bound+1+
    Polynomial.C F*(Polynomial.C (2*K)*(4*Polynomial.X+2)^e+Polynomial.X+1)+2*(Polynomial.X+1)+Polynomial.C K*(4*Polynomial.X+2)^e
  refine ⟨C,p,?_⟩
  intro x y S hS
  let z:=width x y
  have hlen : z.length=(frame x y).length := (frameLengths x y).symm
  have hs : z.length+magnitude z ≤ S := by rwa [hlen]
  have hlen' : z.length ≤ S := by omega
  have hh:=hu (x,y)
  change HMBinPacking.OutputsWithin U (frame x y) z (writer.bound.eval (frame x y).length+1) at hh
  obtain ⟨out⟩:=hP z
  have bound:=hR z
  have hvol:=BinaryAdder.volume_bits z
  have hp : (volume z+magnitude z+1)^e ≤ (4*S+2)^e := Nat.pow_le_pow_left (by omega) e
  have ht1:=bound.1.trans (Nat.mul_le_mul_left K hp)
  have ht2:=(bits_length_volume _).trans (bound.2.trans (Nat.mul_le_mul_left K hp))
  have htime : ctrlR.time z+z.length+(controller z).length+1 ≤ 2*K*(4*S+2)^e+S+1 := by rw [Nat.mul_assoc]; omega
  have hn : HMBinPacking.OutputsWithin P.machine z (controller z) (F*(2*K*(4*S+2)^e+S+1)) :=
    ⟨{out with steps_le_m:=out.steps_le_m.trans (Nat.mul_le_mul_left F htime)}⟩
  obtain ⟨a⟩:=hC _ _ _ _ _ hh hn
  have hu' := Procedure.eval_nat_mono writer.bound (show (frame x y).length≤S by omega)
  change writer.bound.eval (frame x y).length ≤ writer.bound.eval S at hu'
  refine ⟨⟨{a with steps_le_m:=a.steps_le_m.trans ?_}⟩,?_⟩ <;>
    simp only [p,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,Polynomial.eval_ofNat,Polynomial.eval_pow]
  · omega
  · change (controller z).length ≤ _
    omega

end PackingPolarBits
end
end

section
open OAI.ThreeMachine.StackCompiler Matrix
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open EdgeSublinearMWIS.Main.GLS.EllipsoidCenter EdgeSublinearMWIS.Main.GLS.EllipsoidPrecision EdgeSublinearMWIS.Main.GLS.EllipsoidIteration
noncomputable section
namespace PackingPolarBits
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

open EdgeSublinearMWIS.Main.GLS
open EllipsoidRounding EllipsoidSequence EllipsoidStateSize EllipsoidBounds Cast
open HMBinPacking


theorem cutNorm {n : ℕ} (hn : 2≤n) (p y : Fin n→ℚ) :
    1 ≤ realVector (cutVector p y) ⬝ᵥ realVector (cutVector p y) := by
  let u := realVector (cutVector p y)
  have norm (i : Fin n) (h : |cutVector p y i|=1) : 1 ≤ u ⬝ᵥ u := by
    have hi : |u i|=1 := by change |((cutVector p y i:ℚ):ℝ)|=1; exact_mod_cast h
    have h' := Finset.single_le_sum (f:=fun j=>u j*u j) (fun j _=>mul_self_nonneg (u j)) (Finset.mem_univ i)
    have hs : u i*u i=1 := by nlinarith [sq_abs (u i)]
    exact hs ▸ h'
  cases h : firstIndex (p-y) with
  | none => exact norm ⟨0,by omega⟩ (by simp [cutVector,h])
  | some i =>
    have hi : p i-y i≠0 := by simpa using List.find?_some h
    exact norm i (by simp [cutVector,h,abs_div,abs_ne_zero.mpr hi])

theorem quadPos {n : ℕ} (a : ℕ→Fin n→ℚ) (H : RoundedEllipsoidEstimates n a)
    (j : ℕ) (h : 1 ≤ realVector (a j) ⬝ᵥ realVector (a j)) :
    0 < a j ⬝ᵥ (shapes n a j *ᵥ a j) := by
  have lo := ((H.conditioned j).2 (realVector (a j))).1
  have hp : 0 < ((2:ℝ)^(2*j))⁻¹*(realVector (a j) ⬝ᵥ realVector (a j)) :=
    mul_pos (by positivity) (by linarith)
  have e : ((a j ⬝ᵥ (shapes n a j *ᵥ a j) : ℚ):ℝ)=realVector (a j) ⬝ᵥ
      (realShape (shapes n a j) *ᵥ realVector (a j)) := by
    simp [realVector,realShape,Matrix.mulVec,dotProduct]
  exact_mod_cast (show (0:ℝ)<((a j ⬝ᵥ (shapes n a j *ᵥ a j) : ℚ):ℝ) by rw [e]; exact hp.trans_le lo)

def qCap (n N : ℕ) := n*(4*(stateHeight n N+1)+3)
def ctxCap (n N l : ℕ) := n+2*N+3+l+n*qCap n N+qCap n N
theorem natSize (z : ℕ) : (ExponomialAssortment.FPTAS.encodeNat z).length=2*z.size+1 := by simp [ExponomialAssortment.FPTAS.encodeNat,Nat.size_eq_bits_len]; omega
theorem ratSize (z : ℚ) : (ExponomialAssortment.FPTAS.encodeRat z).length=2*z.num.natAbs.size+2*z.den.size+3 := by
  simp [ExponomialAssortment.FPTAS.encodeRat,ExponomialAssortment.FPTAS.encodeInt,natSize]; omega
theorem packetSizes {n : ℕ} (a : ℕ→Fin n→ℚ) (H : RoundedEllipsoidEstimates n a) (y : Fin n→ℚ)
    {j r N : ℕ} (hj : j≤N) (hr : r≤N) :
    (encVec (centers n a 0 j)).length ≤ qCap n N ∧
    (wire j r y (shapes n a j) (centers n a 0 j)).length ≤ ctxCap n N (encVec y).length := by
  have hheight : stateHeight n j ≤ stateHeight n N := by dsimp [stateHeight]; omega
  have size (z : ℕ) (hz : z≤2^stateHeight n j) : z.size ≤ stateHeight n N+1 := by
    apply Nat.size_le.mpr
    exact hz.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have vl (v : Fin n→ℚ) (hv : ∀ i, (v i).num.natAbs ≤ 2^stateHeight n j ∧ (v i).den≤2^stateHeight n j) :
      (encVec v).length ≤ qCap n N := by
    have len : (encVec v).length=∑ i,(ExponomialAssortment.FPTAS.encodeRat (v i)).length := by simp [encVec,List.sum_ofFn,Function.comp_def]
    rw [len];apply le_trans (Finset.sum_le_sum (s:=Finset.univ) (g:=fun _ : Fin n=>4*(stateHeight n N+1)+3) ?_) (by simp [qCap])
    intro i _;rw [ratSize]; have hn:=size _ (hv i).1;have hd:=size _ (hv i).2;omega
  have c := vl _ (H.centerHeight j)
  have m : (matWire (shapes n a j)).length ≤ n*qCap n N := by
    have hlen : (matWire (shapes n a j)).length=∑ i,(encVec (shapes n a j i)).length := by
      simp [matWire,List.sum_ofFn,Function.comp_def]
    rw [hlen]; exact (Finset.sum_le_sum (s:=Finset.univ) (g:=fun _ : Fin n=>qCap n N)
      (fun i _=>vl _ (H.shapeHeight j i))).trans (by simp)
  refine ⟨c,?_⟩
  simp only [wire,List.length_append,un,List.length_replicate,List.length_cons,List.length_nil,ctxCap]
  omega

theorem polyPower (p : Polynomial ℕ) : ∃ k : ℕ, ∀ s : ℕ, 2 ≤ s → p.eval s ≤ s^k := by
  induction p using Polynomial.induction_on' with
  | monomial i c =>
    refine ⟨c+i,?_⟩; intro s hs
    have hc : c ≤ s^c := (Nat.le_of_lt (Nat.lt_two_pow_self)).trans (Nat.pow_le_pow_left hs _)
    simpa [Polynomial.eval_monomial,pow_add] using Nat.mul_le_mul_right (s^i) hc
  | add p q hp hq =>
    obtain ⟨i,hi⟩:=hp;obtain ⟨j,hj⟩:=hq
    refine ⟨max i j+1,?_⟩; intro s hs
    have a := (hi s hs).trans (Nat.pow_le_pow_right (by omega : 1 ≤ s) (le_max_left i j))
    have b := (hj s hs).trans (Nat.pow_le_pow_right (by omega : 1 ≤ s) (le_max_right i j))
    rw [Polynomial.eval_add,pow_succ]
    exact (Nat.add_le_add a b).trans (by simpa [Nat.mul_two] using Nat.mul_le_mul_left (s^max i j) hs)

end PackingPolarBits
end
end

section
open OAI.ThreeMachine.StackCompiler Matrix
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open EdgeSublinearMWIS.Main.GLS.EllipsoidCenter EdgeSublinearMWIS.Main.GLS.EllipsoidPrecision EdgeSublinearMWIS.Main.GLS.EllipsoidIteration
noncomputable section
namespace PackingPolarBits
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

open EdgeSublinearMWIS.Main.GLS
open EllipsoidSequence EllipsoidStateSize EllipsoidBounds Cast
open HMBinPacking
def localSize {n : ℕ} (e v : ℕ) (y : Fin n→ℚ) :=
  let l := (encVec y).length
  let N := rounds n v l
  let Q := qCap n N
  let X := ctxCap n N l
  let Y := (n+v+Q+1)^e
  (problem v y).length+n+v+2*X+Y+3
def totalSize {n : ℕ} (p : Polynomial ℕ) (e v : ℕ) (y : Fin n→ℚ) :=
  let l := (encVec y).length
  let N := rounds n v l
  let Q := qCap n N
  let X := ctxCap n N l
  let Y := (n+v+Q+1)^e
  (N+1)*(p.eval (localSize e v y)+3*Q+4*(X+Y)+12)+1

abbrev good (C : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ) :=
  ∀ (x y : W) (S : ℕ), (frame x y).length + magnitude (width x y) ≤ S →
    OutputsWithin C (frame x y) (controller (width x y)) (p.eval S) ∧
      (controller (width x y)).length ≤ p.eval S
def admitted (w : W) := (∃ z,w=true::z) ∨ ∃ z,w=false::true::z
theorem natHead {n : ℕ} (hn : 0<n) : ∃ w, ExponomialAssortment.FPTAS.encodeNat n=true::w := by
  have hl : 0<n.bits.length := by rw [Nat.size_eq_bits_len];exact Nat.size_pos.mpr hn
  obtain ⟨k,hk⟩ : ∃ k,n.bits.length=k+1 := ⟨n.bits.length-1,by omega⟩
  simp [ExponomialAssortment.FPTAS.encodeNat,hk,List.replicate_succ]
theorem acceptedInput {n : ℕ} (hn : 0<n) (v : ℕ) (y : Fin n→ℚ) : admitted (problem v y) := by
  obtain ⟨w,h⟩:=natHead hn
  exact Or.inl ⟨w++ExponomialAssortment.FPTAS.encodeNat v++encVec y,by simp only [problem,h,List.cons_append]⟩

abbrev protocol (C : Turing.TM2ComputableAux Bool Bool) (OM : OracleMachine) :=
  ∀ (O : W→W) (inp out : W) (R T Q S : ℕ) (σ q st : ℕ→W), admitted inp → σ 0 = false::inp →
    (∀ i < R, OutputsWithin C (σ i) (false::frame (q i) (st i)) T ∧
      (q i).length ≤ Q ∧ (st i).length ≤ S ∧ (O (q i)).length ≤ S ∧ σ (i+1)=frame (st i) (O (q i))) →
    OutputsWithin C (σ R) (true::out) T → ORunsWithin OM O inp out ((R+1)*(T+3*Q+4*S+12)+1) Q

def payload {n : ℕ} (u p : Fin n→ℚ) := false::(encVec u ++ ExponomialAssortment.FPTAS.encodeRat (u ⬝ᵥ p))

theorem execute {C : Turing.TM2ComputableAux Bool Bool} {P : Polynomial ℕ} {OM : OracleMachine}
    (prog : good C P) (dlg : protocol C OM) (e : ℕ) {n : ℕ} (hn : 2 ≤ n)
    (v : ℕ) (V : Set (Fin n→ℚ)) (hV : V.Finite)
    (hv : ∀ x ∈ Set.extremePoints ℝ (convexHull ℝ (qCast '' V)), ∃ q : Fin n→ℚ, qCast q=x ∧ (encVec q).length≤v)
    (O : W→W) (hO : ∀ u : Fin n→ℚ, IsOptAnswer (convexHull ℝ (qCast '' V)) u (O (encVec u)) ∧
      (O (encVec u)).length ≤ (n+v+(encVec u).length+1)^e) (y : Fin n→ℚ) :
    let N:=rounds n v (encVec y).length
    ∃ w, ORunsWithin OM O (problem v y) w (totalSize P e v y) (qCap n N) ∧
      IsSepAnswer (convexHull ℝ (qCast '' V)) y w ∧ w.length ≤ P.eval (localSize e v y) := by
  classical
  let Q:=convexHull ℝ (qCast '' V)
  choose opt enc mem max using (fun u=> (hO u).1)
  obtain ⟨a,ha,hq,hin,hsep⟩:=HMBinPacking.strong_optimization_to_separation_query_bound hn V hV v hv y opt
    (fun u=>⟨mem u,max u⟩)
  let N:=rounds n v (encVec y).length
  let u:=centers n a 0
  let A:=shapes n a
  let z:=fun i=>opt (u i)
  let bad:=fun i=>u i ⬝ᵥ z i < u i ⬝ᵥ y
  let r:=fun i=>N-1-i
  let X:=ctxCap n N (encVec y).length
  let Qc:=qCap n N
  let Y:=(n+v+Qc+1)^e
  let S:=localSize e v y
  let T:=P.eval S
  let ctx:=fun i=>wire i (r i) y (A i) (u i)
  let q:=fun i=>encVec (u i)
  let seq : ℕ→W := fun i=>match i with | 0=>frame [] (problem v y) | j+1=>frame (ctx j) (O (q j))
  have Npos : 0<N := by dsimp [N,rounds]; positivity
  have he (i : ℕ) : O (q i)=encVec (z i) := enc (u i)
  have direction (i : ℕ) : a i=cutVector (z i) y := (ha i).trans (cutAgrees (z i) y).symm
  have hnrm (j : ℕ) : 1≤realVector (a j) ⬝ᵥ realVector (a j) := by rw [direction]; exact cutNorm hn _ _
  have est:=EdgeSublinearMWIS.Main.rounded_ellipsoid_estimates n hn a hnrm
  have positive (i : ℕ) : z i≠y → 0<cutVector (z i) y ⬝ᵥ (A i *ᵥ cutVector (z i) y) := by
    intro _; rw [←direction]; exact quadPos a est i (hnrm i)
  have caps (i : ℕ) (hi : i<N) : (q i).length≤Qc ∧ (ctx i).length≤X ∧ (O (q i)).length≤Y := by
    obtain ⟨hc,hm⟩:=packetSizes a est y (j:=i) (r:=r i) (N:=N) hi.le (by dsimp [r];omega)
    have clen : (q i).length≤Qc := hc
    have ho:=(hO (u i)).2
    exact ⟨hc,hm,ho.trans (Nat.pow_le_pow_left (by change n+v+(q i).length+1≤n+v+Qc+1;omega) e)⟩
  have existsStop : ∃ i, i<N ∧ (bad i ∨ z i=y ∨ i+1=N) :=
    ⟨N-1,by omega,Or.inr (Or.inr (by omega))⟩
  let last:=Nat.find existsStop
  have stop : last<N ∧ (bad last ∨ z last=y ∨ last+1=N) := Nat.find_spec existsStop
  have before {i : ℕ} (h : i<last) : ¬bad i ∧ z i≠y ∧ i+1<N := by
    have hi : i<N := h.trans stop.1
    have hm : ¬(i<N ∧ (bad i ∨ z i=y ∨ i+1=N)) := Nat.find_min existsStop h
    refine ⟨fun hb=>hm ⟨hi,Or.inl hb⟩,fun hz=>hm ⟨hi,Or.inr (Or.inl hz)⟩,?_⟩
    have ne : i+1≠N := fun he=>hm ⟨hi,Or.inr (Or.inr he)⟩
    omega
  have first := prog [] (problem v y) S (by
    change (frame [] (problem v y)).length + magnitude (prefixBits []++problem v y) ≤ S
    rw [initMagnitude]
    simp [frame,quote,S,localSize];omega)
  have at0 : OutputsWithin C (seq 0) (false::frame (q 0) (ctx 0)) T := by
    simpa only [width,initOutput hn,seq,q,ctx,u,A,centers,shapes,r,N,Nat.sub_zero,Nat.pred_eq_sub_one,frame]
      using first.1
  have rr (i : ℕ) (hi : i<N) :
      OutputsWithin C (seq (i+1)) (mathematicalStep i (r i) y (A i) (u i) (z i)) T ∧
        (mathematicalStep i (r i) y (A i) (u i) (z i)).length ≤ T := by
    have bd:=caps i hi
    have hh := prog (ctx i) (encVec (z i)) S (by
      change (frame (ctx i) (encVec (z i))).length + magnitude (width (ctx i) (encVec (z i))) ≤ S
      rw [show magnitude (width (ctx i) (encVec (z i)))=0 from nextMagnitude _ _ _ _ _ _,frameLengths]
      have hz : (encVec (z i)).length≤Y := (he i) ▸ bd.2.2
      change (prefixBits (ctx i)++encVec (z i)).length+0≤_
      simp only [prefixBits,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
      dsimp only [S,localSize]; change _≤(problem v y).length+n+v+2*X+Y+3;omega)
    have eq:=nextOutput hn i (r i) y (A i) (u i) (z i) (positive i)
    change controller (width (ctx i) (encVec (z i)))=_ at eq
    rw [eq] at hh
    change OutputsWithin C (frame (ctx i) (O (q i))) _ _ ∧ _
    rw [he];exact hh
  have callNext (i : ℕ) (hi : i<last) :
      mathematicalStep i (r i) y (A i) (u i) (z i)=false::frame (q (i+1)) (ctx (i+1)) := by
    obtain ⟨hm,hz,hr⟩:=before hi
    have hr' : 0<r i := by dsimp [r];omega
    change ¬ u i ⬝ᵥ z i < u i ⬝ᵥ y at hm
    simp only [mathematicalStep,if_neg hm,if_pos (And.intro hz hr'),←direction]
    have hpred : (r i).pred=r (i+1) := by dsimp [r];omega
    rw [hpred];rfl
  let w := if bad last then payload (u last) (z last) else [true]
  have lastWord : mathematicalStep last (r last) y (A last) (u last) (z last)=true::w := by
    by_cases hb : bad last
    · simp [mathematicalStep,w,bad,payload] at hb ⊢; simp [hb]
    · have hstop : ¬(z last≠y ∧ 0<r last) := by
        rcases stop.2 with h|h|h
        · contradiction
        · simp [h]
        · dsimp [r];omega
      change ¬u last ⬝ᵥ z last < u last ⬝ᵥ y at hb
      simp [mathematicalStep,w,bad,hb,hstop]
  have final:=rr last stop.1
  rw [lastWord] at final
  have loop := dlg O (problem v y) w (last+1) T Qc (X+Y) seq q ctx (acceptedInput (by omega) v y) rfl (by
    intro i hi
    have hN : i<N := by omega
    obtain ⟨hq,hc,ho⟩:=caps i hN
    refine ⟨?_,hq,by omega,by omega,rfl⟩
    cases i with
    | zero => exact at0
    | succ j =>
      have jlast : j<last := by omega
      rw [←callNext j jlast];exact (rr j (jlast.trans stop.1)).1) final.1
  obtain ⟨t,ht,hrun,hqs⟩:=loop
  refine ⟨w,⟨t,ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega : last+1+1≤N+1)) 1),hrun,hqs⟩,?_,?_⟩
  · by_cases hb : bad last
    · simpa [w,hb,payload] using hsep last stop.1 hb
    · have hy : qCast y∈Q := by
        rcases stop.2 with h|h|h
        · contradiction
        · exact h ▸ mem (u last)
        · apply hin.mpr
          intro i hi
          by_cases heq : i=last
          · subst i;exact le_of_not_gt hb
          · exact le_of_not_gt (before (show i<last by change i<N at hi;omega)).1
      exact Or.inl ⟨by simp [w,hb],hy⟩
  · exact (Nat.le_succ _).trans final.2

end PackingPolarBits
end
end

section
open OAI.ThreeMachine.StackCompiler Matrix
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open EdgeSublinearMWIS.Main.GLS.EllipsoidCenter EdgeSublinearMWIS.Main.GLS.EllipsoidPrecision EdgeSublinearMWIS.Main.GLS.EllipsoidIteration
noncomputable section
namespace PackingPolarBits
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

open EdgeSublinearMWIS.Main.GLS EllipsoidStateSize HMBinPacking
open OAI.ExactQuantumFactoring.BitStackProgram
theorem scheduleBound (P : Polynomial ℕ) (e : ℕ) : ∃ c : ℕ,
    ∀ {n : ℕ} (v : ℕ) (y : Fin n→ℚ), 2≤n+v+(encVec y).length+1 →
      let h:=n+v+(encVec y).length+1
      totalSize P e v y ≤ h^c ∧ qCap n (rounds n v (encVec y).length) ≤ h^c ∧
        P.eval (localSize e v y) ≤ h^c := by
  let X : Polynomial ℕ:=Polynomial.X
  let N:=4*(X+1)*(6*((X+1)*(X+1)+1+2*X*(X+1)+2*X+X+X+4)*X+1)
  let q:=X*(4*(10*(N+X+4)+1)+3)
  let ctx:=X+2*N+3+X+X*q+q
  let ans:=(X+X+q+1)^e
  let loc:=(5*X+2)+X+X+2*ctx+ans+3
  let T:=P.comp loc
  let tot:=(N+1)*(T+3*q+4*(ctx+ans)+12)+1
  obtain ⟨c,hc⟩:=polyPower (tot+q+T)
  refine ⟨c,?_⟩; intro n v y hs
  let l:=(encVec y).length
  let s:=n+v+l+1
  have hn : n ≤ s := by dsimp [s];omega
  have hv : v ≤ s := by dsimp [s];omega
  have hl : l ≤ s := by dsimp [s];omega
  have hN : rounds n v l ≤ N.eval s := by
    simp only [rounds,N,X,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,Polynomial.eval_X,Polynomial.eval_ofNat]
    gcongr
  have hQ : qCap n (rounds n v l) ≤ q.eval s := by
    simp only [q,qCap,stateHeight,X,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,Polynomial.eval_X,Polynomial.eval_ofNat]
    gcongr
  have hC : ctxCap n (rounds n v l) l ≤ ctx.eval s := by
    simp only [ctx,ctxCap,X,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,Polynomial.eval_X,Polynomial.eval_ofNat]
    gcongr
  have hA : (n+v+qCap n (rounds n v l)+1)^e ≤ ans.eval s := by
    simp only [ans,X,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_X];gcongr
  have hi : (problem v y).length ≤ 5*s+2 := by
    simp only [problem,List.length_append,natSize]
    have : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
    have : v.size ≤ v := Nat.size_le.mpr Nat.lt_two_pow_self
    change 2*n.size+1+(2*v.size+1)+(encVec y).length≤_
    change (encVec y).length ≤ s at hl
    omega
  have hloc : localSize e v y ≤ loc.eval s := by
    simp only [loc,localSize,X,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]
    change (problem v y).length+n+v+2*ctxCap n (rounds n v l) l+(n+v+qCap n (rounds n v l)+1)^e+3≤_
    omega
  have hT : P.eval (localSize e v y) ≤ T.eval s := by
    simpa [T,Polynomial.eval_comp] using Procedure.eval_nat_mono P hloc
  have htot : totalSize P e v y ≤ tot.eval s := by
    simp only [tot,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_one]
    change (rounds n v l+1)*(P.eval (localSize e v y)+3*qCap n (rounds n v l)+4*(ctxCap n (rounds n v l) l+
      (n+v+qCap n (rounds n v l)+1)^e)+12)+1≤_
    gcongr
  have bound:=hc s hs
  simp only [Polynomial.eval_add] at bound
  change totalSize P e v y ≤ s^c ∧ qCap n (rounds n v l) ≤ s^c ∧ P.eval (localSize e v y) ≤ s^c
  omega

end PackingPolarBits
end
end

section
open OAI.ThreeMachine.StackCompiler Matrix
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open EdgeSublinearMWIS.Main.GLS.EllipsoidCenter EdgeSublinearMWIS.Main.GLS.EllipsoidPrecision EdgeSublinearMWIS.Main.GLS.EllipsoidIteration
noncomputable section
namespace PackingPolarBits
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

open HMBinPacking
lemma oneVec (v : Fin 1→ℚ) : encVec v=encR (v 0) := by
  simp [encVec,List.ofFn_succ]
lemma oneDot (a x : Fin 1→ℝ) : (∑ i,a i*x i)=a 0*x 0 := by simp
lemma interval {Q : Set (Fin 1→ℝ)} (hQ : Convex ℝ Q) (a b y : Fin 1→ℚ)
    (ha : qCast a ∈ Q) (hb : qCast b ∈ Q) (hl : a 0≤ y 0) (hh : y 0≤ b 0) : qCast y∈Q := by
  have hs : (y 0:ℝ) ∈ segment ℝ (a 0:ℝ) (b 0:ℝ) :=
    Icc_subset_segment ⟨by exact_mod_cast hl,by exact_mod_cast hh⟩
  obtain ⟨u,v,hu,hv,hs,he⟩:=hs
  have hp := hQ ha hb hu hv hs
  have hvec : u • qCast a + v • qCast b = qCast y := by
    funext i; fin_cases i; simpa [qCast] using he
  rwa [hvec] at hp

def lineS (O : W→W) (v : ℕ) (y : Fin 1→ℚ) :=
  4*((problem v y).length+(O (encR 1)).length+(O (encR (-1))).length+v+32)
def lowTime (P : Polynomial ℕ) (s : ℕ) := 3*(P.eval s+21+4*s+12)+1
def rejected (a z : ℚ) : W := false::(encR a++encR z)
theorem lineMachine {C P OM} (hw : good C P) (dlg : protocol C OM) (O : W→W) (v : ℕ) (y : Fin 1→ℚ) (hi lo : ℚ)
    (hhi : O (encR 1)=encR hi) (hlo : O (encR (-1))=encR lo) :
    let s:=lineS O v y
    let w:=if hi<y 0 then rejected 1 hi else if y 0<lo then rejected (-1) (-lo) else [true]
    ORunsWithin OM O (problem v y) w (lowTime P s) 7 ∧ w.length ≤ P.eval s := by
  let s:=lineS O v y
  let T:=P.eval s
  let yy:=encR (y 0)
  let S0:=lineContext false yy
  let S1:=lineContext true yy
  let I0:=frame [] (problem v y)
  let I1:=frame S0 (encR hi)
  let I2:=frame S1 (encR lo)
  let σ:= fun i : ℕ=>if i=0 then I0 else if i=1 then I1 else I2
  let q:= fun i : ℕ=>if i=0 then encR 1 else encR (-1)
  let st:= fun i : ℕ=>if i=0 then S0 else S1
  let R:=if hi<y 0 then 1 else 2
  let w:=if hi<y 0 then rejected 1 hi else if y 0<lo then rejected (-1) (-lo) else [true]
  have len : yy.length≤(problem v y).length := by simp [problem,oneVec,yy];omega
  have sl (b : Bool) : (lineContext b yy).length ≤ s := by simp [lineContext,s,lineS];omega
  have hmain := hw [] (problem v y) s (by
    change (frame [] (problem v y)).length + magnitude (prefixBits []++problem v y) ≤ s
    rw [initMagnitude];simp [frame,quote,s,lineS];omega)
  have eq0 : controller (width [] (problem v y))=false::frame (encR 1) S0 := by
    simp [controller,width,args,available,readWord_prefix,twoReads,startMode,bigN,lineStart,un,lineAsk,frame,S0,yy,oneVec]
  rw [eq0] at hmain
  have at0 : OutputsWithin C (σ 0) (false::frame (q 0) (st 0)) T := hmain.1
  have next (b : Bool) (z : ℚ) (H : (encR z).length ≤ (O (encR 1)).length+(O (encR (-1))).length) :
      OutputsWithin C (frame (lineContext b yy) (encR z)) (lineResponse (lineContext b yy,encR z)) T ∧
        (lineResponse (lineContext b yy,encR z)).length ≤ T := by
    let ctx:=lineContext b yy
    have mag : magnitude (width ctx (encR z))=0 := by
      simp [magnitude,width,readWord_prefix,available,ctx,lineContext,emptyHeader]
    have h:=hw ctx (encR z) s (by
      rw [mag,frameLengths];simp [width,prefixBits,ctx,lineContext,s,lineS];omega)
    have eqn : controller (width ctx (encR z))=lineResponse (ctx,encR z) := by
      simp [controller,width,args,available,readWord_prefix,ctx,lineContext,replyMode]
    rwa [eqn] at h
  have one := next false hi (by rw [hhi];omega)
  have two := next true lo (by rw [hlo];omega)
  change OutputsWithin C I1 _ T ∧ _ at one;change OutputsWithin C I2 _ T ∧ _ at two
  change OutputsWithin C I1 (lineResponse (lineContext false (encR (y 0)),encR hi)) T ∧ _ at one
  change OutputsWithin C I2 (lineResponse (lineContext true (encR (y 0)),encR lo)) T ∧ _ at two
  simp only [yy,lineHi,lineLo] at one two
  have rr : R≤2 := by dsimp [R];split <;> decide
  have loop := dlg O (problem v y) w R T 7 s σ q st (acceptedInput (by decide) v y) rfl (by
    intro i hi'
    rcases (show i=0∨i=1 by omega) with rfl|rfl
    · exact ⟨at0,by decide,sl false,by dsimp [q,s,lineS];omega,by simp [σ,st,q,I1,S0,hhi]⟩
    · have bh : ¬hi<y 0 := by intro bh;simp [R,bh] at hi'
      refine ⟨?_,by decide,sl true,by dsimp [q,s,lineS];omega,by simp [σ,st,q,I2,hlo]⟩
      simpa [bh,σ,st,q,frame,lineAsk,S1,yy] using one.1) (by
    by_cases bh : hi<y 0
    · simpa [R,σ,w,bh,lineCut,rejected] using one.1
    · by_cases bl : y 0<lo <;> simpa [R,σ,w,bh,bl,lineCut,rejected] using two.1)
  obtain ⟨t,ht,hr,hq⟩:=loop
  refine ⟨⟨t,ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega : R+1≤3)) 1),hr,hq⟩,?_⟩
  change w.length ≤ T
  have hlen : (true::w).length ≤ T := by
    by_cases bh : hi<y 0
    · simpa [w,bh,lineCut,rejected] using one.2
    · by_cases bl : y 0<lo <;> simpa [w,bh,bl,lineCut,rejected] using two.2
  exact (Nat.le_succ _).trans hlen

theorem endpoints {C P OM} (hw : good C P) (dlg : protocol C OM) (O : W→W) (v : ℕ) (Q : Set (Fin 1→ℝ))
    (hQ : Convex ℝ Q) (ho : ∀ u : Fin 1→ℚ, IsOptAnswer Q u (O (encVec u))) (y : Fin 1→ℚ) :
    ∃ w, ORunsWithin OM O (problem v y) w (lowTime P (lineS O v y)) 7 ∧ IsSepAnswer Q y w ∧ w.length ≤ P.eval (lineS O v y) := by
  let pos : Fin 1→ℚ := fun _=>1
  let neg : Fin 1→ℚ := fun _=> -1
  obtain ⟨hi,hhi,him,hmax⟩:=ho pos
  obtain ⟨lo,hlo,lom,hmin⟩:=ho neg
  have ihi : O (encR 1)=encR (hi 0) := by simpa [oneVec,pos] using hhi
  have ilo : O (encR (-1))=encR (lo 0) := by simpa [oneVec,neg] using hlo
  let w:=if hi 0<y 0 then rejected 1 (hi 0) else if y 0<lo 0 then rejected (-1) (-(lo 0)) else [true]
  have run:=lineMachine hw dlg O v y (hi 0) (lo 0) ihi ilo
  refine ⟨w,run.1,?_,run.2⟩
  by_cases hu : hi 0<y 0
  · refine Or.inr ⟨pos,hi 0,by simp [w,hu,rejected,oneVec,pos],?_,?_⟩
    · intro x hx; simpa [pos,oneDot] using hmax x hx
    · simp [pos,oneDot]; exact_mod_cast hu
  · by_cases hl : y 0<lo 0
    · refine Or.inr ⟨neg,-lo 0,by simp [w,hu,hl,rejected,oneVec,neg],?_,?_⟩
      · intro x hx; simpa [neg,oneDot] using hmin x hx
      · simp [neg,oneDot]; exact_mod_cast hl
    · exact Or.inl ⟨by simp [w,hu,hl],interval hQ lo hi y lom him (le_of_not_gt hl) (le_of_not_gt hu)⟩

end PackingPolarBits
end
end

section
open OAI.ThreeMachine.StackCompiler Matrix
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open EdgeSublinearMWIS.Main.GLS.EllipsoidCenter EdgeSublinearMWIS.Main.GLS.EllipsoidPrecision EdgeSublinearMWIS.Main.GLS.EllipsoidIteration
noncomputable section
namespace PackingPolarBits
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

open HMBinPacking OAI.ExactQuantumFactoring.BitStackProgram
theorem common : ∃ C P OM, good C P ∧ protocol C OM ∧ (∀ O, ORunsWithin OM O [false,false] [true] 1 0) := by
  obtain ⟨C,P,h⟩:=realize
  obtain ⟨OM,short,ds⟩:=PackingShortDialog.compile C
  refine ⟨C,P,OM,h,?_,short⟩
  intro O inp out R T Q S σ q st hprefix h0 hs hf
  exact ds O inp out R T Q S σ q st hprefix h0 (by simpa [frame,quote,List.append_assoc] using hs) hf

theorem lowClock (P : Polynomial ℕ) (e : ℕ) : ∃ c : ℕ, ∀ s m : ℕ, 2 ≤ s →
    m ≤ 4*(5*s+2+(s+7)^e+(s+7)^e+s+32) →
    lowTime P m ≤ s^c ∧ 7 ≤ s^c ∧ P.eval m ≤ s^c := by
  let X : Polynomial ℕ:=Polynomial.X
  let B:=4*(5*X+2+(X+7)^e+(X+7)^e+X+32)
  let F:=P.comp B
  obtain ⟨c,hc⟩:=polyPower (3*(F+21+4*B+12)+1+7+F)
  refine ⟨c,?_⟩;intro s m hs hm
  have hB : m≤B.eval s := by simpa [B,X] using hm
  have hF : P.eval m≤F.eval s := by simpa [F,Polynomial.eval_comp] using Procedure.eval_nat_mono P hB
  have h:=hc s hs
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_one] at h
  dsimp only [lowTime];omega
theorem inputSize {n : ℕ} (v : ℕ) (y : Fin n→ℚ) (s : ℕ) (hn : n ≤ s) (hv : v ≤ s) (hl : (encVec y).length ≤ s) :
    (problem v y).length ≤ 5*s+2 := by
  simp only [problem,List.length_append,natSize]
  have : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have : v.size ≤ v := Nat.size_le.mpr Nat.lt_two_pow_self
  omega
theorem lineBound (e v : ℕ) (O : W→W) (y : Fin 1→ℚ)
    (ho : ∀ u : Fin 1→ℚ,(O (encVec u)).length ≤ (1+v+(encVec u).length+1)^e) :
    let s:=1+v+(encVec y).length+1
    lineS O v y ≤ 4*(5*s+2+(s+7)^e+(s+7)^e+s+32) := by
  let s:=1+v+(encVec y).length+1
  have base (z : ℚ) (hz : (encR z).length=7) : (O (encR z)).length ≤ (s+7)^e := by
    have a:=ho (fun _=>z)
    simp only [oneVec,hz] at a
    exact a.trans (Nat.pow_le_pow_left (by dsimp [s];omega) e)
  have h1:=base 1 (by decide)
  have h2:=base (-1) (by decide)
  have hi:=inputSize v y s (by dsimp [s];omega) (by dsimp [s];omega) (by dsimp [s];omega)
  have hv : v ≤ s := by dsimp [s];omega
  dsimp only [lineS];change _≤4*(5*s+2+(s+7)^e+(s+7)^e+s+32);omega

theorem zeroRun {C P OM} (hw : good C P) (dlg : protocol C OM) (v : ℕ) (hv : 0<v) (y : Fin 0→ℚ) (O : W→W) :
    let m:=(problem v y).length+v+1
    ORunsWithin OM O (problem v y) [true] (lowTime P m) 0 := by
  have hp : admitted (problem v y) := by
    obtain ⟨w,h⟩:=natHead hv
    exact Or.inr ⟨w++encVec y,by simp [problem,h,show ExponomialAssortment.FPTAS.encodeNat 0=[false] by decide]⟩
  let m:=(problem v y).length+v+1
  have hh:=hw [] (problem v y) m (by
    change (frame [] (problem v y)).length+magnitude (prefixBits []++problem v y) ≤ m
    rw [initMagnitude];simp [m,frame,quote];omega)
  have eq0 : controller (width [] (problem v y))=[true,true] := by
    simp [controller,width,args,available,readWord_prefix,twoReads,startMode,bigN,lineStart,un]
  rw [eq0] at hh
  let σ:= fun _ : ℕ=>frame [] (problem v y)
  obtain ⟨t,ht,hr,hq⟩:=dlg O (problem v y) [true] 0 (P.eval m) 0 0 σ (fun _=>[]) (fun _=>[]) hp rfl
    (by intros i hi;omega) hh.1
  change ORunsWithin OM O (problem v y) [true] (lowTime P m) 0
  exact ⟨t,ht.trans (by dsimp only [lowTime];omega),hr,hq⟩

theorem packOptSep : ∀ e : ℕ, ∃ (c : ℕ) (OM : OracleMachine),
      ∀ (n v : ℕ) (V : Set (Fin n → ℚ)), V.Finite → V.Nonempty →
      (∀ x ∈ Set.extremePoints ℝ (convexHull ℝ (qCast '' V)),
        ∃ q : Fin n → ℚ, qCast q = x ∧ (encVec q).length ≤ v) →
      ∀ O : W → W,
        (∀ u : Fin n → ℚ, IsOptAnswer (convexHull ℝ (qCast '' V)) u (O (encVec u)) ∧
          (O (encVec u)).length ≤ (n + v + (encVec u).length + 1) ^ e) →
        ∀ y : Fin n → ℚ, ∃ w : W,
          ORunsWithin OM O (problem v y) w
            ((n + v + (encVec y).length + 1) ^ c) ((n + v + (encVec y).length + 1) ^ c) ∧
          IsSepAnswer (convexHull ℝ (qCast '' V)) y w ∧
          w.length ≤ (n + v + (encVec y).length + 1) ^ c := by
  intro e
  obtain ⟨C,P,OM,prog,dlg,tiny⟩:=common
  obtain ⟨a,ha⟩:=scheduleBound P e
  obtain ⟨b,hb⟩:=lowClock P e
  let c:=max a b
  refine ⟨c,OM,?_⟩;intro n v V hV hne hv O hO y
  have lift {inp w : W} {t q z : ℕ} (run : ORunsWithin OM O inp w t q) (ht : t≤z) (hq : q≤z) :
      ORunsWithin OM O inp w z z := by
    obtain ⟨m,hm,r,k⟩:=run;exact ⟨m,hm.trans ht,r,fun j hj x hx h=>(k j hj x hx h).trans hq⟩
  match n with
  | 0 =>
    have belongs : qCast y ∈ convexHull ℝ (qCast '' V) := by
      obtain ⟨z,hz⟩:=hne
      have h : z=y := Subsingleton.elim _ _
      exact subset_convexHull ℝ _ ⟨z,hz,congrArg qCast h⟩
    refine ⟨[true],?_,Or.inl ⟨rfl,belongs⟩,Nat.one_le_pow _ _ (by omega)⟩
    cases v with
    | zero =>
      have Eq : problem 0 y=[false,false] := by simp [problem,encVec,show ExponomialAssortment.FPTAS.encodeNat 0=[false] by decide]
      have h : ORunsWithin OM O (problem 0 y) [true] 1 0 := by rw [Eq]; exact tiny O
      exact lift h (Nat.one_le_pow _ _ (by omega)) (Nat.zero_le _)
    | succ v =>
      have h:=zeroRun prog dlg (v+1) (by omega) y O
      let s:=0+(v+1)+(encVec y).length+1
      have bc : s^b ≤ s^c := Nat.pow_le_pow_right (by dsimp [s];omega) (le_max_right a b)
      let m:=(problem (v+1) y).length+(v+1)+1
      have hu : v+1 ≤ s := by dsimp [s];omega
      have hI:=inputSize (v+1) y s (by omega) hu (by dsimp [s];omega)
      have ht:=hb s m (by dsimp [s];omega) (by dsimp [m];omega)
      exact lift h (ht.1.trans bc) (Nat.zero_le _)
  | 1 =>
    let s:=1+v+(encVec y).length+1
    have bc : s^b ≤ s^c := Nat.pow_le_pow_right (by dsimp [s];omega) (le_max_right a b)
    obtain ⟨w,run,ok,hw⟩:=endpoints prog dlg O v _ (convex_convexHull ℝ _) (fun u=>(hO u).1) y
    have h:=hb s (lineS O v y) (by dsimp [s];omega) (lineBound e v O y (fun u=>(hO u).2))
    exact ⟨w,lift run (h.1.trans bc) (h.2.1.trans bc),ok,hw.trans (h.2.2.trans bc)⟩
  | n+2 =>
    let s:=n+2+v+(encVec y).length+1
    have ac : s^a ≤ s^c := Nat.pow_le_pow_right (by dsimp [s];omega) (le_max_left a b)
    obtain ⟨w,run,ok,hw⟩:=execute prog dlg e (by omega) v V hV hv O hO y
    have h:=ha v y (by omega)
    exact ⟨w,lift run (h.1.trans ac) (h.2.1.trans ac),ok,hw.trans (h.2.2.trans ac)⟩

end PackingPolarBits
end
end

open HMBinPacking
open ExponomialAssortment.FPTAS (encodeNat)
theorem solution :
    ∀ e : ℕ, ∃ (c : ℕ) (OM : OracleMachine),
      ∀ (n v : ℕ) (V : Set (Fin n → ℚ)), V.Finite → V.Nonempty →
      (∀ x ∈ Set.extremePoints ℝ (convexHull ℝ (qCast '' V)),
        ∃ q : Fin n → ℚ, qCast q = x ∧ (encVec q).length ≤ v) →
      ∀ O : List Bool → List Bool,
        (∀ u : Fin n → ℚ, IsOptAnswer (convexHull ℝ (qCast '' V)) u (O (encVec u)) ∧
          (O (encVec u)).length ≤ (n + v + (encVec u).length + 1) ^ e) →
        ∀ y : Fin n → ℚ, ∃ w : List Bool,
          ORunsWithin OM O (encodeNat n ++ encodeNat v ++ encVec y) w
            ((n + v + (encVec y).length + 1) ^ c) ((n + v + (encVec y).length + 1) ^ c) ∧
          IsSepAnswer (convexHull ℝ (qCast '' V)) y w ∧
          w.length ≤ (n + v + (encVec y).length + 1) ^ c := PackingPolarBits.packOptSep
