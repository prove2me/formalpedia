-- Prove2me | solution 1 for IntegerLattice.binary_ellipsoid_branch
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-27T19:38:54.484186+00:00
-- url     : https://prove2.me/submissions/877262fc-70b2-4426-8a21-34cf316faf39

import Mathlib
import Definitions.hex_85.hex_e4.Def_HMBinPacking_Encoding
import Definitions.hex_08.hex_69.Def_HMBinPacking_OutputsWithin
import Theorems.hex_a9.hex_2b.Thm_RationalEllipsoid_canonical_update_realizer
import Theorems.hex_80.hex_aa.Thm_EdgeSublinearMWIS_Main_realizer_native_program
import Theorems.hex_02.hex_6a.Thm_BinaryTM2_run_bitstack_procedure
import Theorems.hex_f7.hex_fe.Thm_BinaryTM2_compose_outputs_within
import Definitions.hex_ed.hex_95.Def_OAILP_QF_BitStackWords
import Definitions.hex_0f.hex_0f.Def_OAILP_QF_BitStackBasicProcedures
import Definitions.hex_fb.hex_fa.Def_HMBinPacking_Instance
import Definitions.hex_04.hex_93.Def_HMBinPacking_ILP
import Definitions.hex_d9.hex_3f.Def_HMBinPacking_Oracles
import Theorems.hex_19.hex_b5.Thm_BinaryTM2_run_dialogue_with_partial_subroutine
import Definitions.hex_37.hex_1d.Def_EdgeSublinearMWIS_Main_RationalEllipsoids
import Theorems.hex_bc.hex_b9.Thm_RationalMatrix_positive_definite_binary_inverse
import Theorems.hex_ea.hex_ca.Thm_LLLFactor_Reduction_binary_reduced_basis_and_clock
import Theorems.hex_8f.hex_c0.Thm_LLLFactor_RedBasis_prop_1_12
import Theorems.hex_b3.hex_ce.Thm_RationalQuadraticForm_binary_euclidean_approximation
import Theorems.hex_76.hex_44.Thm_LLLFactor_RedBasis_ineq_1_7
import Definitions.hex_f4.hex_9b.Def_EdgeSublinearMWIS_Main_BinaryOracleImplementation
import Theorems.hex_75.hex_38.Thm_RationalEllipsoid_rounded_cut_at_nearby_point

/-! Binary lattice branching for bounded integer feasibility. Native arithmetic and LLL proof components adapted from the Apache-2.0 Prove2Me EdgeSublinearMWIS and rational ellipsoid formalizations. -/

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

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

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

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped BigOperators Classical
open LLLFactor.RedBasis
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack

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

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
open LLLFactor.RedBasis
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack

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
end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack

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

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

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

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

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
theorem nonzeroCoordinate_polynomial : PolyBound nonzeroCoordinateRealizer := polynomial_comp
   (polynomial_comp (linear_polynomial (linear_pair linear_snd linear_fst)) (lookupList_polynomial signedZero)) wordNonzero_polynomial

theorem nonzeroIndices_polynomial : PolyBound nonzeroIndicesRealizer := polynomial_comp
   (polynomial_pair (polynomial_comp listLength_polynomial range_polynomial) (linear_polynomial linear_id))
   (filterEnvironment_polynomial nonzeroCoordinate_polynomial)

theorem findNonzero_polynomial : PolyBound findNonzeroRealizer := polynomial_comp
   nonzeroIndices_polynomial (linear_polynomial (linear_pair nonemptyNatList_linear headNat_linear))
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

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α β γ : Type} [Coding α] [Coding β] [Coding γ]
end EdgeSublinearMWIS.Main.RealizerBounds

namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α β γ : Type} [Coding α] [Coding β] [Coding γ]
end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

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

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical BigOperators
open LLLFactor.RedBasis Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.RawStack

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
end EdgeSublinearMWIS.Main.RawStack
end
end

section
noncomputable section

set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RawStack

theorem increment_value (L : List Bool) : value (increment L)=value L+1 := by
  induction L with
  | nil => rfl
  | cons b L ih => cases b <;> simp [increment,value,ih] <;> omega

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RawStack

theorem canonical_value_injective (A B : List Bool) (hA : trim A=A) (hB : trim B=B) (h : value A=value B) : A=B := by
   rw [canonical_eq_natBits A hA,canonical_eq_natBits B hB,h]

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RawStack

theorem capStep_first (b : Bool) (v c : ℕ) : (capStep (b,(v,c))).1≤ c := Nat.min_le_left _ _
 theorem capFold_second (L : List Bool) (v c : ℕ) :
     (L.foldl (fun s b => capStep (b,s)) (v,c)).2=c := by
   induction L generalizing v with
   | nil => rfl
   | cons b L ih => exact ih _
 theorem capFold_bound (L : List Bool) (v c : ℕ) :
     (L.foldl (fun s b => capStep (b,s)) (v,c)).1≤ v+c := by
   cases L with
   | nil => simp
   | cons b L =>
     have h (L : List Bool) (v : ℕ) (hv : v≤ c) : (L.foldl (fun s b => capStep (b,s)) (v,c)).1≤ c := by
       induction L generalizing v with
       | nil => exact hv
       | cons b L ih => exact ih _ (capStep_first b v c)
     exact (h L _ (capStep_first b v c)).trans (by omega)

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem nat_le_polynomial : PolyBound Realizer.le := by
   refine ⟨1000000001,2,by omega,?_⟩
   rintro ⟨a,b⟩
   have ht := Realizer.time_le_le a b
   have hbase : a+b+1≤ volume (a,b)+1 := by simp only [volume_pair,volume_nat]; omega
   have hp := Nat.pow_le_pow_left hbase 2
   have hv := volume_bool (decide (a≤ b))
   have hz : 1≤(volume (a,b)+1)^2 := one_le_pow₀ (by omega)
   constructor
   · exact ht.trans ((Nat.mul_le_mul_left 1000000000 hp).trans (Nat.mul_le_mul_right _ (by omega)))
   · change volume (decide (a≤ b))≤ _
     omega
 
 theorem min_polynomial : PolyBound minRealizer := by
   unfold minRealizer
   apply polynomial_congr
   exact polynomial_comp (polynomial_pair nat_le_polynomial (linear_polynomial linear_id))
     (polynomial_choose (linear_polynomial linear_fst) (linear_polynomial linear_snd))

theorem capStep_polynomial : PolyBound capStepRealizer := by
   have hc : PolyBound capCurrent := linear_polynomial (linear_comp linear_snd linear_fst)
   have hl : PolyBound capLimit := linear_polynomial (linear_comp linear_snd linear_snd)
   have hn : PolyBound capNext := by
     unfold capNext
     apply polynomial_congr
     exact polynomial_comp (polynomial_pair (polynomial_comp (polynomial_pair hc hc) BinaryGcd.nat_add_polynomial)
       (linear_polynomial (linear_comp linear_fst boolNat_linear))) BinaryGcd.nat_add_polynomial
   exact polynomial_pair (polynomial_comp (polynomial_pair hl hn) min_polynomial) hl

 theorem capFold_volume (L : List Bool) (v c : ℕ) :
     volume (L.foldl (fun s b => capStep (b,s)) (v,c))≤2*v+4*c+3 := by
   have h1 := capFold_bound L v c
   have h2 := capFold_second L v c
   change volume ((L.foldl (fun s b => capStep (b,s)) (v,c)).1,
     (L.foldl (fun s b => capStep (b,s)) (v,c)).2)≤ _
   simp only [volume_pair,volume_nat,h2]
   omega
 theorem cap_fold_polynomial : PolyBound capStepRealizer.fold := by
   obtain ⟨C,q,hC,hR⟩ := capStep_polynomial
   refine ⟨C*17^q+2010,q+2,by positivity,?_⟩
   rintro ⟨L,v,c⟩
   let z := volume (L,(v,c))+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hL := bits_length_volume L
   have hsmall : v+c+L.length+1≤ z := by dsimp [z]; simp only [volume_pair,volume_nat]; omega
   have hvol : ∀j,j≤ L.length → volume ((L.take j).foldl (fun s b => capStep (b,s)) (v,c))≤12*z := by
     intro j _
     have hh := capFold_volume (L.take j) v c
     omega
   have ht := bit_fold_envelope capStepRealizer C q (fun x => (hR x).1) L (v,c) z hz
     (by omega) (by dsimp [z]; simp only [volume_pair]; omega) hvol
   have hv := hvol L.length le_rfl
   rw [List.take_length] at hv
   have hp : z≤ z^(q+2) := by simpa only [pow_one] using Nat.pow_le_pow_right hz (by omega : 1≤ q+2)
   constructor
   · exact ht.trans (Nat.mul_le_mul_right _ (by omega))
   · change volume (L.foldl (fun s b => capStep (b,s)) (v,c))≤ _
     exact hv.trans ((Nat.mul_le_mul_left 12 hp).trans (Nat.mul_le_mul_right _ (by omega)))

theorem cappedValue_polynomial : PolyBound cappedValueRealizer :=
   polynomial_comp (polynomial_comp (polynomial_pair (polynomial_comp (linear_polynomial linear_fst) reverse_polynomial)
     (polynomial_pair (linear_polynomial (linear_constant (0 : ℕ))) (linear_polynomial linear_snd))) cap_fold_polynomial)
     (linear_polynomial linear_fst)

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem trim_volume (A : List Bool) : volume (trim A)≤ volume A := by
   induction A with
   | nil => rfl
   | cons b A ih =>
     by_cases ht : trim A=[]
     · cases b <;> simp [trim,ht,volume_cons] <;> have hh := volume_pos A <;> omega
     · simp only [trim,ht,if_false,volume_cons]
       omega
 theorem increment_volume (A : List Bool) : volume (increment A)≤ volume A+4 := by
   induction A with
   | nil => decide
   | cons b A ih => cases b <;> simp [increment,volume_cons] at * <;> omega

theorem nextWord_polynomial : PolyBound nextWordRealizer :=
   polynomial_comp (polynomial_comp (polynomial_pair (linear_polynomial linear_id)
     (linear_polynomial (linear_constant [true]))) word_polynomial) trim_polynomial

theorem nextWord_eq (A : List Bool) : nextWord A=trim (increment A) := by
   apply canonical_value_injective _ _ (nextWord_canonical A) (trim_idem _)
   rw [nextWord_value,trim_value,increment_value]
 theorem nextWord_volume (A : List Bool) : volume (nextWord A)≤ volume A+4 := by
   rw [nextWord_eq]
   exact (trim_volume _).trans (increment_volume A)

theorem naturalWord_polynomial : PolyBound naturalWordRealizer := by
   have hn : Linear (Realizer.nil : Realizer (fun _ : ℕ => ([] : List Bool))) :=
     linear_of _ 3 (by omega) (fun _ => by change 2≤ _; omega) (fun _ => by simp; omega)
   unfold naturalWordRealizer
   apply polynomial_congr
   exact polynomial_comp (polynomial_pair (linear_polynomial linear_id) (linear_polynomial hn))
     (polynomial_iterate nextWord_polynomial 4 nextWord_volume)
 
 theorem naturalCode_polynomial : PolyBound naturalCodeRealizer := by
   unfold naturalCodeRealizer
   apply polynomial_congr
   exact polynomial_comp naturalWord_polynomial prefix_polynomial

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem readNatural_polynomial : PolyBound readNaturalRealizer :=
   polynomial_pair (polynomial_comp (polynomial_pair (polynomial_comp readWord_polynomial (linear_polynomial linear_fst))
     (polynomial_comp BinaryGcd.wordLength_polynomial (linear_polynomial succ_linear))) cappedValue_polynomial)
     (polynomial_comp readWord_polynomial (linear_polynomial linear_snd))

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

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem unsignedInteger_linear : Linear unsignedIntegerRealizer :=
   linear_pair (linear_constant false) (linear_pair linear_id (linear_constant [true]))

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem naturalSignedWord_polynomial : PolyBound naturalSignedWordRealizer :=
   polynomial_comp naturalWord_polynomial (linear_polynomial unsignedInteger_linear)

end EdgeSublinearMWIS.Main.RawStack
end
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
lemma bitsEq (n : ℕ) : natBits n = n.bits := by
  have h : (fun b : Bool => (cond b (1:ℕ) 0 == 1)) = id := by funext b; cases b <;> rfl
  simp [natBits,Nat.digits_two_eq_bits,List.map_map,Function.comp_def,h]
lemma ratEq (x : ℚ) : EdgeSublinearMWIS.Main.encodeRat x = ExponomialAssortment.FPTAS.encodeRat x := by
  simp [EdgeSublinearMWIS.Main.encodeRat,EdgeSublinearMWIS.Main.encodeInt,EdgeSublinearMWIS.Main.encodeNat,
    ExponomialAssortment.FPTAS.encodeRat,ExponomialAssortment.FPTAS.encodeInt,ExponomialAssortment.FPTAS.encodeNat,bitsEq]
def Fast.join {A : Type} [Coding A] {f g : A→W} (p : Fast f) (q : Fast g) :
    Fast (fun x=>f x++g x) := (p.pairP q).thenP ⟨appendBits,appendBits_polynomial⟩
def Fast.pushBit {A : Type} [Coding A] {f : A→W} (p : Fast f) (b : Bool) : Fast (fun x=>b::f x) :=
  ((constP b).pairP p).thenP ⟨Realizer.cons,linear_polynomial linear_cons⟩
def quote (x : W) := x.flatMap (fun b=>[true,b])++[false]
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
def firstRat (w : W) := (readRational w).1
def readRatP : Fast firstRat := (⟨readRationalRealizer,readRational_polynomial⟩ : Fast readRational).thenP fstP
def rawLess (x : SignedWords×SignedWords) := rationalSign (canonicalSub x)
def ltP : Fast rawLess := (⟨canonicalSubRealizer,canonicalSub_polynomial⟩ : Fast canonicalSub).thenP signP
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
end PackingPolarBits
end
end

section
open OAI.ThreeMachine.StackCompiler OAI.ExactQuantumFactoring.BitStackProgram
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RealizerBounds EdgeSublinearMWIS.Main.RawStack PackingPolarBits
noncomputable section
namespace PackingCompiled
abbrev W := List Bool
end PackingCompiled
end
end

section
open OAI.ThreeMachine.StackCompiler
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open HMBinPacking PackingPolarBits
noncomputable section
namespace PackingInstanceTape
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
abbrev W := List Bool
abbrev en := ExponomialAssortment.FPTAS.encodeNat
abbrev er := ExponomialAssortment.FPTAS.encodeRat
def field := prefixBits
def afterNat (w : W) := (readWord w).2
def skipNs (n : ℕ) (w : W) := afterNat^[n] w
def atWord (w : W) (i : ℕ) := (readWord (skipNs i w)).1
def dropEnd (w rest : W) := (w.reverse.drop rest.length).reverse
abbrev Header := W×(ℕ×W)
abbrev Input := ℕ×(W×(W×(W×(W×(W×W)))))
-- d, binary capacity, start of item sizes, start of item counts, binary bin count, instance prefix, remaining input.
def parts (p : W×Header) : Input :=
  let sz:=p.2.2.2
  let mult:=skipNs p.2.2.1 sz
  let b:=readWord (skipNs p.2.2.1 mult)
  (p.2.2.1,(p.2.1,(sz,(mult,(b.1,(dropEnd p.1 b.2,b.2))))))
end PackingInstanceTape
end
end

section
open OAI.ThreeMachine.StackCompiler
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open HMBinPacking PackingPolarBits PackingInstanceTape
noncomputable section
namespace PackingResidueBits
set_option maxHeartbeats 600000
set_option maxRecDepth 5000

abbrev W := List Bool
end PackingResidueBits
end
end

section
open OAI.ThreeMachine.StackCompiler
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open HMBinPacking PackingPolarBits PackingInstanceTape
noncomputable section
namespace PackingResidueBits
set_option maxHeartbeats 600000
set_option maxRecDepth 5000

abbrev PP := PackingInstanceTape.Input
def dp : Fast (fun z : PP=>z.1) := fstP
def packingResidue (z : PP) := dropEnd z.2.2.2.2.2.2 (skipNs z.1 z.2.2.2.2.2.2)
def tailOf (z : PP) := skipNs z.1 z.2.2.2.2.2.2
def input (I : Instance) (r : Fin I.d→Fin I.d) (w : W) := encodeInstance I++encodeResidue r++w
end PackingResidueBits
end
end

section
open OAI.ThreeMachine.StackCompiler
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open HMBinPacking PackingPolarBits PackingInstanceTape
noncomputable section
namespace PackingResidueBits
set_option maxHeartbeats 600000
set_option maxRecDepth 5000

def point {d : ℕ} (r : Fin d→Fin d) (y : Fin d→ℕ) : Fin d→ℚ := fun i=>(((r i:ℕ)+d*y i:ℕ):ℚ)
end PackingResidueBits
end
end

section
open OAI.ThreeMachine.StackCompiler
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open HMBinPacking PackingPolarBits PackingInstanceTape
noncomputable section
namespace PackingResidueBits
set_option maxHeartbeats 600000
set_option maxRecDepth 5000

open OAI.ExactQuantumFactoring.BitStackProgram
end PackingResidueBits
end
end

section
open OAI.ThreeMachine.StackCompiler
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open HMBinPacking PackingPolarBits PackingInstanceTape
noncomputable section
open PackingResidueBits
namespace PackingResidueBranch
set_option maxHeartbeats 600000
set_option maxRecDepth 5000

abbrev W := List Bool
def bitNatVec (s : ℕ×W) : SignedVector :=
  (List.range s.1).map (fun i=>unsignedIntegerWord (atWord s.2 i))
def invalid (s : PP) :=
  let a:=bitNatVec (s.1,s.2.2.1)
  let b:=bitNatVec (s.1,s.2.2.2.2.2.2)
  rawLess (unsignedIntegerWord s.2.1,signedDot (a,b))
def rnum (z : PP) := z.1*(2*z.2.1.length+5)
def supplied (z : PP) := frame (z.2.2.2.2.2.1++packingResidue z) (en z.1++en (rnum z)++tailOf z)
def fake (n : ℕ) := false::((List.replicate n (er 0)).flatten++er (-1))
def start (z : PP) := if invalid z then true::fake z.1 else false::frame (supplied z) [true]
end PackingResidueBranch
end
end

section
open OAI.ThreeMachine.StackCompiler
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open HMBinPacking PackingPolarBits PackingInstanceTape
noncomputable section
namespace PackingFlatMachine
set_option maxHeartbeats 600000
set_option maxRecDepth 5000
abbrev W := List Bool
abbrev Triple := ℕ×(ℕ×ℕ)
def remStep (s : Triple) : Triple := if s.1 ≤ s.2.2+1 then (s.1,(s.2.1+1,0)) else (s.1,(s.2.1,s.2.2+1))
def qr (s : ℕ×ℕ) := (remStep^[s.2] (s.1,(0,0))).2
end PackingFlatMachine
end
end

section
open OAI.ThreeMachine.StackCompiler
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open HMBinPacking PackingPolarBits PackingInstanceTape
noncomputable section
namespace PackingFlatMachine
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

def mapRange {A B : Type} [Coding A] [Coding B] {n : A→ℕ} {f : ℕ×A→B}
    (pn : Fast n) (pf : Fast f) : Fast (fun a=>(List.range (n a)).map (fun i=>f (i,a))) :=
  ((pn.thenP (⟨Realizer.range,range_polynomial⟩ : Fast List.range)).pairP idP).thenP
    ⟨mapEnvironment pf.machine,polynomial_mapEnvironment pf.ok⟩
def look {A : Type} [Coding A] (fallback : A) : Fast (fun p : List A×ℕ=>(p.1.drop p.2).headD fallback) :=
  ⟨lookupList fallback,lookupList_polynomial fallback⟩
def natLeP : Fast (fun p : ℕ×ℕ=>decide (p.1 ≤ p.2)) := ⟨Realizer.le,nat_le_polynomial⟩
def succP : Fast Nat.succ := ⟨Realizer.succ,linear_polynomial succ_linear⟩
def wzero : SignedWords := codeWords (rationalCode 0)
def word (x : ℚ) : SignedWords := codeWords (rationalCode x)
def repr (s : SignedWords) (v : ℚ) : Prop := 0<value s.2.2 ∧ signedFractionValue s=v
theorem reprWord (q : ℚ) : repr (word q) q := by simpa [repr,word,←ratRead] using wordOK q
abbrev Strip := ℕ×(ℕ×(Bool×(ℕ×SignedVector)))
def cell (p : ℕ×Strip) : SignedWords :=
  let ij:=qr (p.2.2.1,p.1)
  if p.2.2.2.1 then (p.2.2.2.2.2.drop ij.1).headD wzero else
    if ij.2=p.2.2.2.2.1 then (p.2.2.2.2.2.drop ij.1).headD wzero else wzero
def expand (s : Strip) := (List.range (s.1*s.2.1)).map (fun t=>cell (t,s))
end PackingFlatMachine
end
end

section
open OAI.ThreeMachine.StackCompiler
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open HMBinPacking PackingPolarBits PackingInstanceTape
noncomputable section
namespace PackingFlatMachine
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

abbrev Desc := (Bool×ℕ)×(SignedVector×SignedWords)
abbrev Data := ℕ×(ℕ×SignedVector)
abbrev Check := Desc×Data
def dense (p : Check) := expand (p.2.1,(p.2.2.1,(p.1.1.1,(p.1.1.2,p.1.2.1))))
def cutOrNil (p : Check) :=
  let row:=dense p
  let rhs:=p.1.2.2
  if rawLess (rhs,signedDot (row,p.2.2.2)) then false::(serializeRow row++rationalBits rhs) else []
theorem wordOutput {s : SignedWords} {q : ℚ} (h : repr s q) : rationalBits s=er q := by
  rcases s with ⟨f,N,D⟩
  exact ((rationalBits_correct f N D h.1).trans (ratEq _)).trans (congrArg er h.2)
def firstNonempty (s : List W) := (s.filter (fun w=> !w.isEmpty)).headD []
def evaluate (s : List Desc×Data) := firstNonempty (s.1.map (fun c=>cutOrNil (c,s.2)))
end PackingFlatMachine
end
end

section
open OAI.ThreeMachine.StackCompiler
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open HMBinPacking PackingPolarBits PackingInstanceTape
noncomputable section
namespace PackingFlatMachine
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

def plusList {A B : Type} [Coding A] [Coding B] {f g : A→List B} (p : Fast f) (q : Fast g) :
    Fast (fun x=>f x++g x) := (p.pairP q).thenP ⟨appendList,appendList_polynomial⟩
end PackingFlatMachine
end
end

section
open OAI.ThreeMachine.StackCompiler
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open HMBinPacking PackingPolarBits PackingInstanceTape
noncomputable section
namespace PackingFlatMachine
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

def consOne {A : Type} [Coding A] : Fast (fun a : A=>[a]) :=
  (idP.pairP (constP [])).thenP ⟨Realizer.cons,linear_polynomial linear_cons⟩
end PackingFlatMachine
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

-- Solutions.GLSRationalRounding
noncomputable section
-- Adapted from https://github.com/EdouardBonnet/lax-109476/blob/0a042604c7ae1ef4cd9a4c7d82eb902f313d4864/proofs/Lax109476Proofs/RationalRounding.lean
-- Original work licensed under Apache-2.0; license retained at external-lp/LICENSE.

/-!
Computable rational rounding primitives with real error guarantees and grid
encoding bounds. These do not yet supply a RAM implementation.
-/

namespace EdgeSublinearMWIS.Main.GLS.RationalRounding

/- Reducing a grid rational can only reduce its numerator and denominator. -/
theorem grid_num_den_bound (k : ℤ) (D : ℕ) (hD : 0 < D) :
    ((k : ℚ) / D).num.natAbs ≤ k.natAbs ∧ ((k : ℚ) / D).den ≤ D := by
  obtain ⟨c, hnum, hden⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den k
    (d := (D : ℤ)) (by exact_mod_cast ne_of_gt hD)
  have hc : c ≠ 0 := by
    intro h
    rw [h, zero_mul] at hden
    have hDn : (D : ℤ) ≠ 0 := by exact_mod_cast ne_of_gt hD
    exact hDn hden
  have hcpos : 0 < c.natAbs := Int.natAbs_pos.mpr hc
  have hnumAbs : k.natAbs = c.natAbs * ((k : ℚ) / D).num.natAbs := by
    simpa only [Int.natAbs_mul, Int.cast_natCast] using congrArg Int.natAbs hnum
  have hdenAbs : D = c.natAbs * ((k : ℚ) / D).den := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast, Int.cast_natCast] using
      congrArg Int.natAbs hden
  constructor
  · calc
      _ ≤ c.natAbs * ((k : ℚ) / D).num.natAbs := Nat.le_mul_of_pos_left _ hcpos
      _ = _ := hnumAbs.symm
  · calc
      _ ≤ c.natAbs * ((k : ℚ) / D).den := Nat.le_mul_of_pos_left _ hcpos
      _ = _ := hdenAbs.symm

theorem sqrtUpper_bounds (q : ℚ) (hq : 0 ≤ q) (D : ℕ) (hD : 0 < D) :
    Real.sqrt (q : ℝ) ≤ (sqrtUpper q D : ℝ) ∧
      (sqrtUpper q D : ℝ) < Real.sqrt (q : ℝ) + 2 / (D : ℝ) := by
  let c := Nat.ceil (q * (D : ℚ) ^ 2)
  let s := Nat.sqrt c
  have hqR : (0 : ℝ) ≤ q := by exact_mod_cast hq
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hcl : (q : ℝ) * (D : ℝ) ^ 2 ≤ c := by
    have h : q * (D : ℚ) ^ 2 ≤ (c : ℚ) := Nat.le_ceil _
    have h' := (Rat.cast_le (K := ℝ)).mpr h
    simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast] using h'
  have hcu : (c : ℝ) < (q : ℝ) * (D : ℝ) ^ 2 + 1 := by
    have h : (c : ℚ) < q * (D : ℚ) ^ 2 + 1 :=
      Nat.ceil_lt_add_one (show (0 : ℚ) ≤ q * (D : ℚ) ^ 2 by positivity)
    have h' := (Rat.cast_lt (K := ℝ)).mpr h
    simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast,
      Rat.cast_one] using h'
  have hsl : (s : ℝ) ^ 2 ≤ c := by
    have h : s ^ 2 ≤ c := Nat.sqrt_le' c
    have h' := (Nat.cast_le (α := ℝ)).mpr h
    simpa only [Nat.cast_pow] using h'
  have hsu : (c : ℝ) < ((s : ℝ) + 1) ^ 2 := by
    have h : c < (s + 1) ^ 2 := Nat.lt_succ_sqrt' c
    have h' := (Nat.cast_lt (α := ℝ)).mpr h
    simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using h'
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hroot := Real.sq_sqrt hqR
  have hrootpos := Real.sqrt_nonneg (q : ℝ)
  have hsqr : (Real.sqrt (q : ℝ) * (D : ℝ)) ^ 2 = (q : ℝ) * (D : ℝ) ^ 2 := by
    rw [mul_pow, hroot]
  have hl : Real.sqrt (q : ℝ) * D ≤ (s : ℝ) + 1 := by
    have ht : 0 ≤ Real.sqrt (q : ℝ) * (D : ℝ) := mul_nonneg hrootpos (le_of_lt hDR)
    nlinarith only [hcl, hsu, hsqr, ht, hs]
  have hu : (s : ℝ) + 1 < Real.sqrt (q : ℝ) * D + 2 := by
    have ht : 0 ≤ Real.sqrt (q : ℝ) * (D : ℝ) := mul_nonneg hrootpos (le_of_lt hDR)
    nlinarith only [hsl, hcu, hsqr, ht, hs,
      sq_nonneg ((s : ℝ) - Real.sqrt (q : ℝ) * D)]
  have heq : (sqrtUpper q D : ℝ) = ((s : ℝ) + 1) / D := by
    simp [sqrtUpper, c, s]
  rw [heq]
  constructor
  · exact (le_div_iff₀ hDR).mpr hl
  · calc
      _ < (Real.sqrt (q : ℝ) * D + 2) / D :=
        (div_lt_div_iff_of_pos_right hDR).mpr hu
      _ = _ := by field_simp

end EdgeSublinearMWIS.Main.GLS.RationalRounding
end


-- Solutions.GLSCast
noncomputable section

namespace EdgeSublinearMWIS.Main.GLS.Cast

end EdgeSublinearMWIS.Main.GLS.Cast
end


-- Solutions.GLSDeterminantBounds
noncomputable section
-- Adapted from EdouardBonnet/lax-109476, commit0a042604c7ae1ef4cd9a4c7d82eb902f313d4864.
-- Apache-2.0; original license retained in external-lp/LICENSE.

open scoped BigOperators Matrix

namespace EdgeSublinearMWIS.Main.GLS.DeterminantBounds

/- Cancellation in an integer quotient never enlarges numerator or denominator. -/
end EdgeSublinearMWIS.Main.GLS.DeterminantBounds
end


-- Solutions.GLSEllipsoidStep
noncomputable section
-- Adapted from https://github.com/EdouardBonnet/lax-109476/blob/0a042604c7ae1ef4cd9a4c7d82eb902f313d4864/proofs/Lax109476Proofs/EllipsoidStep.lean
-- Original work licensed under Apache-2.0; license retained at external-lp/LICENSE.

/-!
Internal lemmas for the ellipsoid algorithm. These establish the normalized
central-cut matrix update, containment, and determinant shrink factor. They do not yet
establish a rounded rational algorithm or a RAM runtime bound.
-/

namespace EdgeSublinearMWIS.Main.GLS.EllipsoidStep

/- The updated ellipsoid contains the cut half of the original unit ball. -/
open Matrix

/- A rank-one contraction of the identity stays positive definite below unit weight. -/
end EdgeSublinearMWIS.Main.GLS.EllipsoidStep
end


-- Solutions.GLSEllipsoidRounding
noncomputable section
-- Adapted from https://github.com/EdouardBonnet/lax-109476/blob/0a042604c7ae1ef4cd9a4c7d82eb902f313d4864/proofs/Lax109476Proofs/EllipsoidRounding.lean
-- Original work licensed under Apache-2.0; license retained at external-lp/LICENSE.

/-!
Internal shape-rounding lemmas. Entrywise rounding needs a diagonal enlargement:
entrywise inequalities alone do not imply containment of ellipsoids.
-/

namespace EdgeSublinearMWIS.Main.GLS.EllipsoidRounding

open Matrix

/- Symmetry permits exchanging the arguments of the associated bilinear form. -/
end EdgeSublinearMWIS.Main.GLS.EllipsoidRounding
end


-- Solutions.GLSEllipsoidBounds
noncomputable section
-- Adapted from https://github.com/EdouardBonnet/lax-109476/blob/0a042604c7ae1ef4cd9a4c7d82eb902f313d4864/proofs/Lax109476Proofs/EllipsoidBounds.lean
-- Original work licensed under Apache-2.0; license retained at external-lp/LICENSE.

/-! Internal conditioning and precision bounds for general central-cut shapes. -/

namespace EdgeSublinearMWIS.Main.GLS.EllipsoidBounds

open Matrix EllipsoidRounding

/- Cauchy–Schwarz for the bilinear form of a positive definite real matrix. -/
end EdgeSublinearMWIS.Main.GLS.EllipsoidBounds
end


-- Solutions.GLSEllipsoidCenter
noncomputable section
-- Adapted from https://github.com/EdouardBonnet/lax-109476/blob/0a042604c7ae1ef4cd9a4c7d82eb902f313d4864/proofs/Lax109476Proofs/EllipsoidCenter.lean
-- Original work licensed under Apache-2.0; license retained at external-lp/LICENSE.

/-! Computable center updates and their error in the new ellipsoid's metric. -/

namespace EdgeSublinearMWIS.Main.GLS.EllipsoidCenter

open Matrix EllipsoidRounding EllipsoidBounds
open EdgeSublinearMWIS.Main.GLS.Cast

/- The inverse-form length of the direction in which the center is moved. -/
end EdgeSublinearMWIS.Main.GLS.EllipsoidCenter
end


-- Solutions.GLSEllipsoidPrecision
noncomputable section
-- Adapted from https://github.com/EdouardBonnet/lax-109476/blob/0a042604c7ae1ef4cd9a4c7d82eb902f313d4864/proofs/Lax109476Proofs/EllipsoidPrecision.lean
-- Original work licensed under Apache-2.0; license retained at external-lp/LICENSE.

/-! A uniform dyadic grid for both parts of the rational center update. -/

namespace EdgeSublinearMWIS.Main.GLS.EllipsoidPrecision

open Matrix EllipsoidRounding EllipsoidBounds EllipsoidCenter
open EdgeSublinearMWIS.Main.GLS.Cast

end EdgeSublinearMWIS.Main.GLS.EllipsoidPrecision
end


-- Solutions.GLSEllipsoidDeterminant
noncomputable section
-- Adapted from https://github.com/EdouardBonnet/lax-109476/blob/0a042604c7ae1ef4cd9a4c7d82eb902f313d4864/proofs/Lax109476Proofs/EllipsoidDeterminant.lean
-- Original work licensed under Apache-2.0; license retained at external-lp/LICENSE.

/-! Determinant bounds from quadratic-form comparison, used for rounded updates. -/

namespace EdgeSublinearMWIS.Main.GLS.EllipsoidDeterminant

open Matrix EllipsoidRounding

/- A uniform form upper bound bounds each eigenvalue, without choosing coordinates. -/
end EdgeSublinearMWIS.Main.GLS.EllipsoidDeterminant
end


-- Solutions.GLSEllipsoidIteration
noncomputable section
-- Adapted from https://github.com/EdouardBonnet/lax-109476/blob/0a042604c7ae1ef4cd9a4c7d82eb902f313d4864/proofs/Lax109476Proofs/EllipsoidIteration.lean
-- Original work licensed under Apache-2.0; license retained at external-lp/LICENSE.

/-! Conditioning and determinant shrinkage of the same rational stored update. -/

namespace EdgeSublinearMWIS.Main.GLS.EllipsoidIteration

open Matrix EllipsoidRounding EllipsoidBounds EllipsoidCenter EllipsoidPrecision
open EllipsoidDeterminant EdgeSublinearMWIS.Main.GLS.Cast

theorem stepAccuracy_pos (n : ℕ) : 0 < stepAccuracy n := by
  unfold stepAccuracy
  positivity

/- The chosen accuracy leaves enough determinant contraction for rounding. -/
end EdgeSublinearMWIS.Main.GLS.EllipsoidIteration
end
end

section
open Finset Matrix
open EdgeSublinearMWIS.Main.GLS.EllipsoidRounding
noncomputable section
namespace PackingRationalMetric
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℚ
def energy {n : ℕ} (A : Mat n) (x : Fin n→ℝ) : ℝ := x ⬝ᵥ (realShape A *ᵥ x)
def remainder {n : ℕ} (A : Mat (n+1)) : Mat n :=
  fun i j => A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0
def pivotRow {n : ℕ} (A : Mat (n+1)) (x : Fin n→ℝ) : ℝ :=
  ∑ j,(A 0 j.succ:ℝ)*x j
def tailEnergy {n : ℕ} (A : Mat (n+1)) (x : Fin n→ℝ) :=
  ∑ i,x i*(∑ j,(A i.succ j.succ:ℝ)*x j)
theorem splitEnergy {n : ℕ} (A : Mat (n+1)) (hs : A.IsSymm) (t : ℝ) (x : Fin n→ℝ) :
    energy A (Fin.cons t x)=(A 0 0:ℝ)*t^2+2*t*pivotRow A x+tailEnergy A x :=by
  have row (i : Fin (n+1)) : (realShape A *ᵥ Fin.cons t x) i=(A i 0:ℝ)*t+∑ j,(A i j.succ:ℝ)*x j :=by
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,realShape]
  have cross : (∑ i,x i*((A i.succ 0:ℝ)*t))=t*pivotRow A x :=by
    simp only [pivotRow,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hs.apply i.succ 0];ring
  unfold energy
  rw [dotProduct, Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,row,mul_add,Finset.sum_add_distrib,cross]
  unfold pivotRow tailEnergy
  ring
theorem remainderEnergy {n : ℕ} (A : Mat (n+1)) (hs : A.IsSymm) (x : Fin n→ℝ) :
    energy (remainder A) x=tailEnergy A x-pivotRow A x^2/(A 0 0:ℝ) :=by
  have row (i : Fin n) : (realShape (remainder A) *ᵥ x) i=
      (∑ j,(A i.succ j.succ:ℝ)*x j)-(A i.succ 0:ℝ)/(A 0 0:ℝ)*pivotRow A x :=by
    simp only [Matrix.mulVec,dotProduct,realShape,remainder,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,sub_mul,Finset.sum_sub_distrib,pivotRow,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl;intro j _;ring
  have cross : (∑ i,x i*((A i.succ 0:ℝ)/(A 0 0:ℝ)*pivotRow A x))=pivotRow A x^2/(A 0 0:ℝ) :=by
    calc
      _ = (∑ i,(A 0 i.succ:ℝ)*x i)*(pivotRow A x/(A 0 0:ℝ)) :=by
        rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro i _;rw [hs.apply i.succ 0];ring
      _ = _ :=by change pivotRow A x*(pivotRow A x/(A 0 0:ℝ))=_;ring
  unfold energy;rw [dotProduct];simp only [row,mul_sub,Finset.sum_sub_distrib,cross,tailEnergy]
theorem completeSquare {n : ℕ} (A : Mat (n+1)) (hs : A.IsSymm) (h : 0 < A 0 0) (t : ℝ) (x : Fin n→ℝ) :
    energy A (Fin.cons t x)=(A 0 0:ℝ)*(t+pivotRow A x/(A 0 0:ℝ))^2+energy (remainder A) x :=by
  rw [splitEnergy A hs,remainderEnergy A hs]
  have ne : (A 0 0:ℝ)≠0 :=by exact_mod_cast h.ne'
  field_simp;ring
def positive {n : ℕ} (A : Mat n) := ∀ x : Fin n→ℝ,x ≠ 0 → 0 < energy A x
theorem pivotPositive {n : ℕ} (A : Mat (n+1)) (pos : positive A) : 0 < A 0 0 :=by
  let x : Fin (n+1)→ℝ :=Fin.cons (1:ℝ) (0 : Fin n→ℝ)
  have nz : x ≠ 0 :=by intro h;have hh:=congrFun h 0;norm_num [x] at hh
  have hh:=pos x nz
  change 0 < Fin.cons (1:ℝ) (0 : Fin n→ℝ) ⬝ᵥ (realShape A *ᵥ Fin.cons (1:ℝ) (0 : Fin n→ℝ)) at hh
  simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,realShape] using hh
theorem remainderPositive {n : ℕ} (A : Mat (n+1)) (hs : A.IsSymm) (pos : positive A) :
    (remainder A).IsSymm ∧ positive (remainder A) :=by
  refine ⟨Matrix.IsSymm.ext (fun i j=>?_),?_⟩
  · change A j.succ i.succ-A j.succ 0*A 0 i.succ/A 0 0=A i.succ j.succ-A i.succ 0*A 0 j.succ/A 0 0
    rw [hs.apply j.succ i.succ,hs.apply j.succ 0,hs.apply i.succ 0];ring
  · intro x hx
    let t:=-(pivotRow A x/(A 0 0:ℝ))
    have nz : (Fin.cons t x : Fin (n+1)→ℝ) ≠ 0 :=by
      intro h;apply hx;funext i;have hh:=congrFun h i.succ;simpa using hh
    have hh:=pos _ nz
    rw [completeSquare A hs (pivotPositive A pos)] at hh
    simpa [t] using hh
end PackingRationalMetric
end
end

section
open Finset Matrix
open EdgeSublinearMWIS.Main.GLS EllipsoidRounding RationalRounding
noncomputable section
namespace PackingRationalMetric
def root (q : ℚ) : ℚ := sqrtUpper q (2*q.den)
theorem rootBounds (q : ℚ) (h : 0 < q) : (q:ℝ) ≤ (root q:ℝ)^2 ∧ (root q:ℝ)^2 ≤ 4*(q:ℝ) :=by
  have qR : (0:ℝ) < q :=by exact_mod_cast h
  have d : (0:ℝ) < q.den :=by exact_mod_cast q.den_pos
  have d1 : 1 ≤ (q.den:ℝ) :=by exact_mod_cast q.den_pos
  have a : (1:ℤ) ≤ q.num :=Rat.num_pos.mpr h
  have aR : (1:ℝ) ≤ q.num :=by exact_mod_cast a
  have rep : (q.num:ℝ)/(q.den:ℝ)=(q:ℝ) :=by exact_mod_cast q.num_div_den
  have qd : 1 ≤ (q:ℝ)*(q.den:ℝ) :=by rw [←(div_eq_iff d.ne').mp rep];exact aR
  have qd2 : 1 ≤ (q:ℝ)*(q.den:ℝ)^2 :=by
    calc
      _ ≤ (q:ℝ)*(q.den:ℝ)*(q.den:ℝ) :=one_le_mul_of_one_le_of_one_le qd d1
      _ = _ :=by ring
  have base : 1/(q.den:ℝ) ≤ Real.sqrt (q:ℝ) :=by
    apply (div_le_iff₀ d).2
    have sqr:=Real.sq_sqrt qR.le
    have t : 1 ≤ (Real.sqrt (q:ℝ)*(q.den:ℝ))^2 :=by rwa [mul_pow,sqr]
    have t0 : 0 ≤ Real.sqrt (q:ℝ)*(q.den:ℝ) :=by positivity
    nlinarith only [t,t0]
  have est:=sqrtUpper_bounds q h.le (2*q.den) (Nat.mul_pos (by decide) q.den_pos)
  have err : 2/((2*q.den:ℕ):ℝ)=1/(q.den:ℝ) :=by push_cast;ring
  rw [err] at est
  have r0:=Real.sqrt_nonneg (q:ℝ)
  have r1 : Real.sqrt (q:ℝ) ≤ (root q:ℝ) :=est.1
  have r2 : (root q:ℝ) ≤ 2*Real.sqrt (q:ℝ) :=by change (sqrtUpper q (2*q.den):ℝ) ≤ _;linarith only [est.2,base]
  have s:=Real.sq_sqrt qR.le
  constructor
  · calc _ = Real.sqrt (q:ℝ)^2 :=s.symm
         _ ≤ _ :=pow_le_pow_left₀ r0 r1 _
  · calc _ ≤ (2*Real.sqrt (q:ℝ))^2 :=pow_le_pow_left₀ (r0.trans r1) r2 _
         _ = _ :=by rw [mul_pow,s];ring

def firstLine {n : ℕ} (A : Mat (n+1)) : Fin (n+1)→ℚ :=
  Fin.cons (root (A 0 0)) (fun j=>root (A 0 0)*A 0 j.succ/A 0 0)
def approximate : (n : ℕ)→ Mat n→ Mat n
  | 0,_=>0
  | n+1,A=>Fin.cons (firstLine A) (fun i=>Fin.cons 0 (approximate n (remainder A) i))
theorem firstEvaluation {n : ℕ} (A : Mat (n+1)) (t : ℝ) (x : Fin n→ℝ) :
    (∑ j,(firstLine A j:ℝ)*(Fin.cons t x : Fin (n+1)→ℝ) j)=(root (A 0 0):ℝ)*(t+pivotRow A x/(A 0 0:ℝ)) :=by
  rw [Fin.sum_univ_succ]
  simp only [firstLine,Fin.cons_zero,Fin.cons_succ,Rat.cast_mul,Rat.cast_div,pivotRow,mul_add]
  congr 1
  rw [Finset.sum_div,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro j _;ring
theorem rowNorm {n : ℕ} (A : Mat (n+1)) (t : ℝ) (x : Fin n→ℝ) :
    ∑ i,((realShape (approximate (n+1) A) *ᵥ Fin.cons t x) i)^2=
    ((root (A 0 0):ℝ)*(t+pivotRow A x/(A 0 0:ℝ)))^2+
      ∑ i,((realShape (approximate n (remainder A)) *ᵥ x) i)^2 :=by
  rw [Fin.sum_univ_succ]
  have zero : ((realShape (approximate (n+1) A)) *ᵥ Fin.cons t x) 0= (root (A 0 0):ℝ)*(t+pivotRow A x/(A 0 0:ℝ)) :=by
    simpa only [Matrix.mulVec,dotProduct,approximate,realShape,Fin.cons_zero] using firstEvaluation A t x
  rw [zero]
  congr 1;apply Finset.sum_congr rfl;intro i _
  simp [Matrix.mulVec,dotProduct,realShape,approximate,Fin.sum_univ_succ]
theorem comparison (n : ℕ) (A : Mat n) (hs : A.IsSymm) (pos : positive A) (x : Fin n→ℝ) :
    energy A x ≤ ∑ i,((realShape (approximate n A) *ᵥ x) i)^2 ∧
      (∑ i,((realShape (approximate n A) *ᵥ x) i)^2) ≤ 4*energy A x :=by
  induction n with
  | zero=>simp [energy,dotProduct]
  | succ n ih=>
    have eq : x=Fin.cons (x 0) (fun j=>x j.succ) :=by ext i;refine Fin.cases ?_ (fun j=>?_) i <;> simp
    let v:=fun j : Fin n=>x j.succ
    have h:=remainderPositive A hs pos
    obtain ⟨lo,hi⟩:=ih (remainder A) h.1 h.2 v
    have pivot:=pivotPositive A pos
    obtain ⟨sl,su⟩:=rootBounds (A 0 0) pivot
    have l:=mul_le_mul_of_nonneg_right sl (sq_nonneg (x 0+pivotRow A v/(A 0 0:ℝ)))
    have u:=mul_le_mul_of_nonneg_right su (sq_nonneg (x 0+pivotRow A v/(A 0 0:ℝ)))
    change x=Fin.cons (x 0) v at eq
    constructor
    · rw [eq,rowNorm,completeSquare A hs pivot,mul_pow]
      exact add_le_add l lo
    · rw [eq,rowNorm,completeSquare A hs pivot,mul_pow]
      linarith only [u,hi]
end PackingRationalMetric
end
end

section
noncomputable section
open EdgeSublinearMWIS.Main.GLS.RationalRounding
namespace PackingRationalMetric
def Fits (s : ℕ) (q : ℚ) : Prop := q.num.natAbs ≤ 2^s ∧ q.den ≤ 2^s
theorem widen {s t : ℕ} {q : ℚ} (h : Fits s q) (st : s ≤ t) : Fits t q :=
  ⟨h.1.trans (Nat.pow_le_pow_right (by decide) st),h.2.trans (Nat.pow_le_pow_right (by decide) st)⟩
theorem quotientFits (s : ℕ) (z : ℤ) (d : ℕ) (hd : 0 < d) (hn : z.natAbs ≤ 2^s) (hb : d ≤ 2^s) :
    Fits s ((z:ℚ)/(d:ℚ)) :=by
  have h:=grid_num_den_bound z d hd
  exact ⟨h.1.trans hn,h.2.trans hb⟩
theorem productFits {s t : ℕ} {q r : ℚ} (hq : Fits s q) (hr : Fits t r) : Fits (s+t) (q*r) :=by
  let D:=q.den*r.den
  have e : (q.num*r.num:ℤ)/((D:ℕ):ℚ)=q*r :=by
    push_cast;dsimp [D];push_cast;rw [←div_mul_div_comm,q.num_div_den,r.num_div_den]
  rw [←e]
  apply quotientFits _ _ _ (Nat.mul_pos q.den_pos r.den_pos)
  · rw [Int.natAbs_mul,pow_add];exact Nat.mul_le_mul hq.1 hr.1
  · rw [pow_add];exact Nat.mul_le_mul hq.2 hr.2
theorem minusFits {s t : ℕ} {q r : ℚ} (hq : Fits s q) (hr : Fits t r) : Fits (s+t+1) (q-r) :=by
  let z:=q.num*(r.den:ℤ)-r.num*(q.den:ℤ)
  let d:=q.den*r.den
  have dQ : 0 < (q.den:ℚ) :=by exact_mod_cast q.den_pos
  have dR : 0 < (r.den:ℚ) :=by exact_mod_cast r.den_pos
  have e : (z:ℚ)/(d:ℚ)=q-r :=by
    calc
      _ = (q.num:ℚ)/q.den-(r.num:ℚ)/r.den :=by dsimp [z,d];push_cast;field_simp
      _ = _ :=by rw [q.num_div_den,r.num_div_den]
  rw [←e]
  apply quotientFits _ _ _ (Nat.mul_pos q.den_pos r.den_pos)
  · have triangle:=Int.natAbs_sub_le (q.num*r.den) (r.num*q.den)
    simp only [Int.natAbs_mul,Int.natAbs_natCast] at triangle
    have u:=Nat.mul_le_mul hq.1 hr.2
    have v:=Nat.mul_le_mul hr.1 hq.2
    change (q.num*(r.den:ℤ)-r.num*(q.den:ℤ)).natAbs ≤ _
    rw [pow_succ,pow_add,Nat.mul_comm (2^t) (2^s)] at *
    omega
  · change q.den*r.den ≤ _;rw [pow_succ,pow_add]
    have b:=Nat.mul_le_mul hq.2 hr.2;omega
end PackingRationalMetric
end
end

section
-- Solutions.IntegerRootStep
noncomputable section

set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.IntegerRoot
 
end EdgeSublinearMWIS.Main.IntegerRoot
end


-- Solutions.BinaryRootStep
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem difference_length_le (A B : List Bool) : (BinarySubtract.difference A B).length≤ A.length := by
   have hv : value (BinarySubtract.difference A B)<2^A.length :=
     (by rw [BinarySubtract.difference_value]; exact (Nat.sub_le _ _).trans_lt (value_lt A))
   have hh := trim_length_of_lt _ _ hv
   rwa [difference_canonical] at hh

theorem rootNextRemainder_linear : Linear rootNextRemainderRealizer := linear_comp
   (linear_pair (linear_comp linear_fst linear_fst) (linear_comp (linear_pair (linear_comp linear_fst linear_snd) (linear_comp linear_snd linear_snd)) linear_cons)) linear_cons
 theorem rootTrial_linear : Linear rootTrialRealizer := linear_comp
   (linear_pair (linear_constant true) (linear_comp (linear_pair (linear_constant false) (linear_comp linear_snd linear_fst)) linear_cons)) linear_cons
 
 
 theorem rootTakeBit_polynomial : PolyBound rootTakeBitRealizer := polynomial_comp
   (polynomial_comp (linear_polynomial (linear_pair rootNextRemainder_linear rootTrial_linear)) BinarySubtract.less_polynomial) (linear_polynomial linear_not)
 
 theorem rootDifference_polynomial : PolyBound rootDifferenceRealizer := polynomial_comp
   (linear_polynomial (linear_pair rootNextRemainder_linear rootTrial_linear)) BinarySubtract.difference_polynomial
 
 
 theorem rootWordStep_polynomial : PolyBound rootWordStepRealizer := polynomial_pair
   (polynomial_comp (polynomial_pair rootTakeBit_polynomial (linear_polynomial (linear_comp linear_snd linear_fst))) (linear_polynomial linear_cons))
   (polynomial_comp (polynomial_pair rootTakeBit_polynomial (linear_polynomial linear_id))
     (polynomial_choose rootDifference_polynomial (linear_polynomial rootNextRemainder_linear)))
 theorem rootWordStep_length (s : RootStepWords) :
     (rootWordStep s).1.length+(rootWordStep s).2.length≤ s.2.1.length+s.2.2.length+3 := by
   have hh := difference_length_le (rootNextRemainder s) (rootTrial s)
   unfold rootWordStep
   split_ifs <;> simp only [List.length_cons,rootNextRemainder] at hh ⊢ <;> omega
end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.BinaryPairs
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem quarterFull_linear : Linear quarterFull := linear_pair (linear_constant false)
   (linear_pair (linear_constant false) (linear_comp (linear_pair
     (linear_pair (linear_comp (linear_comp linear_snd linear_snd) linear_fst) linear_fst)
     (linear_comp (linear_comp linear_snd linear_snd) linear_snd)) linear_cons))
 theorem quarterHalf_linear : Linear quarterHalf := linear_pair (linear_constant true)
   (linear_pair linear_fst (linear_comp (linear_comp linear_snd linear_snd) linear_snd))
 
 theorem quarterStep_linear : Linear quarterStepRealizer := by
   unfold quarterStepRealizer
   apply linear_congr
   exact linear_comp (linear_pair (linear_comp linear_snd linear_fst) linear_id) (linear_choose quarterFull_linear quarterHalf_linear)
 theorem quarterStep_volume (s : Bool×QuarterState) : volume (quarterStep s)≤ volume s.2+12 := by
   rcases s with ⟨b,w,c,acc⟩
   cases b <;> cases w <;> cases c <;> simp [quarterStep,volume_pair,volume_cons] <;> omega
 theorem quarterFold_volume (L : List Bool) (s : QuarterState) :
     volume (L.foldl (fun s b => quarterStep (b,s)) s)≤ volume s+12*L.length := by
   induction L generalizing s with
   | nil => simp
   | cons b L ih =>
     rw [List.foldl_cons]
     have hi := ih (quarterStep (b,s))
     have hs := quarterStep_volume (b,s)
     change volume (quarterStep (b,s))≤ volume s+12 at hs
     simp only [List.length_cons]
     omega
 theorem quarterFold_polynomial : PolyBound quarterStepRealizer.fold := by
   apply polynomial_fold_bounded (linear_polynomial quarterStep_linear) 13
   intro L s j hj
   have hh := quarterFold_volume (L.take j) s
   have hl := length_volume L
   simp only [List.length_take] at hh
   simp only [volume_pair]
   omega
 
 
 theorem quarterFinish_linear : Linear quarterFinishRealizer := by
   unfold quarterFinishRealizer
   apply linear_congr
   exact linear_comp (linear_pair linear_fst linear_id)
     (linear_choose (linear_comp (linear_pair (linear_pair (linear_comp linear_snd linear_fst) (linear_constant false))
       (linear_comp linear_snd linear_snd)) linear_cons) (linear_comp linear_snd linear_snd))
 
 
 theorem quarterPairs_polynomial : PolyBound quarterPairsRealizer := polynomial_comp
   (polynomial_comp (linear_polynomial (linear_pair linear_id (linear_constant (false,(false,([] : List (Bool×Bool))))))) quarterFold_polynomial)
   (linear_polynomial quarterFinish_linear)
 
end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.BinaryRoot
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 
 theorem rootWordFold_length (L : List (Bool×Bool)) (s : RootWords) :
     (rootWordFold L s).1.length+(rootWordFold L s).2.length≤ s.1.length+s.2.length+3*L.length := by
   induction L generalizing s with
   | nil => simp [rootWordFold]
   | cons d L ih =>
     change (rootWordFold L (rootWordStep (d,s))).1.length+(rootWordFold L (rootWordStep (d,s))).2.length≤ _
     have hi := ih (rootWordStep (d,s))
     have hs := rootWordStep_length (d,s)
     change (rootWordStep (d,s)).1.length+(rootWordStep (d,s)).2.length≤ s.1.length+s.2.length+3 at hs
     simp only [List.length_cons]
     omega
 theorem rootWordFold_polynomial : PolyBound rootWordStepRealizer.fold := by
   apply polynomial_fold_bounded rootWordStep_polynomial 20
   intro L s j hj
   let t := rootWordFold (L.take j) s
   have hlen := rootWordFold_length (L.take j) s
   change t.1.length+t.2.length≤ s.1.length+s.2.length+3*(L.take j).length at hlen
   have ht1 := BinaryAdder.volume_bits t.1
   have ht2 := BinaryAdder.volume_bits t.2
   have htv : volume t=volume t.1+volume t.2+1 := by cases t;exact volume_pair _ _
   have hs1 := bits_length_volume s.1
   have hs2 := bits_length_volume s.2
   have hsv : volume s=volume s.1+volume s.2+1 := by cases s;exact volume_pair _ _
   have hL := length_volume L
   change volume t≤20*(volume (L,s)+1)
   simp only [volume_pair,List.length_take] at hlen ⊢
   omega
 
 theorem integerRootWord_polynomial : PolyBound integerRootWordRealizer := polynomial_comp
   (polynomial_comp (polynomial_comp (polynomial_pair quarterPairs_polynomial (linear_polynomial (linear_constant (([] : List Bool),([] : List Bool)))))
     rootWordFold_polynomial) (linear_polynomial linear_fst)) trim_polynomial
end EdgeSublinearMWIS.Main.RawStack
end
end

section
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine
noncomputable section
namespace PackingNativeMetric
set_option maxHeartbeats 800000
def normalize (a : SignedWords) :=firstRat (rationalBits a)
def normalizeP : Fast normalize :=(⟨rationalBitsRealizer,rationalBits_polynomial⟩ : Fast rationalBits).thenP readRatP
theorem normalizeEq {a : SignedWords} {q : ℚ} (h : repr a q) : normalize a=word q :=by
  unfold normalize;rw [wordOutput h];exact ratRead q
def mulQ (a : SignedWords×SignedWords) :=normalize (canonicalMul a)
def subQ (a : SignedWords×SignedWords) :=normalize (canonicalSub a)
def divQ (a : SignedWords×SignedWords) :=normalize (canonicalDiv a)
def mulP : Fast mulQ :=(⟨canonicalMulRealizer,canonicalMul_polynomial⟩ : Fast canonicalMul).thenP normalizeP
def subP : Fast subQ :=(⟨canonicalSubRealizer,canonicalSub_polynomial⟩ : Fast canonicalSub).thenP normalizeP
def divP : Fast divQ :=(⟨canonicalDivRealizer,canonicalDiv_polynomial⟩ : Fast canonicalDiv).thenP normalizeP
theorem mulEq (a b : ℚ) : mulQ (word a,word b)=word (a*b) :=by
  apply normalizeEq
  have ha:=reprWord a;have hb:=reprWord b
  exact ⟨canonicalMul_denpos _ _ ha.1 hb.1,by rw [canonicalMul_value _ _ ha.1 hb.1,ha.2,hb.2]⟩
theorem divEq (a b : ℚ) (h : 0 < b) : divQ (word a,word b)=word (a/b) :=by
  apply normalizeEq
  have ha:=reprWord a;have hb:=reprWord b
  have nz : 0 < value (word b).2.1 :=by
    change 0 < value (natBits b.num.natAbs)
    rw [value_natBits];exact Int.natAbs_pos.mpr (Rat.num_pos.mpr h).ne'
  exact ⟨canonicalDiv_denpos _ _ ha.1 nz,by rw [canonicalDiv_value _ _ ha.1 nz,ha.2,hb.2]⟩

def rawRoot (a : SignedWords) : SignedWords :=
  (false,(sumWords (integerRootWord (false::false::multiply a.2.1 a.2.2)) [true],false::a.2.2))
def rootCode (a : SignedWords) :=normalize (rawRoot a)
def rootP : Fast rootCode :=by
  let prod : Fast (fun a : SignedWords=>multiply a.2.1 a.2.2) :=sndP.thenP ⟨multiplyRealizer,multiply_polynomial⟩
  let sq:=((prod.pushBit false).pushBit false).thenP (⟨integerRootWordRealizer,integerRootWord_polynomial⟩ : Fast integerRootWord)
  let num:=(sq.pairP (constP [true])).thenP (⟨sumWordsRealizer,sumWords_polynomial⟩ : Fast (fun p : List Bool×List Bool=>sumWords p.1 p.2))
  let den : Fast (fun a : SignedWords=>false::a.2.2) :=(sndP.thenP sndP).pushBit false
  exact ((constP false).pairP (num.pairP den)).thenP normalizeP
end PackingNativeMetric
end
end

section
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine PackingRationalMetric
noncomputable section
namespace PackingNativeMetric
set_option maxHeartbeats 700000
attribute [local irreducible] mulQ subQ divQ rootCode
def matrixCode {n : ℕ} (A : Mat n) : SignedMatrix :=List.ofFn fun i=>List.ofFn fun j=>word (A i j)
def entry (M : SignedMatrix) (i j : ℕ) :=(((M.drop i).headD []).drop j).headD wzero
def listSize {α : Type} [Coding α] : Fast (fun xs : List α=>xs.length) :=⟨listLength,listLength_polynomial⟩
def remaining : Fast (fun M : SignedMatrix=>M.length.pred) :=listSize.thenP ⟨Realizer.pred,linear_polynomial natPred_linear⟩
def entryP {α : Type} [Coding α] {m : α→SignedMatrix} {i j : α→ℕ} (pm : Fast m) (pi : Fast i) (pj : Fast j) :
    Fast (fun x=>entry (m x) (i x) (j x)) :=((((pm.pairP pi).thenP (look [])).pairP pj).thenP (look wzero))
def pivot (M : SignedMatrix) :=entry M 0 0
def pivotP : Fast pivot :=entryP idP (constP 0) (constP 0)
def firstWords (M : SignedMatrix) :=(List.range M.length).map fun j=>divQ (mulQ (rootCode (pivot M),entry M 0 j),pivot M)
def firstWordsP : Fast firstWords :=by
  let p : Fast (fun s : ℕ×SignedMatrix=>pivot s.2) :=sndP.thenP pivotP
  let a : Fast (fun s : ℕ×SignedMatrix=>entry s.2 0 s.1) :=entryP sndP (constP 0) fstP
  let b : Fast (fun s : ℕ×SignedMatrix=>mulQ (rootCode (pivot s.2),entry s.2 0 s.1)) :=((p.thenP rootP).pairP a).thenP mulP
  exact mapRange (listSize (α:=SignedVector)) ((b.pairP p).thenP divP)
def innerEntry (M : SignedMatrix) (i j : ℕ) :=subQ (entry M (i+1) (j+1),
  divQ (mulQ (entry M (i+1) 0,entry M 0 (j+1)),pivot M))
def remainingWords (M : SignedMatrix) :=
  (List.range M.length.pred).map fun i=>(List.range M.length.pred).map fun j=>innerEntry M i j
def remainingP : Fast remainingWords :=by
  let m : Fast (fun s : ℕ×(ℕ×SignedMatrix)=>s.2.2) :=sndP.thenP sndP
  let i : Fast (fun s : ℕ×(ℕ×SignedMatrix)=>s.2.1+1) :=(sndP.thenP fstP).thenP succP
  let j : Fast (fun s : ℕ×(ℕ×SignedMatrix)=>s.1+1) :=fstP.thenP succP
  let product:=((entryP m i (constP 0)).pairP (entryP m (constP 0) j)).thenP mulP
  let value:=((entryP m i j).pairP ((product.pairP (m.thenP pivotP)).thenP divP)).thenP subP
  exact mapRange remaining (mapRange (sndP.thenP remaining) value)
abbrev MetricState :=SignedMatrix×SignedMatrix
def step (s : MetricState) : MetricState :=
  (remainingWords s.1,s.2++[List.replicate s.2.length wzero++firstWords s.1])
def nextP : Fast step :=by
  let pad : Fast (fun s : MetricState=>List.replicate s.2.length wzero) :=
    (((sndP.thenP listSize).pairP (constP wzero)).thenP ⟨replicateList,replicateList_polynomial⟩)
  let row:=plusList pad (fstP.thenP firstWordsP)
  exact (fstP.thenP remainingP).pairP (plusList sndP (row.thenP consOne))
theorem fromRange {n : ℕ} {α : Type} (f : ℕ→α) (g : Fin n→α) (h : ∀ i : Fin n,f i=g i) :
    (List.range n).map f=List.ofFn g :=by
  apply List.ext_getElem (by simp);intro i hi hj;simp [h ⟨i,by simpa using hj⟩]
def compute (M : SignedMatrix) :=(step^[M.length] (M,[])).2
def initial : Realizer (fun M : SignedMatrix=>(M.length,(M,([] : SignedMatrix)))) :=
  (listSize (α:=SignedVector)).machine.pair (Realizer.id.pair (Realizer.constant ([] : SignedMatrix)))
def engine : Realizer compute :=(initial.comp nextP.machine.iterate).comp Realizer.snd
end PackingNativeMetric
end
end

section
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine PackingRationalMetric
noncomputable section
namespace PackingNativeMetric
def smallRows (d B : ℕ) (M : SignedMatrix) : Prop :=
  M.length ≤ d ∧ ∀ row∈M,row.length ≤ d ∧ ∀ a∈row,∃ q : ℚ,a=word q ∧ Fits B q
theorem codedSmall {n d B : ℕ} (A : Mat n) (hn : n ≤ d) (size : ∀ i j,Fits B (A i j)) : smallRows d B (matrixCode A) :=by
  refine ⟨by simpa [matrixCode] using hn,?_⟩
  intro row hr;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hr
  refine ⟨by simpa using hn,?_⟩;intro a ha;obtain ⟨j,rfl⟩:=List.mem_ofFn.mp ha
  exact ⟨_,rfl,size i j⟩
theorem wordVolume {B : ℕ} {q : ℚ} (h : Fits B q) : volume (word q) ≤ 16*(B+2) :=by
  have sz (a : ℕ) (ha : a ≤ 2^B) : (natBits a).length ≤ B+1 :=by
    rw [bitsEq,Nat.size_eq_bits_len]
    apply Nat.size_le.mpr
    have hpos : 0 < 2^B :=by positivity
    exact ha.trans_lt (by rw [pow_succ];omega)
  have n:=BinaryAdder.volume_bits (natBits q.num.natAbs)
  have d:=BinaryAdder.volume_bits (natBits q.den)
  have b : volume (word q).1 ≤ 3 :=volume_bool _
  have ns:=sz _ h.1;have ds:=sz _ h.2
  simp only [word,codeWords,rationalCode,volume_pair] at b ⊢;omega
def cells (d B : ℕ) :=d*(d*(16*(B+2)+1)+2)+1
theorem rowsVolume {d B : ℕ} {M : SignedMatrix} (h : smallRows d B M) : volume M ≤ cells d B :=by
  have r (v : SignedVector) (hw : v∈M) : volume v ≤ d*(16*(B+2)+1)+1 :=by
    have e:=h.2 v hw
    refine (volume_list_le v (16*(B+2)) ?_).trans ?_
    · intro a ha;obtain ⟨q,rfl,b⟩:=e.2 a ha;exact wordVolume b
    · gcongr;exact e.1
  have v:=volume_list_le M _ r
  exact v.trans (by unfold cells;gcongr;exact h.1)
end PackingNativeMetric
end
end

section
-- Solutions.PolynomialFoldPower
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α β : Type} [Coding α] [Coding β]

 theorem polynomial_fold_power {f : α×β → β} {R : Realizer f}
     (hR : PolyBound R) (E r : ℕ)
     (hV : ∀ (xs : List α) b j,j≤ xs.length →
       volume ((xs.take j).foldl (fun b a => f (a,b)) b)≤ E*(volume (xs,b)+1)^r) :
     PolyBound R.fold := by
   obtain ⟨C,q,hC,hR⟩ := hR
   let F := C*(E+3)^q
   let u := (r+1)*q
   let e := u+r+2
   refine ⟨F+100*E+200,e,by dsimp [F]; positivity,?_⟩
   rintro ⟨xs,b⟩
   let z := volume (xs,b)+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hlen : xs.length≤ z := by have hh:=length_volume xs; dsimp [z]; simp only [volume_pair]; omega
   have hxs : volume xs≤ z := by dsimp [z]; simp only [volume_pair]; omega
   have hv (j : ℕ) (hj : j≤ xs.length) : volume ((xs.take j).foldl (fun b a => f (a,b)) b)≤ E*z^r := hV xs b j hj
   have hzr : z≤ z^(r+1) := by simpa only [pow_one] using Nat.pow_le_pow_right hz (by omega : 1≤ r+1)
   have hrr : z^r≤ z^(r+1) := Nat.pow_le_pow_right hz (by omega)
   have hone : 1≤ z^(r+1) := one_le_pow₀ hz
   have ht (j : ℕ) (hj : j< xs.length) : R.time (xs[j],(xs.take j).foldl (fun b a => f (a,b)) b)≤ F*z^u := by
     have ha := volume_mem_le (List.getElem_mem hj)
     have hb := hv j hj.le
     have hbase : volume (xs[j],(xs.take j).foldl (fun b a => f (a,b)) b)+1≤(E+3)*z^(r+1) := by
       simp only [volume_pair]
       nlinarith
     have hh := ((hR _).1).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hbase q))
     simpa only [F,u,mul_pow,← pow_mul,Nat.mul_assoc] using hh
   have hh := fold_prefix_bound R xs b (F*z^u) (E*z^r) hv ht
   have hcopy : volume xs+2*(E*z^r)+1≤(2*E+2)*z^(r+1) := by nlinarith
   have hm := Nat.mul_le_mul hlen (Nat.add_le_add_left (Nat.mul_le_mul_left 20 hcopy) (F*z^u))
   have heq : z*(F*z^u+20*((2*E+2)*z^(r+1)))=
       F*z^(u+1)+(40*E+40)*z^(r+2) := by simp only [pow_succ]; ring
   rw [heq] at hm
   have hp1 : z^(u+1)≤ z^e := Nat.pow_le_pow_right hz (by dsimp [e]; omega)
   have hp2 : z^(r+2)≤ z^e := Nat.pow_le_pow_right hz (by dsimp [e]; omega)
   have hpr : z^r≤ z^e := Nat.pow_le_pow_right hz (by dsimp [e]; omega)
   have hp : z≤ z^e := by simpa only [pow_one] using Nat.pow_le_pow_right hz (by dsimp [e]; omega : 1≤ e)
   have htime := Nat.mul_le_mul_left F hp1
   have hcopies := Nat.mul_le_mul_left (40*E+40) hp2
   constructor
   · rw [Realizer.time_fold]
     change 2*volume (xs,b)+6+Realizer.foldTime R b xs≤(F+100*E+200)*z^e
     have hinput : volume (xs,b)+1=z := rfl
     nlinarith only [hh,hm,htime,hcopies,hp,hinput,hz]
   · change volume (xs.foldl (fun b a => f (a,b)) b)≤ _
     have hv' := hv xs.length le_rfl
     rw [List.take_length] at hv'
     have hout := hv'.trans (Nat.mul_le_mul_left E hpr)
     exact hout.trans (Nat.mul_le_mul_right _ (show E≤ F+100*E+200 by omega))
end EdgeSublinearMWIS.Main.RealizerBounds
end


-- Solutions.BinaryWordProduct
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem productWordStep_polynomial : PolyBound productWordStepRealizer := multiply_polynomial
 theorem productWordFold_length (xs : List (List Bool)) (b : List Bool) :
     (xs.foldl (fun b a => productWordStep (a,b)) b).length≤ b.length+(xs.map List.length).sum := by
   induction xs generalizing b with
   | nil => simp
   | cons a xs ih =>
     rw [List.foldl_cons]
     have hh := ih (productWordStep (a,b))
     have hm := multiply_length a b
     simp only [List.map_cons,List.sum_cons]
     exact hh.trans (by dsimp [productWordStep]; omega)
 theorem productWordFold_polynomial : PolyBound productWordStepRealizer.fold := by
   apply polynomial_fold_power productWordStep_polynomial 10 1
   intro xs b j hj
   clear hj
   have hs : (xs.map List.length).sum≤ volume xs := by
     induction xs with
     | nil => simp
     | cons a xs ih =>
       simp only [List.map_cons,List.sum_cons,volume_cons]
       have ha := bits_length_volume a
       omega
   have hsum : ((xs.take j).map List.length).sum≤(xs.map List.length).sum := by
     rw [List.map_take]
     have he : (((xs.map List.length).take j)++((xs.map List.length).drop j)).sum=
         ((xs.map List.length).take j).sum+((xs.map List.length).drop j).sum := List.sum_append
     rw [List.take_append_drop] at he
     omega
   have hh := productWordFold_length (xs.take j) b
   have hv := BinaryAdder.volume_bits ((xs.take j).foldl (fun b a => productWordStep (a,b)) b)
   have hb := bits_length_volume b
   simp only [pow_one,volume_pair]
   omega
 
 
 theorem wordProduct_polynomial : PolyBound wordProductRealizer :=
   polynomial_comp (polynomial_pair (linear_polynomial linear_id) (linear_polynomial (linear_constant [true]))) productWordFold_polynomial
 theorem wordProduct_value (xs : List (List Bool)) : value (wordProduct xs)=(xs.map value).prod := by
   have h (xs : List (List Bool)) (b : List Bool) :
       value (xs.foldl (fun b a => productWordStep (a,b)) b)=value b*(xs.map value).prod := by
     induction xs generalizing b with
     | nil => simp
     | cons a xs ih =>
       rw [List.foldl_cons,ih]
       simp only [productWordStep,multiply_value,List.map_cons,List.prod_cons]
       ring
   simpa [wordProduct,value] using h xs [true]

end EdgeSublinearMWIS.Main.RawStack
end
end

section
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine PackingNativeMetric
noncomputable section
namespace PackingNativeMatrices
abbrev rectangle {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℚ) : SignedMatrix := List.ofFn fun i=>List.ofFn fun j=>word (A i j)
abbrev vec {k : ℕ} (v : Fin k→ℚ) : SignedVector := List.ofFn fun j=>word (v j)
theorem repVec {k : ℕ} (v : Fin k→ℚ) : Rep (vec v) v :=
  ⟨_,rfl,fun i=>(reprWord _).1,fun i=>congrArg (fun r : ℚ => (r : ℝ)) (reprWord (v i)).2⟩
theorem repMatrix {k : ℕ} (A : Matrix (Fin k) (Fin k) ℚ) : RepresentsMatrix (rectangle A) A :=
  ⟨_,rfl,fun i=>repVec (A i)⟩
def maps {α β : Type} [Coding α] [Coding β] {f : α→β} (p : Fast f) : Fast (List.map f) :=⟨mapList p.machine,polynomial_mapList p.ok⟩
def env {α β γ : Type} [Coding α] [Coding β] [Coding γ] {f : α×β→γ} (p : Fast f) :
    Fast (fun s : List α×β=>s.1.map (fun a=>f (a,s.2))) :=⟨mapEnvironment p.machine,polynomial_mapEnvironment p.ok⟩
def normalized (M : SignedMatrix) :=M.map (List.map normalize)
def normP : Fast normalized :=maps (maps normalizeP)
theorem normVec {n : ℕ} (row : SignedVector) (v : Fin n→ℚ) (rep : Rep row v) : row.map normalize=vec v :=by
  obtain ⟨a,rfl,pos,val'⟩:=rep;rw [List.map_ofFn];congr 1;funext j
  exact normalizeEq ⟨pos j,Rat.cast_injective (α:=ℝ) (val' j)⟩
theorem normMat {n : ℕ} (rows : SignedMatrix) (A : Matrix (Fin n) (Fin n) ℚ) (rep : RepresentsMatrix rows A) :
    normalized rows=rectangle A :=by
  obtain ⟨r,rfl,h⟩:=rep
  unfold normalized;rw [List.map_ofFn];congr 1;funext j;exact normVec _ _ (h j)
def column (s : ℕ×SignedMatrix) :=s.2.map fun row=>(row.drop s.1).headD wzero
def columnP : Fast column :=(sndP.pairP fstP).thenP (env (look wzero))
def transpose (s : ℕ×SignedMatrix) :=(List.range s.1).map fun j=>column (j,s.2)
def transposeP : Fast transpose :=mapRange fstP ((fstP.pairP (sndP.thenP sndP)).thenP columnP)
theorem transEq {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℚ) : transpose (k,rectangle A)=rectangle A.transpose :=by
  unfold transpose;apply fromRange;intro j
  simp [column,rectangle,List.headD_eq_head?_getD,List.head?_drop,Function.comp_def,Matrix.transpose_apply]
def dot (s : SignedVector×SignedVector) :=normalize (signedDot s)
def dotP : Fast dot :=(⟨signedDotRealizer,signedDot_polynomial⟩ : Fast signedDot).thenP normalizeP
theorem dotEq {n : ℕ} (a b : Fin n→ℚ) : dot (vec a,vec b)=word (a ⬝ᵥ b) :=normalizeEq (dotRep (repVec a) (repVec b))
def cross (s : SignedMatrix×SignedMatrix) :=s.1.map fun r=>s.2.map fun c=>dot (r,c)
def crossP : Fast cross :=env ((sndP.pairP fstP).thenP (env ((sndP.pairP fstP).thenP dotP)))
def mul (s : ℕ×(SignedMatrix×SignedMatrix)) :=cross (s.2.1,transpose (s.1,s.2.2))
def mulP : Fast mul :=((sndP.thenP fstP).pairP ((fstP.pairP (sndP.thenP sndP)).thenP transposeP)).thenP crossP
theorem mulEq {n k j : ℕ} (A : Matrix (Fin n) (Fin k) ℚ) (B : Matrix (Fin k) (Fin j) ℚ) :
    mul (j,rectangle A,rectangle B)=rectangle (A*B) :=by
  unfold mul;rw [transEq];unfold cross rectangle;rw [List.map_ofFn]
  congr 1;funext i;dsimp only [Function.comp_def];rw [List.map_ofFn]
  congr 1;funext j;exact dotEq _ _
def denominators (M : SignedMatrix) :=wordProduct (M.flatMap fun r=>r.map fun w=>w.2.2)
def densP : Fast denominators :=
  (((maps (maps (sndP.thenP sndP))).thenP (⟨flattenList,flattenList_polynomial⟩ : Fast (List.flatten (α:=List Bool)))).thenP ⟨wordProductRealizer,wordProduct_polynomial⟩)
theorem densEq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    value (denominators (rectangle A))=InverseMath.matrixDen A :=by
  simp [denominators,wordProduct_value,rectangle,word,codeWords,rationalCode,InverseMath.matrixDen,List.flatMap_def,List.prod_ofFn,value_natBits,Function.comp_def]
def naturalWord (w : List Bool) :=normalize (unsignedIntegerWord w)
def naturalP : Fast naturalWord :=(⟨unsignedIntegerRealizer,linear_polynomial unsignedInteger_linear⟩ : Fast unsignedIntegerWord).thenP normalizeP
theorem naturalEq (w : List Bool) : naturalWord w=word (value w:ℚ) :=normalizeEq ⟨unsignedInteger_den _,unsignedInteger_value _⟩
def scale (s : SignedMatrix×SignedWords) :=s.1.map fun r=>r.map fun w=>PackingNativeMetric.mulQ (w,s.2)
def scaleP : Fast scale :=env (env PackingNativeMetric.mulP)
theorem scaleEq {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℚ) (v : ℚ) : scale (rectangle A,word v)=rectangle (v • A) :=by
  unfold scale rectangle;rw [List.map_ofFn];congr 1;funext i;dsimp only [Function.comp_def];rw [List.map_ofFn];congr 1;funext j
  change PackingNativeMetric.mulQ (word (A i j),word v)=word (v*(A i j))
  rw [PackingNativeMetric.mulEq];exact congrArg word (mul_comm _ _)
def clear (M : SignedMatrix) :=scale (M,naturalWord (denominators M))
def clearP : Fast clear :=(idP.pairP (densP.thenP naturalP)).thenP scaleP
theorem clearEq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    clear (rectangle A)=rectangle ((InverseMath.matrixDen A:ℚ) • A) :=by
  unfold clear;rw [naturalEq,densEq,scaleEq]
end PackingNativeMatrices
end
end

section
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds
noncomputable section
namespace PackingUniformClock
universe u
variable {ι : Type u}
def Bound (L t : ι→ℕ) :=∃ P : Polynomial ℕ,∀ i,t i ≤ P.eval (L i)
namespace Bound
variable {L t s : ι→ℕ}
theorem input (L : ι→ℕ) : Bound L L :=⟨Polynomial.X,by simp⟩
theorem const (L : ι→ℕ) (k : ℕ) : Bound L (fun _=>k) :=⟨Polynomial.C k,by simp⟩
theorem of_le (h : Bound L t) {s : ι→ℕ} (le : ∀ i,s i≤t i) : Bound L s :=by
  obtain ⟨P,p⟩:=h;exact ⟨P,fun i=>(le i).trans (p i)⟩
theorem add (h : Bound L t) (k : Bound L s) : Bound L (fun i=>t i+s i) :=by
  obtain ⟨P,p⟩:=h;obtain ⟨Q,q⟩:=k;exact ⟨P+Q,fun i=>by rw [Polynomial.eval_add];exact Nat.add_le_add (p i) (q i)⟩
theorem mul (h : Bound L t) (k : Bound L s) : Bound L (fun i=>t i*s i) :=by
  obtain ⟨P,p⟩:=h;obtain ⟨Q,q⟩:=k;exact ⟨P*Q,fun i=>by rw [Polynomial.eval_mul];exact Nat.mul_le_mul (p i) (q i)⟩
theorem pow (h : Bound L t) (k : ℕ) : Bound L (fun i=>t i^k) :=by
  obtain ⟨P,p⟩:=h;exact ⟨P^k,fun i=>by rw [Polynomial.eval_pow];exact Nat.pow_le_pow_left (p i) k⟩
theorem poly (h : Bound L t) (P : Polynomial ℕ) : Bound L (fun i=>P.eval (t i)) :=by
  obtain ⟨Q,q⟩:=h;refine ⟨P.comp Q,fun i=>?_⟩
  rw [Polynomial.eval_comp]
  induction P using Polynomial.induction_on' with
  | add p r hp hr=>simp only [Polynomial.eval_add];exact Nat.add_le_add hp hr
  | monomial n b=>simp only [Polynomial.eval_monomial];exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (q i) _)
end Bound
variable {α β γ : Type} [Coding α] [Coding β] [Coding γ]
def Runs {f : α→β} (R : Realizer f) (x : ι→α) (L : ι→ℕ) :=Bound L (fun i=>R.time (x i)) ∧ Bound L (fun i=>volume (f (x i)))
namespace Runs
theorem poly {f : α→β} {R : Realizer f} (r : PolyBound R) (x : ι→α) (L : ι→ℕ)
    (v : Bound L (fun i=>volume (x i))) : Runs R x L :=by
  obtain ⟨C,e,_,clk⟩:=r
  have bound:= (Bound.const L C).mul ((v.add (Bound.const L 1)).pow e)
  exact ⟨bound.of_le (fun i=>(clk (x i)).1),bound.of_le (fun i=>(clk (x i)).2)⟩
theorem comp {f : α→β} {g : β→γ} {R : Realizer f} {S : Realizer g} {x : ι→α} {L : ι→ℕ}
    (a : Runs R x L) (b : Runs S (fun i=>f (x i)) L) : Runs (R.comp S) x L :=by
  refine ⟨?_,b.2⟩
  apply ((a.1.add b.1).add ((Bound.const L 10).mul (a.2.add (Bound.const L 1)))).of_le
  intro i;rw [Realizer.time_comp]
theorem pair {f : α→β} {g : α→γ} {R : Realizer f} {S : Realizer g} {x : ι→α} {L : ι→ℕ}
    (v : Bound L (fun i=>volume (x i))) (a : Runs R x L) (b : Runs S x L) : Runs (R.pair S) x L :=by
  constructor
  · apply ((a.1.add b.1).add ((Bound.const L 20).mul (((v.add a.2).add b.2).add (Bound.const L 1)))).of_le
    intro i;rw [Realizer.time_pair]
  · apply ((a.2.add b.2).add (Bound.const L 1)).of_le
    intro i;rw [volume_pair]
theorem combine {f : α→β} {R : Realizer f} {x : ι→α} {L : ι→ℕ} (r : Runs R x L) :
    ∃ P : Polynomial ℕ,∀ i,R.time (x i) ≤ P.eval (L i) ∧ volume (f (x i)) ≤ P.eval (L i) :=by
  obtain ⟨⟨A,a⟩,⟨B,b⟩⟩:=r
  exact ⟨A+B,fun i=>by rw [Polynomial.eval_add];constructor <;> [exact (a i).trans (Nat.le_add_right _ _);exact (b i).trans (Nat.le_add_left _ _)]⟩
end Runs
end PackingUniformClock
end
end

section
open Matrix Finset OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine PackingNativeMetric PackingNativeMatrices PackingRationalMetric PackingUniformClock
noncomputable section
namespace PackingNativeInverse
set_option maxHeartbeats 850000
set_option maxRecDepth 6000
abbrev MatQ (n : ℕ) := Matrix (Fin n) (Fin n) ℚ
abbrev Height {m n : ℕ} (s : ℕ) (A : Matrix (Fin m) (Fin n) ℚ) := ∀ i j,Fits s (A i j)
theorem negFits {t : ℕ} {r : ℚ} (h : Fits t r) : Fits t (-r) :=by simpa [Fits] using h
theorem plusFits {s t : ℕ} {q r : ℚ} (h : Fits s q) (k : Fits t r) : Fits (s+t+1) (q+r) :=by
  simpa only [sub_neg_eq_add] using minusFits h (negFits k)
theorem sumFits {ι : Type} (S : Finset ι) (f : ι→ℚ) (b : ℕ) (h : ∀ i∈S,Fits b (f i)) :
    Fits (S.card*(b+1)) (∑ i∈S,f i) :=by
  classical
  induction S using Finset.induction_on with
  | empty=>simp [Fits]
  | @insert i S hi ih=>
    rw [Finset.card_insert_of_notMem hi,Finset.sum_insert hi]
    have e:=plusFits (h i (Finset.mem_insert_self ..)) (ih (fun j m=>h j (Finset.mem_insert_of_mem m)))
    convert e using 1 <;> ring
theorem dotFits {n s t : ℕ} {a b : Fin n→ℚ} (h : ∀ i,Fits s (a i)) (k : ∀ i,Fits t (b i)) :
    Fits (n*(s+t+1)) (a ⬝ᵥ b) :=by
  simpa only [Finset.card_univ,Fintype.card_fin,dotProduct] using sumFits univ (fun i=>a i*b i) (s+t) (fun i _=>productFits (h i) (k i))
theorem mulHeight {m n k s t : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (B : Matrix (Fin n) (Fin k) ℚ) (a : Height s A) (b : Height t B) :
    Height (n*(s+t+1)) (A*B) :=fun i j=>dotFits (a i) (fun l=>b l j)
def trans (M : SignedMatrix) := transpose (M.length,M)
def transP : Fast trans :=(listSize.pairP idP).thenP transposeP
def product (s : SignedMatrix×SignedMatrix) := PackingNativeMatrices.mul (s.2.length,s.1,s.2)
def productP : Fast product :=((sndP.thenP listSize).pairP idP).thenP PackingNativeMatrices.mulP
theorem transExact {n : ℕ} (A : MatQ n) : trans (rectangle A)=rectangle A.transpose :=by
  unfold trans;simp only [rectangle,List.length_ofFn];exact transEq A
theorem productExact {n : ℕ} (A B : MatQ n) : product (rectangle A,rectangle B)=rectangle (A*B) :=by
  unfold product;simp only [rectangle,List.length_ofFn];exact PackingNativeMatrices.mulEq A B
def gram (M : SignedMatrix) :=product (trans M,M)
def gramP : Fast gram :=(transP.pairP idP).thenP productP
theorem gramExact {n : ℕ} (A : MatQ n) : gram (rectangle A)=rectangle (A.transpose*A) :=by unfold gram;rw [transExact,productExact]
abbrev RealM {n : ℕ} (M : MatQ n) :=(Rat.castHom ℝ).mapMatrix M
theorem gramPositive {n : ℕ} (A : MatQ n) (h : IsUnit A.det) : (InverseMath.castMatrix (A.transpose*A)).PosDef :=by
  have d : IsUnit (RealM A).det :=by rw [←RingHom.map_det];exact h.map _
  have pos:=Matrix.PosDef.conjTranspose_mul_self (RealM A) (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr d))
  change (RealM (A.transpose*A)).PosDef
  rw [show RealM (A.transpose*A)=(RealM A).transpose*RealM A from map_mul ((Rat.castHom ℝ).mapMatrix) A.transpose A]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using pos
def ihgt (n H : ℕ) :=n*n*H+n*n+((n*n+1)*H)*n
def symInv (M : SignedMatrix) :=normalized (matrixInverseWords M)
def symR : Realizer symInv :=matrixInverseWordsRealizer.comp PackingNativeMatrices.normP.machine
attribute [local irreducible] matrixInverseWords matrixInverseWordsRealizer
theorem symExact {n s : ℕ} (A : MatQ n) (pd : (InverseMath.castMatrix A).PosDef) (h : Height s A) :
    symInv (rectangle A)=rectangle A⁻¹ ∧ Height (ihgt n s) A⁻¹ :=by
  obtain ⟨_,_,_,th⟩:=RationalMatrix.positive_definite_binary_inverse
  obtain ⟨_,_,rep,_,ht⟩:=th _ _ A (rectangle A) (repMatrix A) pd h
  exact ⟨normMat _ _ rep,ht⟩
theorem symCost {ι : Type} (L n s : ι→ℕ) (A : ∀ i,MatQ (n i)) (pd : ∀ i,(InverseMath.castMatrix (A i)).PosDef) (h : ∀ i, Height (s i) (A i))
    (v : Bound L (fun i=>volume (rectangle (A i)))) (nb : Bound L n) (sb : Bound L s) :
    Runs symR (fun i=>rectangle (A i)) L :=by
  obtain ⟨C,e,_,th⟩:=RationalMatrix.positive_definite_binary_inverse
  have bound:=(Bound.const L C).mul ((((v.add nb).add sb).add (Bound.const L 4)).pow e)
  have core : Runs matrixInverseWordsRealizer (fun i=>rectangle (A i)) L :=by
    have all i:=th _ _ (A i) (rectangle (A i)) (repMatrix _) (pd i) (h i)
    exact ⟨bound.of_le (fun i=>(all i).1),bound.of_le (fun i=>(all i).2.1)⟩
  exact core.comp (Runs.poly PackingNativeMatrices.normP.ok _ L core.2)
def inverse (M : SignedMatrix) :=product (symInv (gram M),trans M)
def engine : Realizer inverse :=((gramP.machine.comp symR).pair transP.machine).comp productP.machine
def inverseHeight (n s : ℕ) :=n*(ihgt n (n*(s+s+1))+s+1)
theorem inverseExact {n s : ℕ} (A : MatQ n) (d : IsUnit A.det) (h : Height s A) :
    inverse (rectangle A)=rectangle A⁻¹ ∧ Height (inverseHeight n s) A⁻¹ :=by
  have g:=mulHeight A.transpose A (fun i j=>h j i) h
  have dat:=symExact (A.transpose*A) (gramPositive A d) g
  have unit : IsUnit A.transpose.det := by simpa using d
  have eq : (A.transpose*A)⁻¹*A.transpose=A⁻¹ :=by rw [Matrix.mul_inv_rev,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ unit,Matrix.mul_one]
  constructor
  · unfold inverse;rw [gramExact,dat.1,transExact,productExact,eq]
  · rw [←eq];exact mulHeight _ _ dat.2 (fun i j=>h j i)
theorem inverseCost {ι : Type} (L n s : ι→ℕ) (A : ∀ i,MatQ (n i)) (d : ∀ i,IsUnit (A i).det) (h : ∀ i,Height (s i) (A i))
    (v : Bound L (fun i=>volume (rectangle (A i)))) (nb : Bound L n) (sb : Bound L s) :
    Runs engine (fun i=>rectangle (A i)) L :=by
  have g:=Runs.poly gramP.ok _ L v
  have s':=nb.mul ((sb.add sb).add (Bound.const L 1))
  have vol : Bound L (fun i=>volume (rectangle ((A i).transpose*A i))) :=by simpa only [gramExact] using g.2
  have c:=symCost L n _ (fun i=>(A i).transpose*A i) (fun i=>gramPositive _ (d i))
    (fun i=>mulHeight _ _ (fun j k=>h i k j) (h i)) vol nb s'
  have rc : Runs symR (fun i=>gram (rectangle (A i))) L :=by simpa only [gramExact] using c
  have a:=(g.comp rc).pair v (Runs.poly transP.ok _ L v)
  exact a.comp (Runs.poly productP.ok _ L a.2)
end PackingNativeInverse
end
end

section
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine PackingNativeMetric PackingNativeMatrices PackingUniformClock
open EdgeSublinearMWIS.Main.LLLBounds LLLFactor.RedBasis
noncomputable section
namespace PackingDecodedLattice
set_option maxHeartbeats 600000
 theorem capFold_value (L : List Bool) (v c : ℕ) (hv : v≤ c) :
     (L.foldl (fun s b => capStep (b,s)) (v,c)).1=min c (value L.reverse+2^L.length*v) := by
   induction L generalizing v with
   | nil => simp only [List.foldl_nil,List.reverse_nil,value,List.length_nil,pow_zero,Nat.one_mul,Nat.zero_add,Nat.min_eq_right hv]
   | cons b L ih =>
     rw [List.foldl_cons]
     change (L.foldl (fun s b => capStep (b,s)) (min c (2*v+b.toNat),c)).1=_
     rw [ih _ (Nat.min_le_left _ _),List.reverse_cons,BinaryAdder.value_append]
     simp only [value,List.length_reverse,List.length_cons,pow_succ,Nat.mul_zero,Nat.add_zero]
     have h (X P v c : ℕ) (hP : 1≤ P) : min c (X+P*min c v)=min c (X+P*v) := by
       by_cases hh : v≤ c
       · rw [Nat.min_eq_right hh]
       · have hc : c≤ v := by omega
         rw [Nat.min_eq_left hc,Nat.min_eq_left (by nlinarith),Nat.min_eq_left (by nlinarith)]
     rw [h _ _ _ _ (one_le_pow₀ (by omega : 1≤2))]
     congr 1
     ring

 
 theorem cappedValue_eq (A : List Bool) (c : ℕ) : cappedValue A c=min c (value A) := by
   have hh := capFold_value A.reverse 0 c (by omega)
   simpa only [cappedValue,List.reverse_reverse,Nat.mul_zero,Nat.add_zero] using hh


 theorem readNatural_encoded (n : ℕ) (rest : List Bool) (h : n≤(encodeNat n++rest).length+1) :
     readNatural (encodeNat n++rest)=(n,rest) := by
   dsimp only [readNatural]
   rw [readWord_encoded,cappedValue_eq,value_natBits,Nat.min_eq_right h]
 theorem parseIntegerMatrix_polynomial : PolyBound parseIntegerMatrixRealizer :=
   polynomial_comp (polynomial_comp readNatural_polynomial readMatrixRows_polynomial) (linear_polynomial linear_fst)
 theorem serializeRow_polynomial : PolyBound serializeRowRealizer := by
   unfold serializeRowRealizer
   apply polynomial_congr
   exact polynomial_comp (polynomial_mapList rationalBits_polynomial) flattenList_polynomial
 
 
 theorem serializePayload_polynomial : PolyBound serializePayloadRealizer := by
   unfold serializePayloadRealizer
   apply polynomial_congr
   exact polynomial_comp (polynomial_mapList serializeRow_polynomial) flattenList_polynomial
 
 theorem serializeMatrix_polynomial : PolyBound serializeMatrixRealizer :=
   polynomial_comp (polynomial_pair (polynomial_comp listLength_polynomial naturalCode_polynomial)
     serializePayload_polynomial) appendBits_polynomial
 theorem integerCode_bits (z : ℤ) : (integerCode z).bits=encodeRat (z:ℚ) := by
   simp [integerCode,RationalCode.bits,encodeRat]
 theorem integerMatrixInput_length {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
     (integerMatrixInput B).length=(encodeNat n).length+∑ i,∑ j,(encodeRat (B i j:ℚ)).length := by
   simp [integerMatrixInput,List.length_flatten,List.map_ofFn,List.sum_ofFn]
 theorem integer_encoding_positive (z : ℤ) : 1≤(encodeRat (z:ℚ)).length := by
   simp only [encodeRat,Rat.num_intCast,Rat.den_intCast,encodeInt,List.length_append,List.length_singleton]
   omega
 theorem integerMatrixInput_order {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) : n≤(integerMatrixInput B).length := by
   have hh : n*n≤∑ i,∑ j,(encodeRat (B i j:ℚ)).length := by
     calc
       n*n=∑ _i : Fin n,∑ _j : Fin n,1 := by simp
       _≤ _ := Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => integer_encoding_positive _))
   rw [integerMatrixInput_length]
   have hn : n≤ n*n := Nat.le_mul_self n
   omega
 theorem readMatrixRows_codes (n : ℕ) (rows : List (List RationalCode))
     (hrows : rows.length=n) (hlen : ∀ row∈rows,row.length=n) (rest : List Bool) :
     readMatrixRows (n,rows.flatMap (fun row => row.flatMap RationalCode.bits)++rest)=
       (rows.map (List.map codeWords),rest) := by
   dsimp only [readMatrixRows]
   rw [← hrows,readMatrixStep_codes rows.length rows (by simpa only [hrows] using hlen)]
   simp

 theorem integerMatrixInput_rows {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
     integerMatrixInput B=encodeNat n++
       (List.ofFn (fun i => List.ofFn (fun j => integerCode (B i j)))).flatMap
         (fun row => row.flatMap RationalCode.bits) := by
   simp only [integerMatrixInput,List.flatMap_def,List.map_ofFn,Function.comp_def,integerCode_bits]

 theorem parseIntegerMatrix_correct_raw {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
     readMatrixRows (readNatural (integerMatrixInput B))=(List.ofFn (integerWords B),[]) := by
   have hn := integerMatrixInput_order B
   have hnat : n≤(integerMatrixInput B).length+1 := by omega
   rw [integerMatrixInput_rows] at hnat ⊢
   rw [readNatural_encoded n _ hnat]
   have hr := readMatrixRows_codes n
     (List.ofFn (fun i => List.ofFn (fun j => integerCode (B i j))))
     (by simp) (by intro row hrow; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hrow; simp) []
   simp only [List.append_nil,List.map_ofFn] at hr
   have he : (List.ofFn (fun i => List.ofFn (fun j => integerCode (B i j)))).map (List.map codeWords)=List.ofFn (integerWords B) := by
     rw [List.map_ofFn]
     apply congrArg List.ofFn
     funext i
     change (List.ofFn (fun j => integerCode (B i j))).map codeWords=List.ofFn (fun j => codeWords (integerCode (B i j)))
     rw [List.map_ofFn]
     rfl
   rw [← he,List.map_ofFn]
   exact hr

theorem parseIntegerMatrix_correct {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
     parseIntegerMatrix (integerMatrixInput B)=List.ofFn (integerWords B) :=
   congrArg Prod.fst (parseIntegerMatrix_correct_raw B)
abbrev liftQ {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :=(Int.castRingHom ℚ).mapMatrix B
theorem integerCanonical {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    List.ofFn (integerWords B)=rectangle (liftQ B) :=by
  apply congrArg List.ofFn;funext i;apply congrArg List.ofFn;funext j
  change codeWords (integerCode (B i j))=word (B i j:ℚ)
  simp [word,integerCode,rationalCode]
theorem serialized {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (ws : Fin n→SignedVector)
    (h : ∀ i,RepresentsVector (ws i) (embed C i)) :
    serializeMatrix (List.ofFn ws)=integerMatrixInput C :=by
  have rep (i : Fin n) : RepresentsVector (ws i) (rationalVector (liftQ C i)) :=by
    convert h i using 1
    ext j;change ((C i j:ℚ):ℝ)=(C i j:ℝ);norm_cast
  have parts (i : Fin n) : serializeRow (ws i)=vectorBits (liftQ C i) :=serializeRationalVector_rep _ _ (rep i)
  simp only [serializeMatrix,integerMatrixInput,List.length_ofFn,List.flatMap_def,List.map_ofFn,Function.comp_def,parts]
  rfl
theorem fromRep {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    serializeMatrix (rectangle (liftQ B))=integerMatrixInput B :=by
  apply serialized
  intro i;convert repVec (liftQ B i) using 1
  ext j;change (B i j:ℝ)=((B i j:ℚ):ℝ);norm_cast
def reduced (M : SignedMatrix) :=parseIntegerMatrix (integerLLL (serializeMatrix M))
def machine : Realizer reduced :=(serializeMatrixRealizer.comp integerLLLRealizer).comp parseIntegerMatrixRealizer
attribute [local irreducible] integerLLL parseIntegerMatrix serializeMatrix integerMatrixInput
theorem computed {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (li : LinearIndependent ℝ (embed B)) :
    ∃ C : Matrix (Fin n) (Fin n) ℤ,reduced (rectangle (liftQ B))=rectangle (liftQ C) ∧
      LinearIndependent ℝ (embed C) ∧ latticeOf (embed C)=latticeOf (embed B) ∧ IsReduced (embed C) :=by
  obtain ⟨_,_,_,all⟩:=LLLFactor.Reduction.binary_reduced_basis_and_clock
  obtain ⟨C,ws,written,rep,_,good⟩:=(all _ B li).2.2
  refine ⟨C,?_,good⟩
  unfold reduced;rw [fromRep,written,serialized C ws rep,parseIntegerMatrix_correct,integerCanonical]
theorem cost {ι : Type} (n : ι→ℕ) (B : ∀ i,Matrix (Fin (n i)) (Fin (n i)) ℤ) (li : ∀ i,LinearIndependent ℝ (embed (B i))) (L : ι→ℕ)
    (v : Bound L (fun i=>volume (rectangle (liftQ (B i))))) :
    Runs machine (fun i=>rectangle (liftQ (B i))) L :=by
  let input:=fun i=>rectangle (liftQ (B i))
  have write:=Runs.poly serializeMatrix_polynomial input L v
  obtain ⟨C,e,_,all⟩:=LLLFactor.Reduction.binary_reduced_basis_and_clock
  have bound:=(Bound.const L C).mul ((write.2.add (Bound.const L 1)).pow e)
  have exec : Runs integerLLLRealizer (fun i=>serializeMatrix (input i)) L :=by
    constructor
    · apply bound.of_le;intro i;dsimp only [input];rw [fromRep];exact (all _ (B i) (li i)).1
    · apply bound.of_le;intro i;dsimp only [input];rw [fromRep];exact (all _ (B i) (li i)).2.1
  exact (write.comp exec).comp (Runs.poly parseIntegerMatrix_polynomial _ L exec.2)
end PackingDecodedLattice
end
end

section
open Matrix Finset
open LLLFactor.RedBasis EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.LLLBounds
noncomputable section
namespace PackingIntegerBasis
theorem coefficients {n : ℕ} (B C : Matrix (Fin n) (Fin n) ℤ) (sub : latticeOf (embed C) ≤ latticeOf (embed B)) :
    ∃ U : Matrix (Fin n) (Fin n) ℤ,U*B=C :=by
  classical
  have span (i : Fin n) : embed C i∈latticeOf (embed B) :=sub (Submodule.subset_span ⟨i,rfl⟩)
  choose f hf using fun i=>(Submodule.mem_span_range_iff_exists_fun ℤ).mp (span i)
  refine ⟨f,?_⟩;ext i j
  have eq:=congrArg (PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin n=>ℝ) j) (hf i)
  simp only [map_sum,map_zsmul,zsmul_eq_mul] at eq
  change (∑ x,(f i x:ℝ)*(B x j:ℝ))=(C i j:ℝ) at eq
  change ∑ x,f i x*B x j=C i j
  exact_mod_cast eq
theorem cancelInteger {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (d : B.det≠0) {X Y : Matrix (Fin n) (Fin n) ℤ}
    (p : X*B=Y*B) : X=Y :=by
  have h:=congrArg (fun T : Matrix (Fin n) (Fin n) ℤ=>T*B.adjugate) p
  simp only [Matrix.mul_assoc,Matrix.mul_adjugate,Matrix.mul_smul,Matrix.mul_one] at h
  ext i j
  have v:=congrFun (congrFun h i) j
  change B.det*X i j=B.det*Y i j at v
  exact mul_left_cancel₀ d v
abbrev rational {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :=(Int.castRingHom ℚ).mapMatrix A
theorem recoverMatrix {n : ℕ} (B C U : Matrix (Fin n) (Fin n) ℤ) (db : B.det≠0) (eq : U*B=C) :
    rational U=rational C*(rational B)⁻¹ :=by
  have h : rational U*rational B=rational C :=by simpa only [rational,map_mul] using congrArg ((Int.castRingHom ℚ).mapMatrix) eq
  have d : IsUnit (rational B).det :=by apply isUnit_iff_ne_zero.mpr;rw [←RingHom.map_det];change (B.det:ℚ)≠0;exact_mod_cast db
  rw [←h,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ d,Matrix.mul_one]
theorem transformation {n : ℕ} (B C : Matrix (Fin n) (Fin n) ℤ) (d : B.det≠0) (span : latticeOf (embed C)=latticeOf (embed B)) :
    ∃ U V : Matrix (Fin n) (Fin n) ℤ,U*B=C ∧ V*C=B ∧ U*V=1 ∧ V*U=1 ∧
      rational U=rational C*(rational B)⁻¹ ∧ rational V=rational B*(rational C)⁻¹ :=by
  obtain ⟨U,hu⟩:=coefficients B C span.le
  obtain ⟨V,hv⟩:=coefficients C B span.ge
  have dc : C.det≠0 :=by intro eq;have h:=congrArg Matrix.det hv;rw [Matrix.det_mul,eq,mul_zero] at h;exact d h.symm
  refine ⟨U,V,hu,hv,?_,?_,recoverMatrix B C U d hu,recoverMatrix C B V dc hv⟩
  · apply cancelInteger C dc;rw [Matrix.mul_assoc,hv,hu,one_mul]
  · apply cancelInteger B d;rw [Matrix.mul_assoc,hu,hv,one_mul]

 theorem integer_row_norm {n L : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
     (hB : ∀ i j,|B i j|≤(2:ℤ)^L) (i : Fin n) : ‖embed B i‖≤ n*(2:ℝ)^L := by
   have hnorm : ‖embed B i‖^2≤(n:ℝ)*((2:ℝ)^L)^2 := by
     rw [EuclideanSpace.real_norm_sq_eq]
     calc
       _≤∑ _j : Fin n,((2:ℝ)^L)^2 := by
         apply Finset.sum_le_sum
         intro j hj
         have hh : |(B i j:ℝ)|≤(2:ℝ)^L := by exact_mod_cast hB i j
         have hv := abs_le.mp hh
         change (B i j:ℝ)^2≤((2:ℝ)^L)^2
         nlinarith
       _=_ := by simp
   have hn : (1:ℝ)≤ n := by exact_mod_cast (show 1≤ n by have hh:=i.isLt; omega)
   have hn2 : (n:ℝ)≤(n:ℝ)^2 := by nlinarith
   have hprod := mul_le_mul_of_nonneg_right hn2 (sq_nonneg ((2:ℝ)^L))
   have hN : (0:ℝ)≤ n*(2:ℝ)^L := by positivity
   nlinarith [norm_nonneg (embed B i)]


theorem reducedHeight {n s : ℕ} (B C : Matrix (Fin n) (Fin n) ℤ) (hn : 0 < n) (hb : LinearIndependent ℝ (embed B))
    (hc : LinearIndependent ℝ (embed C)) (span : latticeOf (embed C)=latticeOf (embed B))
    (red : IsReduced (embed C)) (size : ∀ i j,|B i j| ≤ (2:ℤ)^s) :
    ∀ i j,|C i j| ≤ (2:ℤ)^(s+2*n) :=by
  classical
  let M:=(n:ℝ)*(2:ℝ)^s
  have bp (i : Fin n) : ‖embed B i‖ ≤ M :=integer_row_norm B size i
  have mem (i : Fin n) : embed B i∈latticeOf (embed B) :=Submodule.subset_span ⟨i,rfl⟩
  intro i j
  have e:=prop_1_12 hn (latticeOf (embed B)) (embed C) ⟨hc,span⟩ red (embed B) mem hb i i.isLt
  have sup : (univ.sup' ⟨i,mem_univ i⟩ (fun k=>‖embed B k‖^2)) ≤ M^2 :=
    Finset.sup'_le _ _ (fun k _=>pow_le_pow_left₀ (norm_nonneg _) (bp k) 2)
  have p : (2:ℝ)^(n-1) ≤ ((2:ℝ)^n)^2 :=by rw [←pow_mul];apply pow_le_pow_right₀ (by norm_num);omega
  have c : ‖embed C i‖ ≤ (2:ℝ)^n*M :=by
    apply (sq_le_sq₀ (norm_nonneg _) (by dsimp [M];positivity)).mp;rw [mul_pow]
    exact (e.trans (mul_le_mul_of_nonneg_left sup (by positivity))).trans (mul_le_mul_of_nonneg_right p (sq_nonneg M))
  have co:=PiLp.norm_apply_le (embed C i) j
  have nn : (n:ℝ) ≤ (2:ℝ)^n :=by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
  have ub : (2:ℝ)^n*M ≤ (2:ℝ)^(s+2*n) :=by
    dsimp [M];rw [pow_add,show 2*n=n+n by omega,pow_add]
    nlinarith only [mul_le_mul_of_nonneg_right nn (show 0 ≤ (2:ℝ)^s*2^n by positivity)]
  have total:=co.trans (c.trans ub)
  change |(C i j:ℝ)| ≤ (2:ℝ)^(s+2*n) at total
  exact_mod_cast total
end PackingIntegerBasis
end
end

section
open Matrix Finset OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine PackingNativeMetric PackingNativeMatrices PackingRationalMetric PackingUniformClock
open PackingNativeInverse PackingDecodedLattice EdgeSublinearMWIS.Main.InverseMath EdgeSublinearMWIS.Main.LLLBounds LLLFactor.RedBasis
noncomputable section
namespace PackingLatticePreparation
set_option maxHeartbeats 700000
set_option maxRecDepth 6000
 theorem matrixDen_pos {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : 0< matrixDen A :=
   Finset.prod_pos (fun i _ => Finset.prod_pos (fun j _ => (A i j).den_pos))
 theorem denominator_dvd_matrixDen {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) :
     (A i j).den∣matrixDen A :=
   (Finset.dvd_prod_of_mem (fun j => (A i j).den) (Finset.mem_univ j)).trans
     (Finset.dvd_prod_of_mem (fun i => ∏ j,(A i j).den) (Finset.mem_univ i))
 theorem matrixDen_bound {n H : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (hA : ∀ i j,(A i j).den≤2^H) :
     matrixDen A≤2^(n*n*H) := by
   have hinner (i : Fin n) : (∏ j,(A i j).den)≤(2^H)^n := by
     calc
       _≤∏ _j : Fin n,2^H := Finset.prod_le_prod' (fun j _ => hA i j)
       _=_ := by simp
   calc
     _≤∏ _i : Fin n,(2^H)^n := Finset.prod_le_prod' (fun i _ => hinner i)
     _=2^(n*n*H) := by simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,←pow_mul]; congr 1; ring
 
 theorem clearedMatrix_cast {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
     (clearedMatrix A).map (Int.cast:ℤ→ℚ)=(matrixDen A:ℚ) • A := by
   ext i j
   have hm : (matrixDen A/(A i j).den)*(A i j).den=matrixDen A := Nat.div_mul_cancel (denominator_dvd_matrixDen A i j)
   have hd : ((A i j).den:ℚ)≠0 := by exact_mod_cast ne_of_gt (A i j).den_pos
   have he := (A i j).num_div_den
   simp only [Matrix.map_apply,clearedMatrix,Int.cast_mul,Int.cast_natCast,Matrix.smul_apply,smul_eq_mul]
   conv_rhs => rw [←he]
   field_simp
   have hq : (matrixDen A/(A i j).den:ℕ)*( (A i j).den:ℚ)=(matrixDen A:ℚ) := by exact_mod_cast hm
   nlinarith only [congrArg (fun x : ℚ => (A i j).num*x) hq]
 theorem clearedMatrix_bound {n N H : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (hn : n≤ N)
     (hA : ∀ i j,(A i j).num.natAbs≤2^H ∧ (A i j).den≤2^H) :
     ∀ i j,((clearedMatrix A) i j).natAbs≤2^((N*N+1)*H) := by
   intro i j
   have hD := matrixDen_bound A (fun i j => (hA i j).2)
   have h1 : n*n*H≤ N*N*H := Nat.mul_le_mul_right H (Nat.mul_le_mul hn hn)
   have hD' := hD.trans (Nat.pow_le_pow_right (by omega : 1≤2) h1)
   have hquot : matrixDen A/(A i j).den≤ matrixDen A := Nat.div_le_self _ _
   calc
     _=(A i j).num.natAbs*(matrixDen A/(A i j).den) := by simp only [clearedMatrix,Int.natAbs_mul,Int.natAbs_natCast]
     _≤2^H*2^(N*N*H) := Nat.mul_le_mul (hA i j).1 (hquot.trans hD')
     _=2^((N*N+1)*H) := by rw [←pow_add]; congr 1; ring
 theorem clearedMatrix_det_ne {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (hA : IsUnit A.det) :
     (clearedMatrix A).det≠0 := by
   have he : ((clearedMatrix A).det:ℚ)=(matrixDen A:ℚ)^n*A.det := by
     rw [Int.cast_det,clearedMatrix_cast,Matrix.det_smul,Fintype.card_fin]
   have hD : (matrixDen A:ℚ)≠0 := by exact_mod_cast ne_of_gt (matrixDen_pos A)
   have hne : ((clearedMatrix A).det:ℚ)≠0 := by rw [he]; exact mul_ne_zero (pow_ne_zero _ hD) (isUnit_iff_ne_zero.mp hA)
   exact_mod_cast hne


abbrev integerBasis {n : ℕ} (X : MatQ n) :=(clearedMatrix X).transpose
def initialHeight (n s : ℕ) :=(n*n+1)*s
def returnedHeight (n s : ℕ) :=initialHeight n s+2*n
def changeHeight (n s : ℕ) :=
  n*(returnedHeight n s+PackingNativeInverse.inverseHeight n (initialHeight n s)+initialHeight n s+PackingNativeInverse.inverseHeight n (returnedHeight n s)+1)
theorem liftHeight {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (s : ℕ) :
    Height s (liftQ B) ↔ ∀ i j,(B i j).natAbs ≤ 2^s :=by
  simp [Height,Fits,liftQ,RingHom.mapMatrix_apply,Nat.one_le_two_pow]
theorem clearedHeight {n s : ℕ} (X : MatQ n) (h : Height s X) : Height (initialHeight n s) (liftQ (integerBasis X)) :=
  (liftHeight _ _).2 (fun i j=>clearedMatrix_bound X (Nat.le_refl n) h j i)
theorem clearedExact {n : ℕ} (X : MatQ n) : trans (clear (rectangle X))=rectangle (liftQ (integerBasis X)) :=by
  rw [clearEq,transExact];congr 1
  exact (congrArg Matrix.transpose (clearedMatrix_cast X)).symm
theorem lin {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (d : B.det≠0) : LinearIndependent ℝ (embed B) :=by
  let realB:=(Int.castRingHom ℝ).mapMatrix B
  have h : realB.det≠0 :=by rw [show realB.det=(B.det:ℝ) from (RingHom.map_det _ _).symm];exact_mod_cast d
  let e:=(WithLp.linearEquiv 2 ℝ (Fin n→ℝ)).symm
  exact (Matrix.linearIndependent_rows_of_det_ne_zero h).map' e.toLinearMap e.ker
theorem liftUnit {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (d : B.det≠0) : IsUnit (liftQ B).det :=by
  apply isUnit_iff_ne_zero.mpr
  rw [show (liftQ B).det=(B.det:ℚ) from (RingHom.map_det _ _).symm];exact_mod_cast d
theorem liftReduced {n t : ℕ} (B C : Matrix (Fin n) (Fin n) ℤ) (nn : 0<n) (d : B.det≠0)
    (li : LinearIndependent ℝ (embed C)) (span : latticeOf (embed C)=latticeOf (embed B)) (red : IsReduced (embed C)) (h : Height t (liftQ B)) :
    Height (t+2*n) (liftQ C) :=by
  have orig:= (liftHeight B t).1 h
  have bound (i j : Fin n) : |B i j| ≤ (2:ℤ)^t :=by
    have b : (((B i j).natAbs:ℕ):ℤ) ≤ (2:ℤ)^t :=by exact_mod_cast orig i j
    simpa only [Int.natCast_natAbs] using b
  have out:=PackingIntegerBasis.reducedHeight B C nn (lin B d) li span red bound
  apply (liftHeight _ _).2;intro i j
  have b : (((C i j).natAbs:ℕ):ℤ) ≤ (2:ℤ)^(t+2*n) :=by simpa only [Int.natCast_natAbs] using out i j
  exact_mod_cast b
def reducedCoordinates (s : SignedMatrix×SignedMatrix) :=
  (trans (product (s.2,inverse s.1)),trans (product (s.1,inverse s.2)))
def coordinatesR : Realizer reducedCoordinates :=
  (((Realizer.snd.pair (Realizer.fst.comp PackingNativeInverse.engine)).comp productP.machine).comp transP.machine).pair
    (((Realizer.fst.pair (Realizer.snd.comp PackingNativeInverse.engine)).comp productP.machine).comp transP.machine)
def integral (M : SignedMatrix) :=trans (clear M)
def integralP : Fast integral :=clearP.thenP transP
def change (M : SignedMatrix) :=reducedCoordinates (integral M,reduced (integral M))
attribute [local irreducible] integral reduced reducedCoordinates
def keepReduced : Realizer (fun x : SignedMatrix=>(x,reduced x)) :=(Realizer.id (α:=SignedMatrix)).pair PackingDecodedLattice.machine
def changeR : Realizer change :=(integralP.machine.comp keepReduced).comp coordinatesR
def Correct {n : ℕ} (X : MatQ n) (U V C : Matrix (Fin n) (Fin n) ℤ) :=
  U*V=1 ∧ V*U=1 ∧
  (liftQ C).transpose=(matrixDen X:ℚ) • (X*liftQ U) ∧
  LinearIndependent ℝ (embed C) ∧ IsReduced (embed C)
theorem changeExact {n s : ℕ} (X : MatQ n) (nn : 0<n) (d : IsUnit X.det) (h : Height s X) :
    ∃ U V C : Matrix (Fin n) (Fin n) ℤ,
      change (rectangle X)=(rectangle (liftQ U),rectangle (liftQ V)) ∧ Correct X U V C ∧
      Height (changeHeight n s) (liftQ U) ∧ Height (changeHeight n s) (liftQ V) :=by
  let B:=integerBasis X
  have db : B.det≠0 :=by dsimp only [B,integerBasis];rw [Matrix.det_transpose];exact clearedMatrix_det_ne X d
  have hb:=clearedHeight X h
  obtain ⟨C,exp,li,span,red⟩:=computed B (lin B db)
  obtain ⟨W,Z,fwd,bwd,wz,zw,rw',rz⟩:=PackingIntegerBasis.transformation B C db span
  change liftQ W=liftQ C*(liftQ B)⁻¹ at rw'
  change liftQ Z=liftQ B*(liftQ C)⁻¹ at rz
  have dc : C.det≠0 :=by intro z;have q:=congrArg Matrix.det bwd;rw [Matrix.det_mul,z,mul_zero] at q;exact db q.symm
  have hc:=liftReduced B C nn db li span red hb
  have ib:=inverseExact (liftQ B) (liftUnit B db) hb
  have ic:=inverseExact (liftQ C) (liftUnit C dc) hc
  have tr (J : Matrix (Fin n) (Fin n) ℤ) : (liftQ J).transpose=liftQ J.transpose :=rfl
  refine ⟨W.transpose,Z.transpose,C,?_,?_,?_,?_⟩
  · unfold change integral;rw [clearedExact,exp];unfold reducedCoordinates
    rw [ib.1,ic.1,productExact,productExact,←rw',←rz,transExact,transExact];rfl
  · refine ⟨by rw [←Matrix.transpose_mul,zw,Matrix.transpose_one],by rw [←Matrix.transpose_mul,wz,Matrix.transpose_one],?_,li,red⟩
    have eq : liftQ C=liftQ W*liftQ B :=by simpa only [liftQ,map_mul] using congrArg ((Int.castRingHom ℚ).mapMatrix) fwd.symm
    have base : (liftQ B).transpose=(matrixDen X:ℚ) • X :=clearedMatrix_cast X
    rw [eq,Matrix.transpose_mul,base,Matrix.smul_mul,tr]
  · have fixed:=mulHeight _ _ hc ib.2
    intro i j;change Fits _ (liftQ W j i);rw [congrFun (congrFun rw' j) i]
    apply widen (fixed j i)
    unfold changeHeight returnedHeight initialHeight at *;apply Nat.mul_le_mul_left;omega
  · have fixed:=mulHeight _ _ hb ic.2
    intro i j;change Fits _ (liftQ Z j i);rw [congrFun (congrFun rz j) i]
    apply widen (fixed j i)
    unfold changeHeight returnedHeight initialHeight at *;apply Nat.mul_le_mul_left;omega
end PackingLatticePreparation
end
end

section
open Matrix Finset OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine PackingNativeMetric PackingNativeMatrices PackingRationalMetric PackingUniformClock
open PackingNativeInverse PackingDecodedLattice PackingLatticePreparation EdgeSublinearMWIS.Main.LLLBounds LLLFactor.RedBasis
noncomputable section
namespace PackingLatticeClock
set_option maxHeartbeats 700000
set_option maxRecDepth 6000
theorem sumVolume {ι : Type} {L : ι→ℕ} {x y : ι→SignedMatrix} (a : Bound L (fun i=>volume (x i))) (b : Bound L (fun i=>volume (y i))) :
    Bound L (fun i=>volume (x i,y i)) :=
  ((a.add b).add (Bound.const L 1)).of_le (fun i=>by rw [volume_pair])
theorem rectVolume {ι : Type} {L n s : ι→ℕ} (A : ∀ i,MatQ (n i)) (h : ∀ i,Height (s i) (A i)) (N : Bound L n) (S : Bound L s) :
    Bound L (fun i=>volume (rectangle (A i))) :=by
  have cellsB:= (N.mul ((N.mul (((Bound.const L 16).mul (S.add (Bound.const L 2))).add (Bound.const L 1))).add (Bound.const L 2))).add (Bound.const L 1)
  exact cellsB.of_le fun i=>rowsVolume (codedSmall (A i) (le_refl _) (h i))
theorem coordinateCost {ι : Type} (L n s t : ι→ℕ) (B C : ∀ i,MatQ (n i))
    (db : ∀ i,IsUnit (B i).det) (dc : ∀ i,IsUnit (C i).det) (hb : ∀ i,Height (s i) (B i)) (hc : ∀ i,Height (t i) (C i))
    (N : Bound L n) (S : Bound L s) (T : Bound L t) :
    Runs coordinatesR (fun i=>(rectangle (B i),rectangle (C i))) L :=by
  let x:=fun i=>(rectangle (B i),rectangle (C i))
  have vb:=rectVolume B hb N S
  have vc:=rectVolume C hc N T
  have v:=sumVolume vb vc
  have p:=Runs.poly (linear_polynomial (linear_fst (α:=SignedMatrix) (β:=SignedMatrix))) x L v
  have q:=Runs.poly (linear_polynomial (linear_snd (α:=SignedMatrix) (β:=SignedMatrix))) x L v
  have a:=q.pair v (p.comp (inverseCost L n s B db hb vb N S))
  have b:=p.pair v (q.comp (inverseCost L n t C dc hc vc N T))
  have a':=a.comp (Runs.poly productP.ok _ L a.2)
  have b':=b.comp (Runs.poly productP.ok _ L b.2)
  exact (a'.comp (Runs.poly transP.ok _ L a'.2)).pair v (b'.comp (Runs.poly transP.ok _ L b'.2))
attribute [local irreducible] integral reduced inverse reducedCoordinates coordinatesR PackingDecodedLattice.machine

theorem changeCost {ι : Type} (L n s : ι→ℕ) (X : ∀ i,MatQ (n i)) (nn : ∀ i,0<n i) (dx : ∀ i,IsUnit (X i).det)
    (h : ∀ i,Height (s i) (X i)) (N : Bound L n) (S : Bound L s) : Runs changeR (fun i=>rectangle (X i)) L :=by
  let B:=fun i=>integerBasis (X i)
  have d i : (B i).det≠0 :=by dsimp only [B,integerBasis];rw [Matrix.det_transpose];exact clearedMatrix_det_ne _ (dx i)
  choose C wr li span red using fun i=>computed (B i) (lin (B i) (d i))
  have dc i : (C i).det≠0 :=by
    obtain ⟨U,eq⟩:=PackingIntegerBasis.coefficients (C i) (B i) (span i).ge
    intro z;apply d i;rw [←eq,Matrix.det_mul,z,mul_zero]
  let u:=fun i=>initialHeight (n i) (s i)
  let t:=fun i=>u i+2*n i
  have hb i : Height (u i) (liftQ (B i)) :=clearedHeight _ (h i)
  have hc i : Height (t i) (liftQ (C i)) :=liftReduced _ _ (nn i) (d i) (li i) (span i) (red i) (hb i)
  have uB:=(N.mul N |>.add (Bound.const L 1)).mul S
  have tB:=uB.add ((Bound.const L 2).mul N)
  have vb:=rectVolume _ hb N uB
  have pre:=Runs.poly integralP.ok _ L (rectVolume X h N S)
  have rb:=PackingDecodedLattice.cost n B (fun i=>lin _ (d i)) L vb
  have idb:=Runs.poly (linear_polynomial (linear_id (α:=SignedMatrix))) _ L vb
  have both:=idb.pair vb rb
  have beq (i : ι) : integral (rectangle (X i))=rectangle (liftQ (B i)) :=by unfold integral;exact clearedExact (X i)
  have br : Runs keepReduced (fun i=>integral (rectangle (X i))) L :=by
    rw [show (fun i=>integral (rectangle (X i)))=(fun i=>rectangle (liftQ (B i))) from funext beq]
    unfold keepReduced;exact both
  have core:=coordinateCost L n u t (fun i=>liftQ (B i)) (fun i=>liftQ (C i)) (fun i=>liftUnit _ (d i)) (fun i=>liftUnit _ (dc i)) hb hc N uB tB
  have post : Runs coordinatesR (fun i=>(integral (rectangle (X i)),reduced (integral (rectangle (X i))))) L :=by
    have eq (i : ι) : (integral (rectangle (X i)),reduced (integral (rectangle (X i))))=(rectangle (liftQ (B i)),rectangle (liftQ (C i))) :=by rw [beq,wr]
    rw [show (fun i=>(integral (rectangle (X i)),reduced (integral (rectangle (X i)))))=(fun i=>(rectangle (liftQ (B i)),rectangle (liftQ (C i)))) from funext eq]
    exact core
  unfold changeR
  exact (pre.comp br).comp post
end PackingLatticeClock
end
end

section
noncomputable section
open Finset
namespace PackingLatticeBranch
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
def latticePoint {n : ℕ} (b : Module.Basis (Fin n) ℝ (E n)) (z : Fin n→ℤ) := ∑ i,(z i:ℝ) • b i
def rounded {n : ℕ} (b : Module.Basis (Fin n) ℝ (E n)) (p : E n) :=fun i=>round (b.repr p i)
theorem roundError {n : ℕ} (b : Module.Basis (Fin n) ℝ (E n)) (p : E n) :
    ‖p-latticePoint b (rounded b p)‖ ≤ ∑ i,(1/2:ℝ)*‖b i‖ :=by
  have eq : p-latticePoint b (rounded b p)=∑ i,(b.repr p i-(rounded b p i:ℝ)) • b i :=by
    simp only [sub_smul,Finset.sum_sub_distrib,b.sum_repr,latticePoint]
  rw [eq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _=>?_))
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_sub_round _) (norm_nonneg _)
theorem coordinateOfPoint {n : ℕ} (b : Module.Basis (Fin n) ℝ (E n)) (z : Fin n→ℤ) (i : Fin n) :
    b.repr (latticePoint b z) i=(z i:ℝ) :=by
  simp [latticePoint,Finsupp.finsetSum_apply,b.repr_self,Finsupp.single_apply,Finset.sum_ite_eq',apply_ite,smul_ite]
end PackingLatticeBranch
end
end

section
noncomputable section
open InnerProductSpace Finset LLLFactor.RedBasis PackingLatticeBranch
namespace PackingLastDirection

theorem diagonal {n : ℕ} (b : Fin n→Vec n) (i : Fin n) :
    inner ℝ (gs b i) (b i)=‖gs b i‖^2 :=by
  have expand:=gramSchmidt_def'' ℝ b i
  conv_lhs => arg 3;rw [expand]
  rw [inner_add_right,inner_sum]
  convert add_zero (inner ℝ (gs b i) (gs b i)) |>.trans (real_inner_self_eq_norm_sq _) using 1
  congr 1
  apply Finset.sum_eq_zero;intro j hj
  rw [inner_smul_right,show inner ℝ (gs b i) (gramSchmidt ℝ b j)=0 from gramSchmidt_orthogonal ℝ b (mem_Iio.mp hj).ne',mul_zero]
theorem projection {k : ℕ} (b : Module.Basis (Fin (k+1)) ℝ (Vec (k+1))) (x : Vec (k+1)) :
    inner ℝ (gs b (Fin.last k)) x=b.repr x (Fin.last k)*‖gs b (Fin.last k)‖^2 :=by
  let i:=Fin.last k
  have col (j : Fin (k+1)) : inner ℝ (gs b i) (b j)=if j=i then ‖gs b i‖^2 else 0 :=by
    by_cases h : j=i
    · subst j;rw [if_pos rfl];exact diagonal b i
    · rw [if_neg h];exact gramSchmidt_inv_triangular ℝ b (lt_of_le_of_ne (Fin.le_last j) h)
  calc
    _ = inner ℝ (gs b i) (∑ j,b.repr x j • b j) :=(congrArg (inner ℝ (gs b i)) (b.sum_repr x)).symm
    _ = _ :=by rw [inner_sum];simp only [inner_smul_right,col,mul_ite,mul_zero];simp [i]
theorem reducedLengths {k : ℕ} (b : Module.Basis (Fin (k+1)) ℝ (Vec (k+1))) (red : IsReduced b) (j : Fin (k+1)) :
    ‖b j‖ ≤ (2:ℝ)^k*‖gs b (Fin.last k)‖ :=by
  have h:=ineq_1_7 (n:=k+1) (by omega) (latticeOf b) b ⟨b.linearIndependent,rfl⟩ red (Fin.last k) j (Fin.le_last _)
  change ‖b j‖^2 ≤ (2:ℝ)^k*‖gs b (Fin.last k)‖^2 at h
  have p : 1 ≤ (2:ℝ)^k :=one_le_pow₀ (by norm_num)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow]
  exact h.trans (mul_le_mul_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_right p (show 0 ≤ (2:ℝ)^k by positivity)] : (2:ℝ)^k ≤ ((2:ℝ)^k)^2) (sq_nonneg _))
open scoped Classical in
theorem scaledDichotomy {k : ℕ} (b : Module.Basis (Fin (k+1)) ℝ (Vec (k+1))) (red : IsReduced b)
    (p : Vec (k+1)) (eps radius : ℝ) (he : 0 < eps) (hr : 0 ≤ radius) (H : ℕ)
    (hH : ((k:ℝ)+1)*2^k*radius ≤ 2*eps*H) :
    if (∀ j,‖b j‖ ≤ 2*eps/((k:ℝ)+1)) then ‖p-latticePoint b (rounded b p)‖ ≤ eps else
    (∀ z : Fin (k+1)→ℤ,‖latticePoint b z-p‖ ≤ radius → z (Fin.last k) ∈
      Finset.Icc (⌊b.repr p (Fin.last k)⌋-(H:ℤ)) (⌊b.repr p (Fin.last k)⌋+(H:ℤ))) :=by
  classical
  by_cases small : ∀ j,‖b j‖ ≤ 2*eps/((k:ℝ)+1)
  · rw [if_pos small]
    have r:=(roundError b p).trans (Finset.sum_le_sum (s:=univ) (fun j _=>mul_le_mul_of_nonneg_left (small j) (by norm_num : (0:ℝ)≤1/2)))
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at r
    apply r.trans
    apply le_of_eq
    field_simp
  · rw [if_neg small];push_neg at small
    obtain ⟨j,hj⟩:=small
    let g:=gs b (Fin.last k)
    have hG : 0 < ‖g‖ :=norm_pos_iff.mpr (gramSchmidt_ne_zero (𝕜:=ℝ) (Fin.last k) b.linearIndependent)
    have raw : 2*eps < ‖b j‖*((k:ℝ)+1) :=(div_lt_iff₀ (by positivity)).mp hj
    have hi : 2*eps < ((k:ℝ)+1)*2^k*‖g‖ :=by
      have v:=mul_le_mul_of_nonneg_right (reducedLengths b red j) (by positivity : 0 ≤ (k:ℝ)+1)
      change ‖b j‖*((k:ℝ)+1) ≤ (2:ℝ)^k*‖g‖*((k:ℝ)+1) at v
      linarith only [raw,v]
    have sub : radius ≤ (H:ℝ)*‖g‖ :=by
      apply le_of_mul_le_mul_left (a:=2*eps) _ (by positivity)
      have v:=mul_le_mul_of_nonneg_right hH hG.le
      have w:=mul_le_mul_of_nonneg_right hi.le hr
      linarith only [w,v]
    intro z hz
    let delta:=(z (Fin.last k):ℝ)-b.repr p (Fin.last k)
    have hj:=abs_real_inner_le_norm g (latticePoint b z-p)
    rw [inner_sub_right] at hj
    change |inner ℝ (gs b (Fin.last k)) (latticePoint b z)-inner ℝ (gs b (Fin.last k)) p| ≤ _ at hj
    rw [projection,projection,coordinateOfPoint,←sub_mul,abs_mul,abs_of_nonneg (sq_nonneg ‖g‖)] at hj
    have short : |delta| * ‖g‖ ≤ radius :=by
      apply le_of_mul_le_mul_right (a:=‖g‖) _ hG
      have up:=hj.trans (mul_le_mul_of_nonneg_left hz hG.le)
      change |delta| * ‖g‖^2 ≤ ‖g‖*radius at up
      linarith only [up]
    have diff : |delta| ≤ (H:ℝ) :=le_of_mul_le_mul_right (short.trans sub) hG
    obtain ⟨lo,up⟩:=abs_le.mp diff
    have f:=Int.floor_le (b.repr p (Fin.last k));have e:=Int.lt_floor_add_one (b.repr p (Fin.last k))
    dsimp [delta] at lo up
    apply Finset.mem_Icc.mpr;constructor
    · exact_mod_cast (show ((⌊b.repr p (Fin.last k)⌋:ℤ):ℝ)-(H:ℝ) ≤ (z (Fin.last k):ℝ) by linarith only [lo,f])
    · apply Int.lt_add_one_iff.mp
      exact_mod_cast (show (z (Fin.last k):ℝ) < ((⌊b.repr p (Fin.last k)⌋:ℤ):ℝ)+(H:ℝ)+1 by linarith only [up,e])
end PackingLastDirection
end
end

section
open Finset Matrix
noncomputable section
namespace PackingLatticeVolume
theorem absDetBound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (R : ℝ) (entry : ∀ i j,|A i j| ≤ R) :
    |A.det| ≤ (n.factorial:ℝ)*R^n :=by
  rw [Matrix.det_apply']
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin n),|((Equiv.Perm.sign σ : ℤ):ℝ)*(∏ i,A (σ i) i)| :=Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ : Equiv.Perm (Fin n),∏ i,|A (σ i) i| :=by
      apply Finset.sum_congr rfl;intro σ _
      have z : |((Equiv.Perm.sign σ : ℤ):ℝ)|=1 :=by exact_mod_cast Int.isUnit_iff_abs_eq.mp (Equiv.Perm.sign σ).isUnit
      rw [abs_mul,z,one_mul,Finset.abs_prod]
    _ ≤ ∑ _σ : Equiv.Perm (Fin n),∏ _i : Fin n,R :=
      Finset.sum_le_sum fun σ _=>Finset.prod_le_prod (fun _ _=>abs_nonneg _) (fun i _=>entry (σ i) i)
    _ = _ :=by simp [Fintype.card_perm]
theorem volumeFloor {n : ℕ} (hn : 0 < n) (A X : Matrix (Fin n) (Fin n) ℝ) (pd : A.PosDef)
    (U : Matrix (Fin n) (Fin n) ℤ) (hu : U.det≠0)
    (distortion : A⁻¹.det ≤ X.det^2)
    (small : ∀ i j, |(X*(Int.castRingHom ℝ).mapMatrix U) i j| ≤ 1/(n:ℝ)) :
    1 ≤ Real.sqrt A.det :=by
  have nR : 0 < (n:ℝ) :=by exact_mod_cast hn
  have hm:=absDetBound _ _ small
  have fact : (n.factorial:ℝ) ≤ (n:ℝ)^n :=by exact_mod_cast Nat.factorial_le_pow n
  have bound : (n.factorial:ℝ)*(1/(n:ℝ))^n ≤ 1 :=by
    refine (mul_le_mul_of_nonneg_right fact (by positivity : 0 ≤ (1/(n:ℝ))^n)).trans_eq ?_
    rw [←mul_pow];simp [nR.ne']
  have prod:=hm.trans bound
  rw [Matrix.det_mul,abs_mul,←RingHom.map_det] at prod
  have u : 1 ≤ |((Int.castRingHom ℝ) U.det)| :=by
    change (1:ℝ) ≤ |(U.det:ℝ)|
    have h : (0:ℤ) < |U.det| :=abs_pos.mpr hu
    have h1 : (1:ℤ) ≤ |U.det| :=h
    exact_mod_cast h1
  have x : |X.det| ≤ 1 :=(le_mul_of_one_le_right (abs_nonneg _) u).trans prod
  have xs : X.det^2 ≤ 1 :=by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) x 2
  have inv:=distortion.trans xs
  rw [Matrix.det_nonsing_inv] at inv
  have hdet : 1 ≤ A.det :=by
    have t:=mul_le_mul_of_nonneg_right inv pd.det_pos.le
    simpa [pd.det_pos.ne'] using t
  simpa using Real.sqrt_le_sqrt hdet

end PackingLatticeVolume
end
end

section
open Matrix Finset LLLFactor.RedBasis PackingLatticeBranch
noncomputable section
namespace PackingEllipsoidBasis
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev rows {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) := (Int.castRingHom ℝ).mapMatrix U
abbrev ofZ {n : ℕ} (z : Fin n → ℤ) :=fun i=>(z i:ℝ)
abbrev euclidean {n : ℕ} := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
def image {n : ℕ} (M : Mat n) (x : Fin n → ℝ) : E n :=euclidean (M *ᵥ x)
theorem image_sub {n : ℕ} (M : Mat n) (v w : Fin n→ℝ) : image M (v-w)=image M v-image M w :=by
  unfold image;rw [Matrix.mulVec_sub,map_sub]
theorem image_mul {n : ℕ} (M N : Mat n) (v : Fin n→ℝ) : image (M*N) v=image M (N *ᵥ v) :=by
  unfold image;rw [Matrix.mulVec_mulVec]
theorem image_scale {n : ℕ} (d : ℝ) (M : Mat n) (v : Fin n→ℝ) : image (d • M) v=d • image M v :=by
  unfold image;rw [Matrix.smul_mulVec,map_smul]
theorem image_sum {n : ℕ} (b : Module.Basis (Fin n) ℝ (E n)) (M : Mat n)
    (cols : ∀ i j,b i j=M j i) (x : Fin n→ℝ) : ∑ i,x i • b i=image M x :=by
  apply euclidean.symm.injective
  rw [map_sum]
  change (∑ i,(WithLp.linearEquiv 2 ℝ (Fin n→ℝ)) (x i • b i))=M *ᵥ x
  ext j
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  change (∑ i,x i*b i j)=∑ i,M j i*x i
  simp_rw [cols];apply Finset.sum_congr rfl;intro i _;ring
theorem image_coords {n : ℕ} (b : Module.Basis (Fin n) ℝ (E n)) (M : Mat n)
    (cols : ∀ i j,b i j=M j i) (x : Fin n→ℝ) (i : Fin n) : b.repr (image M x) i=x i :=by
  rw [←image_sum b M cols x]
  simp [Finsupp.finsetSum_apply,b.repr_self,Finsupp.single_apply,Finset.sum_ite_eq',apply_ite,smul_ite]
theorem image_squared {n : ℕ} (M : Mat n) (x : Fin n→ℝ) : ‖image M x‖^2=∑ i,(M *ᵥ x) i^2 :=EuclideanSpace.real_norm_sq_eq _
theorem embeddedBasis {n : ℕ} [Nonempty (Fin n)] (C : Matrix (Fin n) (Fin n) ℤ)
    (lc : LinearIndependent ℝ (EdgeSublinearMWIS.Main.LLLBounds.embed C)) :
    ∃ b : Module.Basis (Fin n) ℝ (E n), (b : Fin n→E n)=EdgeSublinearMWIS.Main.LLLBounds.embed C :=by
  refine ⟨basisOfLinearIndependentOfCardEqFinrank lc (by simp [E,finrank_euclideanSpace]),?_⟩
  exact coe_basisOfLinearIndependentOfCardEqFinrank _ _
theorem closeOrBranch {k : ℕ} (A X : Mat (k+1)) (Apos : A.PosDef) (c : Fin (k+1)→ℝ)
    (U V : Matrix (Fin (k+1)) (Fin (k+1)) ℤ) (unit : U*V=1)
    (b : Module.Basis (Fin (k+1)) ℝ (E (k+1))) (red : IsReduced b)
    (D eps : ℝ) (hd : 0 < D) (he : 0 < eps) (tiny : 2*eps ≤ 1)
    (cols : ∀ i j,b i j=D*(X*rows U) j i)
    (metric : ∀ x : Fin (k+1)→ℝ,x ⬝ᵥ (A⁻¹ *ᵥ x) ≤ ∑ i,(X *ᵥ x) i^2 ∧
      (∑ i,(X *ᵥ x) i^2) ≤ 4*(x ⬝ᵥ (A⁻¹ *ᵥ x)))
    (det : A⁻¹.det ≤ X.det^2)
    (H : ℕ) (capacity : ((k:ℝ)+1)*2^k ≤ eps*H) :
    let v:=rows V *ᵥ c
    let z:=fun i=>round (v i)
    let p:=rows U *ᵥ ofZ z
    if ∀ j,(∑ i,((X*rows U) i j)^2) ≤ (2*eps/((k:ℝ)+1))^2 then
      (c-p) ⬝ᵥ (A⁻¹ *ᵥ (c-p)) ≤ eps^2 ∧ 1 ≤ Real.sqrt A.det
    else
      ∀ z : Fin (k+1)→ℤ,let q:=rows U *ᵥ ofZ z
      (q-c) ⬝ᵥ (A⁻¹ *ᵥ (q-c)) ≤ 1 →
      z (Fin.last k) ∈ Finset.Icc (⌊v (Fin.last k)⌋-(H:ℤ)) (⌊v (Fin.last k)⌋+(H:ℤ)) :=by
  classical
  dsimp only
  let L:=D • X
  let M:=L*rows U
  let y:=image L c
  let v:=rows V *ᵥ c
  let z0:=fun i=>round (v i)
  let p:=rows U *ᵥ ofZ z0
  have col : ∀ i j,b i j=M j i :=by intro i j;simpa [M,L,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul] using cols i j
  have uv : rows U*rows V=1 :=by simpa only [rows,map_mul,map_one] using congrArg ((Int.castRingHom ℝ).mapMatrix) unit
  have center : image M v=y :=by rw [image_mul];dsimp only [v];rw [Matrix.mulVec_mulVec,uv,Matrix.one_mulVec]
  have crd (i : Fin (k+1)) : b.repr y i=v i :=center ▸ image_coords b M col v i
  have atPoint (z : Fin (k+1)→ℤ) : latticePoint b z=image L (rows U *ᵥ ofZ z) :=
    (image_sum b M col (ofZ z)).trans (image_mul _ _ _)
  have rnd : rounded b y=z0 :=by funext i;exact congrArg round (crd i)
  have normCol (j : Fin (k+1)) : ‖b j‖^2=D^2*(∑ i,((X*rows U) i j)^2) :=by
    rw [EuclideanSpace.real_norm_sq_eq,Finset.mul_sum];simp_rw [cols,mul_pow]
  have npos : 0 < (k:ℝ)+1 :=by positivity
  have epB : 2*(D*eps)/((k:ℝ)+1)= D*(2*eps/((k:ℝ)+1)) :=by ring
  have crit (j : Fin (k+1)) : ‖b j‖ ≤ 2*(D*eps)/((k:ℝ)+1) ↔ (∑ i,((X*rows U) i j)^2) ≤ (2*eps/((k:ℝ)+1))^2 :=by
    rw [←sq_le_sq₀ (norm_nonneg _) (by positivity),normCol,epB,mul_pow]
    exact mul_le_mul_iff_right₀ (sq_pos_of_pos hd)
  have hg:=PackingLastDirection.scaledDichotomy b red y (D*eps) (2*D) (by positivity) (by positivity) H
    (by nlinarith only [mul_le_mul_of_nonneg_left capacity hd.le])
  by_cases small : ∀ j,(∑ i,((X*rows U) i j)^2) ≤ (2*eps/((k:ℝ)+1))^2
  · rw [if_pos small];rw [if_pos (fun j=>(crit j).2 (small j)),rnd,atPoint,←image_sub,image_scale,norm_smul,Real.norm_eq_abs,abs_of_pos hd] at hg
    have now : ‖image X (c-p)‖ ≤ eps :=le_of_mul_le_mul_left hg hd
    constructor
    · exact (metric (c-p)).1.trans ((image_squared X (c-p)) ▸ pow_le_pow_left₀ (norm_nonneg _) now 2)
    · have du : U.det ≠ 0 :=by intro h;have dv:=congrArg Matrix.det unit;rw [Matrix.det_mul,h,zero_mul,Matrix.det_one] at dv;exact zero_ne_one dv
      apply PackingLatticeVolume.volumeFloor (n:=k+1) (by omega) A X Apos U du det
      intro i j
      have entry : ((X*rows U) i j)^2 ≤ (2*eps/((k:ℝ)+1))^2 :=
        (Finset.single_le_sum (fun l _=>sq_nonneg ((X*rows U) l j)) (Finset.mem_univ i)).trans (small j)
      have ab := (sq_le_sq₀ (abs_nonneg ((X*rows U) i j)) (by positivity : 0 ≤ 2*eps/((k:ℝ)+1))).mp (by simpa only [sq_abs] using entry)
      rw [Nat.cast_add,Nat.cast_one];exact ab.trans (div_le_div_of_nonneg_right tiny npos.le)
  · rw [if_neg small];rw [if_neg (fun h=>small (fun j=>(crit j).1 (h j)))] at hg
    intro z hz
    let q:=rows U *ᵥ ofZ z
    have e : ‖image X (q-c)‖ ≤ 2 :=by
      apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)).mp
      rw [image_squared];exact (metric (q-c)).2.trans (by nlinarith only [hz] : 4*((q-c) ⬝ᵥ (A⁻¹ *ᵥ (q-c))) ≤ 2^2)
    have h : ‖latticePoint b z-y‖ ≤ 2*D :=by
      rw [atPoint,show y=image L c from rfl,←image_sub,image_scale,norm_smul,Real.norm_eq_abs,abs_of_pos hd]
      exact (mul_le_mul_of_nonneg_left e hd.le).trans_eq (mul_comm _ _)
    simpa only [crd] using hg z h
end PackingEllipsoidBasis
end
end

section
open Matrix Finset OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine PackingNativeMetric PackingNativeMatrices PackingRationalMetric PackingUniformClock
open PackingNativeInverse PackingDecodedLattice PackingLatticePreparation PackingLatticeClock
open EdgeSublinearMWIS.Main.LLLBounds LLLFactor.RedBasis
open EdgeSublinearMWIS.Main.GLS EllipsoidRounding
noncomputable section
namespace PackingNodePlan
set_option maxHeartbeats 700000
set_option maxRecDepth 6000
abbrev Result:=SignedMatrix×(SignedMatrix×SignedMatrix)
def metricHeight (n s : ℕ) :=8^(n+1)*(ihgt n s+1)
def budget (n s : ℕ) :=n+s+ihgt n s+metricHeight n s+4
def plan (f : SignedMatrix→SignedMatrix) (M : SignedMatrix) :=
  let X:=f (symInv M)
  (X,change X)
def machine {f : SignedMatrix→SignedMatrix} (R : Realizer f) : Realizer (plan f) :=
  (symR.comp R).comp ((Realizer.id (α:=SignedMatrix)).pair changeR)
theorem realInverse {n : ℕ} (A : MatQ n) (pd : (realShape A).PosDef) : realShape A⁻¹=(realShape A)⁻¹ :=by
  have d : IsUnit A.det :=by
    apply isUnit_iff_ne_zero.mpr;intro zero
    have q:=pd.det_pos;rw [show (realShape A).det=(A.det:ℝ) from (Rat.cast_det A).symm,zero,Rat.cast_zero] at q;exact (lt_irrefl _ q)
  let F : MatQ n →+* Matrix (Fin n) (Fin n) ℝ :=(Rat.castHom ℝ).mapMatrix
  have t:=congrArg F (Matrix.mul_nonsing_inv A d)
  rw [map_mul,map_one] at t
  exact (Matrix.inv_eq_right_inv t).symm
structure Instance where
  n : ℕ
  s : ℕ
  A : MatQ n
  dim : 0<n
  positive : (realShape A).PosDef
  height : Height s A
def useful {n s : ℕ} (A X : MatQ n) (U V C : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  Correct X U V C ∧ Height (metricHeight n s) X ∧
  Height (changeHeight n (metricHeight n s)) (liftQ U) ∧ Height (changeHeight n (metricHeight n s)) (liftQ V) ∧
  (∀ x : Fin n→ℝ,x ⬝ᵥ ((realShape A)⁻¹ *ᵥ x) ≤ ∑ i,(realShape X *ᵥ x) i^2 ∧
    (∑ i,(realShape X *ᵥ x) i^2) ≤ 4*(x ⬝ᵥ ((realShape A)⁻¹ *ᵥ x))) ∧
  (realShape A)⁻¹.det ≤ (realShape X).det^2
theorem built :
    ∃ (F : SignedMatrix→Result) (machine : Realizer F) (P : Polynomial ℕ),
      ∀ n s (A : MatQ n),0<n → (realShape A).PosDef → Height s A →
      ∃ (X : MatQ n) (U V C : Matrix (Fin n) (Fin n) ℤ),
        F (rectangle A)=(rectangle X,rectangle (liftQ U),rectangle (liftQ V)) ∧ useful (s:=s) A X U V C ∧
        machine.time (rectangle A) ≤ P.eval (budget n s) :=by
  obtain ⟨f,R,p,native⟩:=RationalQuadraticForm.binary_euclidean_approximation
  let L:=fun I : Instance=>budget I.n I.s
  let a:=fun I : Instance=>rectangle I.A
  have nb : Bound L Instance.n :=(Bound.input L).of_le (fun I=>by dsimp [L,budget];omega)
  have sb : Bound L Instance.s :=(Bound.input L).of_le (fun I=>by dsimp [L,budget];omega)
  have mb : Bound L (fun I=>metricHeight I.n I.s) :=(Bound.input L).of_le (fun I=>by dsimp [L,budget];omega)
  have sz:=rectVolume Instance.A Instance.height nb sb
  have first:=symCost L Instance.n Instance.s Instance.A Instance.positive Instance.height sz nb sb
  have inv (I : Instance) :=symExact I.A I.positive I.height
  have pos (I : Instance) : (realShape I.A⁻¹).PosDef :=by rw [realInverse I.A I.positive];exact I.positive.inv
  choose X val time size metric det using fun I : Instance=> native I.n (ihgt I.n I.s) I.A⁻¹ (pos I) (inv I).2
  have coded (I : Instance) : f (symInv (a I))=rectangle (X I) :=by dsimp [a];rw [(inv I).1];exact val I
  have heightX (I : Instance) : Height (metricHeight I.n I.s) (X I) :=size I
  have correctMetric (I : Instance) (x : Fin I.n→ℝ) :=metric I x
  have invertible (I : Instance) : IsUnit (X I).det :=by
    apply isUnit_iff_ne_zero.mpr;intro zero
    have z : (realShape (X I)).det=0 :=by rw [show (realShape (X I)).det=((X I).det:ℝ) from (Rat.cast_det _).symm,zero,Rat.cast_zero]
    have imp:=det I;rw [z,zero_pow (by decide : 2≠0)] at imp
    exact (not_lt_of_ge imp) (pos I).det_pos
  have vX:=rectVolume X heightX nb mb
  have cash : Bound L (fun I=>2*cells I.n (metricHeight I.n I.s)+1+I.n+2) :=by
    have cellsB:=(nb.mul ((nb.mul (((Bound.const L 16).mul (mb.add (Bound.const L 2))).add (Bound.const L 1))).add (Bound.const L 2))).add (Bound.const L 1)
    exact ((((Bound.const L 2).mul cellsB).add (Bound.const L 1)).add nb).add (Bound.const L 2)
  have core : Runs R (fun I=>symInv (a I)) L :=by
    constructor
    · apply (cash.poly p).of_le;intro I;dsimp only [a];rw [(inv I).1];exact time I
    · apply vX.of_le;intro I;rw [coded]
  have id:=Runs.poly (linear_polynomial (linear_id (α:=SignedMatrix))) _ L vX
  have changeC:=changeCost L Instance.n _ X Instance.dim invertible heightX nb mb
  have result : Runs ((Realizer.id (α:=SignedMatrix)).pair changeR) (fun I=>f (symInv (a I))) L :=by
    simpa only [coded] using id.pair vX changeC
  have clock:=((first.comp core).comp result).combine
  obtain ⟨P,pb⟩:=clock
  refine ⟨plan f,machine R,P,?_⟩;intro n s A nn pd h
  let I : Instance:=⟨n,s,A,nn,pd,h⟩
  obtain ⟨U,V,C,returned,good,us,vs⟩:=changeExact (X I) nn (invertible I) (heightX I)
  refine ⟨X I,U,V,C,?_,⟨good,heightX I,us,vs,?_,?_⟩,(pb I).1⟩
  · change (f (symInv (a I)),change (f (symInv (a I))))=_
    rw [coded,returned]
  · intro x;simpa only [←realInverse A pd] using metric I x
  · simpa only [←realInverse A pd] using det I
end PackingNodePlan
end
end

section
open Matrix OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine PackingNativeMetric PackingNativeMatrices
noncomputable section
namespace PackingBranchTape
set_option maxHeartbeats 700000
theorem floorDivision_polynomial : PolyBound floorDivisionRealizer := polynomial_comp (linear_polynomial linear_snd) divide_polynomial

theorem floorRoundUp_polynomial : PolyBound floorRoundUpRealizer := polynomial_comp
   (polynomial_pair (linear_polynomial linear_fst)
     (polynomial_comp (polynomial_comp (polynomial_comp floorDivision_polynomial (linear_polynomial linear_snd)) trim_polynomial) (linear_polynomial nonempty_linear)))
   (linear_polynomial linear_and)

theorem floorIncrement_polynomial : PolyBound floorIncrementRealizer := polynomial_comp
   (polynomial_pair floorRoundUp_polynomial (linear_polynomial linear_id))
   (polynomial_choose (linear_polynomial (linear_constant [true])) (linear_polynomial (linear_constant ([]:List Bool))))

theorem floorMagnitude_polynomial : PolyBound floorMagnitudeRealizer := polynomial_comp
   (polynomial_pair (polynomial_comp floorDivision_polynomial (linear_polynomial linear_fst)) floorIncrement_polynomial) sumWords_polynomial


 theorem trim_empty_iff_zero (A : List Bool) : (trim A).isEmpty=true ↔ value A=0 := by
   constructor
   · intro h
     have he : trim A=[] := List.isEmpty_iff.mp h
     have hv := trim_value A
     rw [he] at hv
     simpa only [value] using hv.symm
   · intro h
     by_contra hn
     have hne : trim A≠[] := by intro he; simp [he] at hn
     have hp := BinaryGcd.value_positive (trim A) (trim_idem A) hne
     rw [trim_value,h] at hp
     omega

 theorem floorRoundUp_iff (s : SignedWords) (hd : 0< value s.2.2) :
     floorRoundUp s=true ↔ s.1=true ∧ value s.2.1%value s.2.2≠0 := by
   simp only [floorRoundUp,Bool.and_eq_true,Bool.not_eq_true']
   have he : (trim (floorDivision s).2).isEmpty=false ↔ value s.2.1%value s.2.2≠0 := by
     rw [Bool.eq_false_iff]
     have hz : (trim (floorDivision s).2).isEmpty=true ↔ value s.2.1%value s.2.2=0 := by
       simpa only [floorDivision,(divide_value _ _ hd).2] using trim_empty_iff_zero (floorDivision s).2
     exact not_congr hz
   rw [he]

 theorem floorMagnitude_value (s : SignedWords) (hd : 0< value s.2.2) :
     value (floorMagnitude s)=value s.2.1/value s.2.2+
       if s.1=true ∧ value s.2.1%value s.2.2≠0 then 1 else 0 := by
   rw [floorMagnitude,sumWords_value,floorDivision,(divide_value _ _ hd).1]
   dsimp only [floorIncrement]
   by_cases h : floorRoundUp s=true
   · rw [if_pos h,if_pos ((floorRoundUp_iff s hd).mp h)]
     simp [value]
   · rw [if_neg h,if_neg (by intro hh; exact h ((floorRoundUp_iff s hd).mpr hh))]
     simp [value]

 theorem floor_nat_fraction (a d : ℕ) (_hd : 0< d) :
     Int.floor ((a:ℚ)/d)=(a/d:ℕ) := by
   rw [Rat.floor_natCast_div_natCast]
   rfl

 theorem floor_neg_nat_fraction (a d : ℕ) (hd : 0< d) :
     Int.floor (-(a:ℚ)/d)= -((a/d+(if a%d≠0 then 1 else 0):ℕ):ℤ) := by
   have hdZ : (0:ℤ)< d := by exact_mod_cast hd
   have hdiv : ((d:ℤ)∣(a:ℤ)) ↔ a%d=0 := by
     rw [Int.natCast_dvd_natCast,Nat.dvd_iff_mod_eq_zero]
   rw [←Int.cast_natCast a,←Int.cast_neg,Rat.floor_intCast_div_natCast,Int.neg_ediv]
   rw [Int.sign_eq_one_of_pos hdZ]
   by_cases he : a%d=0
   · simp only [hdiv,he,if_true,not_true_eq_false,if_false,Nat.add_zero,sub_zero]
     rfl
   · simp only [hdiv,he,if_false,not_false_eq_true,if_true,Nat.cast_add,Nat.cast_one]
     rw [Int.natCast_ediv]
     simp only [if_pos he,Nat.cast_one]
     ring

theorem signedFloorWords_correct (s : SignedWords) (hd : 0< value s.2.2) :
     signedFractionValue (signedFloorWords s)=(Int.floor (signedFractionValue s):ℚ) := by
   rcases s with ⟨b,N,D⟩
   rw [signedFloorWords,signedFractionValue]
   simp only [value,Bool.toNat_true,Nat.mul_zero,Nat.add_zero,Int.cast_one,div_one]
   cases b
   · rw [signedValue,floorMagnitude_value _ hd]
     simp only [Bool.false_eq_true,false_and,if_false,Nat.add_zero,signedFractionValue,signedValue,Int.cast_natCast]
     rw [floor_nat_fraction _ _ hd]
     simp only [Nat.cast_one,div_one]
     simp only [Int.cast_natCast]
   · rw [signedValue,floorMagnitude_value _ hd]
     simp only [if_true,true_and,signedFractionValue,signedValue,Int.cast_natCast,Int.cast_neg]
     rw [floor_neg_nat_fraction _ _ hd]
     simp only [Int.cast_neg,Int.cast_natCast,Nat.cast_one,div_one]


theorem powerTwoWord_polynomial : PolyBound powerTwoWordRealizer :=
   polynomial_comp (polynomial_pair (polynomial_comp (linear_polynomial
     (linear_pair linear_id (linear_constant false))) replicateList_polynomial)
       (linear_polynomial (linear_constant [true]))) appendBits_polynomial
 theorem powerTwoWord_value (k : ℕ) : value (powerTwoWord k)=2^k := by
   induction k with
   | zero => simp [powerTwoWord,value]
   | succ k ih =>
     have he : powerTwoWord (k+1)=false::powerTwoWord k := by simp only [powerTwoWord,List.replicate_succ,List.cons_append]
     rw [he,value,Bool.toNat_false,zero_add,ih,pow_succ]
     omega


theorem dyadicUnitWord_polynomial : PolyBound dyadicUnitWordRealizer := polynomial_pair
   (linear_polynomial (linear_constant false)) (polynomial_pair (linear_polynomial (linear_constant [true])) powerTwoWord_polynomial)
 theorem dyadicUnitWord_den (p : ℕ) : 0< value (dyadicUnitWord p).2.2 := by change 0< value (powerTwoWord p); rw [powerTwoWord_value]; positivity
 theorem dyadicUnitWord_value (p : ℕ) : signedFractionValue (dyadicUnitWord p)=1/(2:ℚ)^p := by
   simp [dyadicUnitWord,signedFractionValue,signedValue,powerTwoWord_value,value]


def floorCode (w : SignedWords) :=normalize (signedFloorWords w)
def floorP : Fast floorCode :=
  (fstP.pairP ((⟨floorMagnitudeRealizer,floorMagnitude_polynomial⟩ : Fast floorMagnitude).pairP (constP [true]))).thenP normalizeP
theorem floorExact (q : ℚ) : floorCode (word q)=word (⌊q⌋:ℤ) :=by
  apply normalizeEq
  refine ⟨by change 0<value [true];decide,?_⟩
  rw [signedFloorWords_correct _ (reprWord q).1,(reprWord q).2]
def add (s : SignedWords×SignedWords) :=normalize (canonicalAdd s)
def addP : Fast add :=(⟨canonicalAddRealizer,canonicalAdd_polynomial⟩ : Fast canonicalAdd).thenP normalizeP
theorem addExact (q r : ℚ) : add (word q,word r)=word (q+r) :=by
  apply normalizeEq
  have u:=reprWord q;have v:=reprWord r
  exact ⟨canonicalAdd_denpos _ _ u.1 v.1,by rw [canonicalAdd_value _ _ u.1 v.1,u.2,v.2]⟩
def roundCode (w : SignedWords) :=floorCode (add (w,word (1/2)))
def roundP : Fast roundCode :=((idP.pairP (constP (word (1/2)))).thenP addP).thenP floorP
theorem roundExact (q : ℚ) : roundCode (word q)=word (round q:ℤ) :=by unfold roundCode;rw [addExact,floorExact,round_eq]
def dyadic (k : ℕ) :=normalize (dyadicUnitWord k)
def dyadicP : Fast dyadic :=(⟨dyadicUnitWordRealizer,dyadicUnitWord_polynomial⟩ : Fast dyadicUnitWord).thenP normalizeP
theorem dyadicExact (k : ℕ) : dyadic k=word (1/(2:ℚ)^k) :=normalizeEq ⟨dyadicUnitWord_den _,dyadicUnitWord_value _⟩
def natural (k : ℕ) :=normalize (naturalSignedWord k)
def naturalP : Fast natural :=(⟨naturalSignedWordRealizer,naturalSignedWord_polynomial⟩ : Fast naturalSignedWord).thenP normalizeP
theorem naturalExact (k : ℕ) : natural k=word (k:ℚ) :=normalizeEq ⟨unsignedInteger_den _,by rw [naturalSignedWord,Function.comp_apply,unsignedInteger_value,value_natBits]⟩
def matVec (s : SignedMatrix×SignedVector) :=s.1.map fun r=>dot (r,s.2)
def matVecP : Fast matVec :=env dotP
theorem matVecExact {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (v : Fin n→ℚ) : matVec (rectangle A,PackingNativeMatrices.vec v)=PackingNativeMatrices.vec (A *ᵥ v) :=by
  unfold matVec rectangle PackingNativeMatrices.vec;rw [List.map_ofFn];congr 1;funext j;exact dotEq _ _
def rounded (r : SignedVector) :=r.map roundCode
def roundedP : Fast rounded :=maps roundP
theorem roundedExact {n : ℕ} (v : Fin n→ℚ) : rounded (PackingNativeMatrices.vec v)=PackingNativeMatrices.vec (fun i=>(round (v i):ℚ)) :=by
  unfold rounded PackingNativeMatrices.vec;rw [List.map_ofFn];congr 1;funext i;exact roundExact _
def square (x : SignedWords) :=PackingNativeMetric.mulQ (x,x)
def squareP : Fast square :=(idP.pairP idP).thenP PackingNativeMetric.mulP
theorem squareExact (x : ℚ) : square (word x)=word (x^2) :=by unfold square;rw [PackingNativeMetric.mulEq,pow_two]
def epsilon (n : ℕ) :=dyadic (2*n+4)
def epsilonP : Fast epsilon :=(((constP 2).times idP).plus (constP 4)).thenP dyadicP
theorem epsilonExact (n : ℕ) : epsilon n=word (GLS.EllipsoidIteration.stepAccuracy n) :=dyadicExact _
def tolerance (n : ℕ) :=square (divQ (PackingNativeMetric.mulQ (word 2,epsilon n),natural n))
def toleranceP : Fast tolerance :=((((constP (word 2)).pairP epsilonP).thenP PackingNativeMetric.mulP).pairP naturalP |>.thenP divP).thenP squareP
theorem toleranceExact (n : ℕ) (h : 0<n) : tolerance n=word ((2*GLS.EllipsoidIteration.stepAccuracy n / n)^2) :=by
  unfold tolerance;rw [epsilonExact,naturalExact,PackingNativeMetric.mulEq,divEq _ _ (by exact_mod_cast h),squareExact]
def exceeds (s : SignedVector×SignedWords) :=rawLess (s.2,dot (s.1,s.1))
def overP : Fast exceeds :=(sndP.pairP ((fstP.pairP fstP).thenP dotP)).thenP ltP
def tall (s : SignedMatrix×SignedWords) :=decide (1≤(s.1.filter (fun r=>exceeds (r,s.2))).length)
def tallP : Fast tall :=
  let f:Fast (fun s : SignedMatrix×SignedWords=>s.1.filter (fun r=>exceeds (r,s.2))) :=⟨filterEnvironment overP.machine,filterEnvironment_polynomial overP.ok⟩
  ((constP 1).pairP (f.thenP listSize)).thenP natLeP
theorem tallExact {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (t : ℚ) : tall (rectangle A,word t)=true ↔ ∃ i,t<∑ j,(A i j)^2 :=by
  have test (r : Fin n→ℚ) : exceeds (PackingNativeMatrices.vec r,word t)=decide (t<∑ j,(r j)^2) :=by
    unfold exceeds;rw [dotEq];change rawLess (word t,word (r ⬝ᵥ r))=_
    have l:=ltOK t (r ⬝ᵥ r);rw [ratRead,ratRead] at l
    change rawLess (codeWords (rationalCode t),codeWords (rationalCode (r ⬝ᵥ r)))=_
    rw [l];apply Bool.eq_iff_iff.mpr
    constructor
    · intro h;apply decide_eq_true;simpa only [dotProduct,pow_two] using (of_decide_eq_true h : t < r ⬝ᵥ r)
    · intro h;apply decide_eq_true;simpa only [dotProduct,pow_two] using (of_decide_eq_true h : t < ∑ j,(r j)^2)
  simp only [tall,decide_eq_true_eq,Nat.succ_le_iff,List.length_pos_iff_exists_mem,List.mem_filter]
  constructor
  · rintro ⟨a,ha,flag⟩;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp ha
    exact ⟨i,of_decide_eq_true ((test (A i)).symm.trans flag)⟩
  · rintro ⟨i,h⟩;exact ⟨PackingNativeMatrices.vec (A i),List.mem_ofFn.mpr ⟨i,rfl⟩,(test (A i)).trans (decide_eq_true h)⟩
end PackingBranchTape
end
end

section
open Matrix Finset EdgeSublinearMWIS.Main.GLS
open RationalRounding EllipsoidRounding EllipsoidBounds EllipsoidCenter EllipsoidPrecision EllipsoidIteration
open PackingRationalMetric
noncomputable section
namespace PackingStoredShape
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℚ
def radius (B j : ℕ) : ℝ :=2^(B+2*j)
def height (B j n : ℕ) :=4*B+12*j+8*n+32
def inside {n : ℕ} (A : Mat n) (c : Fin n→ℚ) (x : Fin n→ℝ) :=
  (x-Cast.realVector c) ⬝ᵥ ((realShape A)⁻¹ *ᵥ (x-Cast.realVector c)) ≤ 1
end PackingStoredShape
end
end

section
open Matrix Finset OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine PackingNativeMetric PackingNativeMatrices PackingRationalMetric PackingUniformClock
open PackingNativeInverse PackingDecodedLattice PackingLatticePreparation PackingLatticeClock PackingNodePlan PackingBranchTape
open EdgeSublinearMWIS.Main.LLLBounds LLLFactor.RedBasis EdgeSublinearMWIS.Main.GLS EllipsoidRounding EllipsoidIteration
noncomputable section
open scoped Classical
namespace PackingNodeChoice
set_option maxHeartbeats 600000
abbrev Request:=Result×SignedVector
abbrev Reply:=Bool×(SignedVector×SignedWords)
def coords (s : Request) :=matVec (s.1.2.2,s.2)
def coordsP : Fast coords :=(((fstP.thenP sndP).thenP sndP).pairP sndP).thenP matVecP
def point (s : Request) :=matVec (s.1.2.1,rounded (coords s))
def pointP : Fast point :=(((fstP.thenP sndP).thenP fstP).pairP (coordsP.thenP roundedP)).thenP matVecP
def last (v : SignedVector) :=(v.drop v.length.pred).headD wzero
def lastP : Fast last :=(idP.pairP (listSize.thenP (⟨Realizer.pred,linear_polynomial natPred_linear⟩ : Fast Nat.pred))).thenP (look wzero)
theorem lastExact {k : ℕ} (x : Fin (k+1)→ℚ) : last (PackingNativeMatrices.vec x)=word (x (Fin.last k)) :=by
  have hk : k < (PackingNativeMatrices.vec x).length :=by simp only [PackingNativeMatrices.vec,List.length_ofFn];omega
  unfold last;rw [show (PackingNativeMatrices.vec x).length.pred=k by simp only [PackingNativeMatrices.vec,List.length_ofFn,Nat.pred_succ],List.headD_eq_head?_getD,List.head?_drop,List.getElem?_eq_getElem hk]
  exact List.getElem_ofFn _
def large (s : Request) :=tall (trans (product (s.1.1,s.1.2.1)),tolerance s.1.1.length)
def largeP : Fast large :=
  let X : Fast (fun s : Request=>s.1.1) :=fstP.thenP fstP
  let U : Fast (fun s : Request=>s.1.2.1) :=(fstP.thenP sndP).thenP fstP
  ((((X.pairP U).thenP productP).thenP transP).pairP ((X.thenP listSize).thenP toleranceP)).thenP tallP
def decideAction (s : Request) : Reply :=(large s,point s,floorCode (last (coords s)))
def actionP : Fast decideAction :=largeP.pairP (pointP.pairP ((coordsP.thenP lastP).thenP floorP))
abbrev ZMat (n : ℕ) :=Matrix (Fin n) (Fin n) ℤ
abbrev coordinate {n : ℕ} (V : ZMat n) (c : Fin n→ℚ) :=liftQ V *ᵥ c
def candidate {n : ℕ} (U V : ZMat n) (c : Fin n→ℚ) :=U *ᵥ (fun i=> round ((coordinate V c) i))
def largeColumn {n : ℕ} (X : MatQ n) (U : ZMat n) : Prop :=
  ∃ j,(2*stepAccuracy n/(n:ℚ))^2<∑ i,((X*liftQ U) i j)^2
theorem zproduct {n : ℕ} (U : ZMat n) (z : Fin n→ℤ) :
    (liftQ U *ᵥ (fun i=>(z i:ℚ)))=fun i=>((U *ᵥ z) i:ℚ) :=by
  funext i;simp [liftQ,Matrix.mulVec,dotProduct,RingHom.mapMatrix_apply]
theorem computed {k : ℕ} (X : MatQ (k+1)) (U V : ZMat (k+1)) (c : Fin (k+1)→ℚ) :
    decideAction ((rectangle X,rectangle (liftQ U),rectangle (liftQ V)),PackingNativeMatrices.vec c)=
      (decide (largeColumn X U),PackingNativeMatrices.vec (fun i=>(candidate U V c i:ℚ)),word (⌊coordinate V c (Fin.last k)⌋:ℤ)) :=by
  classical
  let req : Request:=((rectangle X,rectangle (liftQ U),rectangle (liftQ V)),PackingNativeMatrices.vec c)
  have v : coords req=PackingNativeMatrices.vec (coordinate V c) :=matVecExact _ _
  have p : point req=PackingNativeMatrices.vec (fun i=>(candidate U V c i:ℚ)) :=by
    unfold point;rw [v,roundedExact]
    change matVec (rectangle (liftQ U),_)=_
    rw [matVecExact,zproduct];rfl
  have flag : large req=decide (largeColumn X U) :=by
    unfold large
    change tall (trans (product (rectangle X,rectangle (liftQ U))),tolerance (rectangle X).length)=_
    rw [productExact,transExact,show (rectangle X).length=k+1 by simp [rectangle],toleranceExact _ (by omega)]
    apply Bool.eq_iff_iff.mpr
    rw [tallExact,decide_eq_true_eq];rfl
  change (large req,point req,floorCode (last (coords req)))=_
  rw [flag,p,v,lastExact,floorExact]
def width (n : ℕ) :=n*2^(3*n+4)
theorem capacity (k : ℕ) : ((k:ℝ)+1)*2^k ≤ (stepAccuracy (k+1):ℝ)*(width (k+1):ℕ) :=by
  have h : k ≤ k+1 :=by omega
  have hp : (2:ℝ)^k ≤ (2:ℝ)^(k+1) :=pow_le_pow_right₀ (by norm_num) h
  have e : 3*(k+1)+4=(2*(k+1)+4)+(k+1) :=by omega
  simp only [stepAccuracy,width,Nat.cast_mul,Nat.cast_pow,Nat.cast_two,Nat.cast_add,Nat.cast_one,Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat]
  have split : (2:ℝ)^(3*(k+1)+4)=(2:ℝ)^(2*(k+1)+4)*2^(k+1) :=by rw [e,pow_add]
  rw [split]
  calc
    _ ≤ ((k:ℝ)+1)*2^(k+1) :=mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ :=by field_simp
theorem realU {n : ℕ} (U : ZMat n) : realShape (liftQ U)=PackingEllipsoidBasis.rows U :=by ext i j;exact Rat.cast_intCast _
theorem vcoords {n : ℕ} (V : ZMat n) (c : Fin n→ℚ) :
    (PackingEllipsoidBasis.rows V *ᵥ Cast.realVector c)=Cast.realVector (coordinate V c) :=by
  funext i;simp [coordinate,Cast.realVector,PackingEllipsoidBasis.rows,Matrix.mulVec,dotProduct,liftQ,RingHom.mapMatrix_apply]
theorem pcoords {n : ℕ} (U : ZMat n) (z : Fin n→ℤ) :
    (PackingEllipsoidBasis.rows U *ᵥ PackingEllipsoidBasis.ofZ z)=PackingEllipsoidBasis.ofZ (U *ᵥ z) :=by
  funext i;simp [PackingEllipsoidBasis.ofZ,PackingEllipsoidBasis.rows,Matrix.mulVec,dotProduct,RingHom.mapMatrix_apply]
theorem decision {k s : ℕ} (A X : MatQ (k+1)) (pd : (realShape A).PosDef) (U V C : ZMat (k+1))
    (prep : useful (s:=s) A X U V C) (c : Fin (k+1)→ℚ) :
    if largeColumn X U then
      ∀ z : Fin (k+1)→ℤ,PackingStoredShape.inside A c (PackingEllipsoidBasis.ofZ (U *ᵥ z)) →
        z (Fin.last k) ∈ Finset.Icc (⌊coordinate V c (Fin.last k)⌋-(width (k+1):ℤ)) (⌊coordinate V c (Fin.last k)⌋+(width (k+1):ℤ))
    else
      let p:=PackingEllipsoidBasis.ofZ (candidate U V c)
      (Cast.realVector c-p) ⬝ᵥ ((realShape A)⁻¹ *ᵥ (Cast.realVector c-p)) ≤ (stepAccuracy (k+1):ℝ)^2 ∧ 1 ≤ Real.sqrt (realShape A).det :=by
  classical
  obtain ⟨⟨uv,vu,rel,li,red⟩,_,_,_,met,d⟩:=prep
  obtain ⟨b,hb⟩:=PackingEllipsoidBasis.embeddedBasis C li
  have r : IsReduced b :=hb ▸ red
  let D:=(InverseMath.matrixDen X:ℝ)
  have dp : 0<D :=by dsimp [D];exact_mod_cast matrixDen_pos X
  have realProduct : realShape (X*liftQ U)=realShape X*PackingEllipsoidBasis.rows U :=by rw [←realU U];exact map_mul ((Rat.castHom ℝ).mapMatrix) X (liftQ U)
  have cols (i j : Fin (k+1)) : b i j=D*(realShape X*PackingEllipsoidBasis.rows U) j i :=by
    change ((b : Fin (k+1)→_) i) j=_;rw [hb,←realProduct]
    change (C i j:ℝ)=D*((X*liftQ U) j i:ℝ)
    have q:=congrFun (congrFun rel j) i
    change (C i j:ℚ)=(InverseMath.matrixDen X:ℚ)*(X*liftQ U) j i at q
    dsimp [D];exact_mod_cast q
  have ep : 0<(stepAccuracy (k+1):ℝ) :=by exact_mod_cast stepAccuracy_pos _
  have tiny : 2*(stepAccuracy (k+1):ℝ) ≤ 1 :=by
    simp only [stepAccuracy,Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat];rw [mul_one_div]
    apply (div_le_one (by positivity)).mpr
    simpa only [pow_one] using (show (2:ℝ)^1 ≤ (2:ℝ)^(2*(k+1)+4) by apply pow_le_pow_right₀ (by norm_num);omega)
  have ans:=PackingEllipsoidBasis.closeOrBranch (realShape A) (realShape X) pd (Cast.realVector c) U V uv b r D (stepAccuracy (k+1):ℝ) dp ep tiny cols met d _ (capacity k)
  dsimp only at ans
  let small:=∀ j,(∑ i,((realShape X*PackingEllipsoidBasis.rows U) i j)^2) ≤ (2*(stepAccuracy (k+1):ℝ)/((k:ℝ)+1))^2
  have iff : small ↔ ¬largeColumn X U :=by
    dsimp only [small,largeColumn];simp only [not_exists,not_lt,←realProduct,realShape]
    constructor <;> intro h j <;> exact_mod_cast h j
  have round' (x : ℚ) : round (x:ℝ)=round x :=Rat.round_cast x
  have floor' (x : ℚ) : ⌊(x:ℝ)⌋=⌊x⌋ :=Rat.floor_cast x
  rw [vcoords] at ans
  by_cases h : largeColumn X U
  · rw [if_pos h];rw [if_neg (fun hs=>iff.1 hs h)] at ans
    intro z hz
    simpa only [Cast.realVector,floor',pcoords] using ans z (by rwa [pcoords])
  · rw [if_neg h];rw [if_pos (iff.2 h)] at ans
    simpa only [Cast.realVector,round',pcoords,candidate] using ans
end PackingNodeChoice
end
end

section
open Matrix OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine PackingNativeMetric PackingNativeMatrices PackingRationalMetric PackingUniformClock
open PackingNativeInverse PackingDecodedLattice PackingLatticePreparation PackingLatticeClock PackingNodePlan PackingNodeChoice
open EdgeSublinearMWIS.Main.GLS EllipsoidRounding EllipsoidIteration
noncomputable section
open scoped Classical
namespace PackingPhysicalBranch
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
def levelBudget (n s : ℕ) :=2^(20*(n+2))*(s+1)
theorem bounds (n s : ℕ) : budget n s ≤ levelBudget n s ∧ changeHeight n (metricHeight n s) ≤ levelBudget n s :=by
  let T:=2^(n+1)
  have nt : n ≤ T :=(Nat.lt_two_pow_self (n:=n)).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have rewrite8 : 8^(n+1)=T^3 :=by dsimp [T];rw [←pow_mul,show (8:ℕ)=2^3 from rfl,←pow_mul,Nat.mul_comm]
  have ans (m : ℕ) (positive : 0 < m) : m+s+ihgt m s+m^3*(ihgt m s+1)+4 ≤ (2*m)^20*(s+1) ∧
      changeHeight m (m^3*(ihgt m s+1)) ≤ (2*m)^20*(s+1) :=by
    cases m with
    | zero=>omega
    | succ m=>simp only [changeHeight,initialHeight,returnedHeight,PackingNativeInverse.inverseHeight,ihgt];constructor <;> ring_nf <;> omega
  have reduce : (2*T)^20*(s+1)=levelBudget n s :=by dsimp [T,levelBudget];rw [←pow_succ',←pow_mul,show (n+1+1)*20=20*(n+2) by omega]
  obtain ⟨a,b⟩:=ans T (by dsimp [T];positivity);rw [reduce] at a b
  constructor
  · apply le_trans _ a
    unfold budget metricHeight ihgt;rw [rewrite8];gcongr
  · apply le_trans _ b
    unfold metricHeight;rw [rewrite8]
    simp only [changeHeight,initialHeight,returnedHeight,PackingNativeInverse.inverseHeight,ihgt]
    gcongr
abbrev Output:=Reply×(SignedMatrix×SignedMatrix)
def evaluate (F : SignedMatrix→Result) (p : SignedMatrix×SignedVector) : Output :=
  let r:=F p.1
  (decideAction (r,p.2),r.2)
def continuation (p : Result×SignedVector) :=(decideAction p,p.1.2)
def contP : Fast continuation :=actionP.pairP (fstP.thenP sndP)
def engine {F : SignedMatrix→Result} (R : Realizer F) : Realizer (evaluate F) :=
  (((Realizer.fst (α:=SignedMatrix) (β:=SignedVector)).comp R).pair Realizer.snd).comp contP.machine
structure Input extends Instance where
  c : Fin n→ℚ
  cb : ∀ i,Fits s (c i)
theorem vecVolume {ι : Type} {L n s : ι→ℕ} (v : ∀ i,Fin (n i)→ℚ) (h : ∀ i j,Fits (s i) (v i j)) (nb : Bound L n) (sb : Bound L s) :
    Bound L (fun i=>volume (PackingNativeMatrices.vec (v i))) :=by
  apply ((nb.mul (((Bound.const L 16).mul (sb.add (Bound.const L 2))).add (Bound.const L 1))).add (Bound.const L 1)).of_le
  intro i
  have len : (PackingNativeMatrices.vec (v i)).length=n i :=List.length_ofFn
  have ht:=volume_list_le (PackingNativeMatrices.vec (v i)) (16*(s i+2))
    (by intro w hw;obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hw;exact wordVolume (h i j))
  simpa only [len] using ht
theorem physical :
    ∃ (F : SignedMatrix×SignedVector→Output) (R : Realizer F) (P : Polynomial ℕ),
    ∀ (k s : ℕ) (A : MatQ (k+1)) (c : Fin (k+1)→ℚ),(realShape A).PosDef → Height s A → (∀ i,Fits s (c i)) →
    ∃ (U V : ZMat (k+1)) (flag : Bool), U*V=1 ∧ V*U=1 ∧
      Height (levelBudget (k+1) s) (liftQ U) ∧ Height (levelBudget (k+1) s) (liftQ V) ∧
      F (rectangle A,PackingNativeMatrices.vec c)=
        ((flag,PackingNativeMatrices.vec (fun i=>(candidate U V c i:ℚ)),word (⌊coordinate V c (Fin.last k)⌋:ℤ)),rectangle (liftQ U),rectangle (liftQ V)) ∧
      R.time (rectangle A,PackingNativeMatrices.vec c) ≤ P.eval (levelBudget (k+1) s) ∧
      (if flag then ∀ z : Fin (k+1)→ℤ,PackingStoredShape.inside A c (PackingEllipsoidBasis.ofZ (U *ᵥ z)) →
          z (Fin.last k) ∈ Finset.Icc (⌊coordinate V c (Fin.last k)⌋-(width (k+1):ℤ)) (⌊coordinate V c (Fin.last k)⌋+(width (k+1):ℤ))
       else let p:=PackingEllipsoidBasis.ofZ (candidate U V c)
            (Cast.realVector c-p) ⬝ᵥ ((realShape A)⁻¹ *ᵥ (Cast.realVector c-p)) ≤ (stepAccuracy (k+1):ℝ)^2 ∧ 1 ≤ Real.sqrt (realShape A).det) :=by
  obtain ⟨F,R,P,proved⟩:=built
  let L:=fun I : Input=>levelBudget I.n I.s
  let input:=fun I : Input=>(rectangle I.A,PackingNativeMatrices.vec I.c)
  have b : Bound L (fun I=>budget I.n I.s) :=(Bound.input L).of_le (fun I=>(bounds I.n I.s).1)
  have nb:=b.of_le (s:=fun I=>I.n) (fun I=>by unfold budget;omega)
  have sb:=b.of_le (s:=fun I=>I.s) (fun I=>by unfold budget;omega)
  have vb:=rectVolume (fun I : Input=>I.A) (fun I=>I.height) nb sb
  have vc:=vecVolume (fun I : Input=>I.c) (fun I=>I.cb) nb sb
  have full : Bound L (fun I=>volume (input I)) :=((vb.add vc).add (Bound.const L 1)).of_le (fun I=>by rw [show input I=(rectangle I.A,PackingNativeMatrices.vec I.c) from rfl,volume_pair])
  choose X U V C eq prop tm using fun I : Input=>proved I.n I.s I.A I.dim I.positive I.height
  have grow : Bound L (fun I=>changeHeight I.n (metricHeight I.n I.s)) :=(Bound.input L).of_le (fun I=>(bounds I.n I.s).2)
  have xV:=rectVolume X (fun I=>(prop I).2.1) nb (b.of_le (fun I=>by unfold budget;omega))
  have uV:=rectVolume (fun I=>liftQ (U I)) (fun I=>(prop I).2.2.1) nb grow
  have vV:=rectVolume (fun I=>liftQ (V I)) (fun I=>(prop I).2.2.2.1) nb grow
  have r : Runs R (fun I=>rectangle I.A) L :=by
    refine ⟨(b.poly P).of_le tm,?_⟩
    apply ((xV.add (sumVolume uV vV)).add (Bound.const L 1)).of_le;intro I;rw [eq,volume_pair]
  have l:=Runs.poly (linear_polynomial (linear_fst (α:=SignedMatrix) (β:=SignedVector))) input L full
  have j:=Runs.poly (linear_polynomial (linear_snd (α:=SignedMatrix) (β:=SignedVector))) input L full
  have both:=(l.comp r).pair full j
  obtain ⟨Q,t⟩:=(both.comp (Runs.poly contP.ok _ L both.2)).combine
  refine ⟨evaluate F,engine R,Q,?_⟩;intro k s A c pd a cb
  let I : Input:=⟨⟨k+1,s,A,by omega,pd,a⟩,c,cb⟩
  let g:=prop I
  let flag:=decide (largeColumn (X I) (U I))
  refine ⟨U I,V I,flag,g.1.1,g.1.2.1,fun i j=>widen (g.2.2.1 i j) (bounds _ _).2,fun i j=>widen (g.2.2.2.1 i j) (bounds _ _).2,?_,(t I).1,?_⟩
  · unfold evaluate;rw [show F (rectangle A)=_ from eq I];dsimp only [Prod.fst,Prod.snd];rw [PackingNodeChoice.computed]
  · simpa only [flag,decide_eq_true_eq] using PackingNodeChoice.decision A (X I) pd (U I) (V I) (C I) g c
end PackingPhysicalBranch
end
end

open Matrix OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack
open EdgeSublinearMWIS.Main.GLS EllipsoidRounding EllipsoidIteration
theorem solution :
    ∃ (F : SignedMatrix×SignedVector → (Bool×(SignedVector×SignedWords))×(SignedMatrix×SignedMatrix))
      (R : Realizer F) (P : Polynomial ℕ),
    ∀ (k s : ℕ) (A : Matrix (Fin (k+1)) (Fin (k+1)) ℚ) (c : Fin (k+1)→ℚ),
      (realShape A).PosDef → (∀ i j,(A i j).num.natAbs ≤ 2^s ∧ (A i j).den ≤ 2^s) →
      (∀ i,(c i).num.natAbs ≤ 2^s ∧ (c i).den ≤ 2^s) →
      let n:=k+1
      let M:=fun (a : Matrix (Fin n) (Fin n) ℚ)=>List.ofFn fun i=>List.ofFn fun j=>codeWords (rationalCode (a i j))
      let v:=fun (x : Fin n→ℚ)=>List.ofFn fun i=>codeWords (rationalCode (x i))
      let lift:=fun (U : Matrix (Fin n) (Fin n) ℤ)=>(Int.castRingHom ℚ).mapMatrix U
      let bound:=2^(20*(n+2))*(s+1)
      let h:=(n*2^(3*n+4):ℕ)
      ∃ (U V : Matrix (Fin n) (Fin n) ℤ) (flag : Bool),
        let o:=lift V *ᵥ c
        let p:=U *ᵥ (fun i=>round (o i))
        U*V=1 ∧ V*U=1 ∧
        (∀ i j,(lift U i j).num.natAbs ≤ 2^bound ∧ (lift U i j).den ≤ 2^bound) ∧
        (∀ i j,(lift V i j).num.natAbs ≤ 2^bound ∧ (lift V i j).den ≤ 2^bound) ∧
        F (M A,v c)=((flag,v (fun i=>(p i:ℚ)),codeWords (rationalCode (⌊o (Fin.last k)⌋:ℤ))),M (lift U),M (lift V)) ∧
        R.time (M A,v c) ≤ P.eval bound ∧
        (if flag then ∀ z : Fin n→ℤ,let d:=(fun i=>((U *ᵥ z) i:ℝ))-Cast.realVector c
                      d ⬝ᵥ ((realShape A)⁻¹ *ᵥ d) ≤ 1 →
                      z (Fin.last k) ∈ Finset.Icc (⌊o (Fin.last k)⌋-(h:ℤ)) (⌊o (Fin.last k)⌋+(h:ℤ))
         else let d:=Cast.realVector c-(fun i=>(p i:ℝ))
              d ⬝ᵥ ((realShape A)⁻¹ *ᵥ d) ≤ (stepAccuracy n:ℝ)^2 ∧ 1 ≤ Real.sqrt (realShape A).det) := PackingPhysicalBranch.physical
