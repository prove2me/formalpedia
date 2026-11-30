-- Prove2me | solution 1 for APSCounting893.Main.ordinary_matrix_determinant_coefficient_access
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:41:12.409567+00:00
-- url     : https://prove2.me/submissions/76088ece-8758-421f-95c6-7e9a1fd02c64

import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Mathlib.Tactic
import Theorems.hex_b8.hex_c4.Thm_APSCounting893_Main_augment_rational_coefficient_oracle
import Theorems.hex_8c.hex_4b.Thm_APSCounting893_Main_uniform_matrix_determinant_coefficient_access
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def boundedKroneckerPower (q : Word × (ℕ × ℕ)) : ℕ := q.2.1^(min q.2.2 q.1.length)
lemma native_boundedKroneckerPower :
    ComputableTidilyInPolyTime boundedKroneckerPower (encPair encBits (encPair encNat encNat)) encNat := by
  have hi := id' (encIn:=encPair encBits (encPair encNat encNat))
  have hlen := length_bits.comp hi.fst'
  have hindex := hi.snd'.snd'
  have hlength := unary_to_binary.comp hlen
  have hclamp := ite_decide (binary_le' hindex hlength) hindex hlength
  have hclamp' : ComputableTidilyInPolyTime (fun q : Word × (ℕ × ℕ)=>min q.2.2 q.1.length)
      (encPair encBits (encPair encNat encNat)) encNat := by
    apply hclamp.of_enc_eq
    intro q
    by_cases hq : q.2.2 ≤ q.1.length
    · simp only [Function.comp_apply,hq,ite_true,min_eq_left hq]
    · simp only [Function.comp_apply,hq,ite_false,min_eq_right (by omega : q.1.length ≤ q.2.2)]
  have he := binary_to_unary_bounded hclamp' hlen (fun q=>Nat.min_le_right _ _)
  exact (binary_pow' hi.snd'.fst' he).of_enc_eq (fun _=>rfl)
lemma boundedKroneckerPower_of_le (x : Word) (B i : ℕ) (hi : i ≤ x.length) :
    boundedKroneckerPower (x,(B,i))=B^i := by simp only [boundedKroneckerPower,min_eq_left hi]
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def determinantTupleCount (n : Word → ℕ) (x : Word) : ℕ:=
  boundedKroneckerPower (x,(n x,n x))
def determinantTupleDigit (n : Word → ℕ) (x : Word) (t i : ℕ) : ℕ:=
  (t/boundedKroneckerPower (x,(n x,i)))%(n x)
lemma native_determinantTupleCount (n : Word → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat) :
    ComputableTidilyInPolyTime (determinantTupleCount n) encBits encNat :=
  (native_boundedKroneckerPower.comp ((id' (encIn:=encBits)).prod (hn.prod hn))).of_enc_eq (fun _=>rfl)
lemma native_determinantTupleDigit (n : Word → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat) :
    ComputableTidilyInPolyTime (fun q : Word × (ℕ × ℕ)=>determinantTupleDigit n q.1 q.2.1 q.2.2)
      (encPair encBits (encPair encNat encNat)) encNat := by
  have hi:=id' (encIn:=encPair encBits (encPair encNat encNat))
  have hN:=hn.comp hi.fst'
  have hPower:=native_boundedKroneckerPower.comp (hi.fst'.prod (hN.prod hi.snd'.snd'))
  exact (binary_mod' (binary_div' hi.snd'.fst' hPower) hN).of_enc_eq (fun _=>rfl)
lemma determinantTupleCount_correct (n : Word → ℕ) (x : Word) (hn : n x ≤ x.length) :
    determinantTupleCount n x=(n x)^(n x) := boundedKroneckerPower_of_le _ _ _ hn
lemma determinantTupleDigit_correct (n : Word → ℕ) (x : Word) (t i : ℕ) (hi : i ≤ x.length) :
    determinantTupleDigit n x t i=t/(n x)^i%(n x) := by
  unfold determinantTupleDigit
  rw [boundedKroneckerPower_of_le _ _ _ hi]
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def determinantInputChoose (n : Word → ℕ) (p : Word × Word) : Bool :=
  if n p.1=0 then true else decide (ofBits (dropFrame p.2) < n p.1*n p.1)
def determinantInputConstant (n : Word → ℕ) (p : Word × Word) : Bool × (ℕ × ℕ) :=
  let N:=n p.1
  let t:=ofBits (unframe p.2)
  let q:=ofBits (dropFrame p.2)
  let i:=q/N
  let j:=q%N
  let a:=determinantTupleDigit n p.1 t i
  let b:=determinantTupleDigit n p.1 t j
  if N=0 then (false,(1,1))
  else if i < j then (decide (b < a),((b-a)+(a-b),j-i))
  else (false,(1,1))
def determinantEntrySource (n : Word → ℕ) (entry : Word × (ℕ × ℕ) → Word)
    (p : Word × Word) : Word :=
  let N:=n p.1
  let t:=ofBits (unframe p.2)
  let q:=ofBits (dropFrame p.2)
  let i:=(q-N*N)%N
  if N=0 then [] else entry (p.1,(i,determinantTupleDigit n p.1 t i))
lemma native_determinantInputChoose (n : Word → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat) :
    ComputableTidilyInPolyTime (determinantInputChoose n) (encPair encBits encBits) encBool := by
  have hN:=hn.comp (fst encBits encBits)
  have hQ:=bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp (snd encBits encBits))
  exact ((decide_eq' hN (const 0)).cond (const true) (binary_lt' hQ (binary_mul' hN hN))).of_enc_eq (fun p=>by simp [determinantInputChoose,Function.comp_apply])
lemma native_determinantInputConstant (n : Word → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat) :
    ComputableTidilyInPolyTime (determinantInputConstant n) (encPair encBits encBits)
      (encPair encBool (encPair encNat encNat)) := by
  have hx:=fst encBits encBits
  have hi:=snd encBits encBits
  have hN:=hn.comp hx
  have hT:=bitsToNat.comp (ComputableTidilyInPolyTime.unframe.comp hi)
  have hQ:=bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp hi)
  have hI:=binary_div' hQ hN
  have hJ:=binary_mod' hQ hN
  have hA:= (native_determinantTupleDigit n hn).comp (hx.prod (hT.prod hI))
  have hB:= (native_determinantTupleDigit n hn).comp (hx.prod (hT.prod hJ))
  have hC:=(binary_lt' hB hA).prod
    ((binary_add' (binary_sub' hB hA) (binary_sub' hA hB)).prod (binary_sub' hJ hI))
  have hOne:=const (encIn:=encPair encBits encBits) (encMid:=encPair encBool (encPair encNat encNat)) (false,((1 : ℕ),(1 : ℕ)))
  exact ((decide_eq' hN (const 0)).cond hOne ((binary_lt' hI hJ).cond hC hOne)).of_enc_eq (fun p=>by simp [determinantInputConstant,Function.comp_apply])
lemma native_determinantEntrySource (n : Word → ℕ) (entry : Word × (ℕ × ℕ) → Word)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hEntry : ComputableTidilyInPolyTime entry (encPair encBits (encPair encNat encNat)) encBits) :
    ComputableTidilyInPolyTime (determinantEntrySource n entry) (encPair encBits encBits) encBits := by
  have hx:=fst encBits encBits
  have hi:=snd encBits encBits
  have hN:=hn.comp hx
  have hT:=bitsToNat.comp (ComputableTidilyInPolyTime.unframe.comp hi)
  have hQ:=bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp hi)
  have hI:=binary_mod' (binary_sub' hQ (binary_mul' hN hN)) hN
  have hJ:=(native_determinantTupleDigit n hn).comp (hx.prod (hT.prod hI))
  exact ((decide_eq' hN (const 0)).cond (const ([] : Word))
    (hEntry.comp (hx.prod (hI.prod hJ)))).of_enc_eq (fun p=>by simp [determinantEntrySource,Function.comp_apply])
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
namespace APSCounting893.Main
def explicitRationalPair (r : Bool × (ℕ × ℕ)) : RationalPair :=
  (if r.1 then -(r.2.1 : ℤ) else (r.2.1 : ℤ),r.2.2)

end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def augmentedRationalInputs (rho : Word → RationalPair) (choose : Word × Word → Bool)
    (f : Word × Word → Word) (r : Word × Word → Bool × (ℕ × ℕ)) (x i : Word) : RationalPair :=
  if choose (x,i) then explicitRationalPair (r (x,i)) else rho (f (x,i))

end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma determinantInputConstant_den_positive (n : Word → ℕ) (p : Word × Word) :
    0 < (determinantInputConstant n p).2.2 := by
  unfold determinantInputConstant
  dsimp only
  split_ifs <;> simp_all
lemma determinantInputConstant_bound (n : Word → ℕ) (p : Word × Word) :
    (determinantInputConstant n p).2.1 ≤ max (n p.1) 1 ∧
      (determinantInputConstant n p).2.2 ≤ max (n p.1) 1 := by
  unfold determinantInputConstant
  dsimp only
  by_cases hN : n p.1=0
  · simp [hN]
  have hPos : 0 < n p.1:=Nat.pos_of_ne_zero hN
  simp only [hN,if_false]
  split_ifs with hIJ
  · have ha : determinantTupleDigit n p.1 (ofBits (unframe p.2)) (ofBits (dropFrame p.2)/n p.1) < n p.1 :=
      Nat.mod_lt _ hPos
    have hb : determinantTupleDigit n p.1 (ofBits (unframe p.2)) (ofBits (dropFrame p.2)%n p.1) < n p.1 :=
      Nat.mod_lt _ hPos
    have hj : ofBits (dropFrame p.2)%n p.1 < n p.1:=Nat.mod_lt _ hPos
    dsimp only
    constructor
    · by_cases hAB : determinantTupleDigit n p.1 (ofBits (unframe p.2)) (ofBits (dropFrame p.2)/n p.1) ≤
          determinantTupleDigit n p.1 (ofBits (unframe p.2)) (ofBits (dropFrame p.2)%n p.1)
      · rw [Nat.sub_eq_zero_of_le hAB,add_zero]
        exact (Nat.sub_le _ _).trans (hb.le.trans (le_max_left _ _))
      · have hBA := Nat.le_of_lt (Nat.lt_of_not_ge hAB)
        rw [Nat.sub_eq_zero_of_le hBA,zero_add]
        exact (Nat.sub_le _ _).trans (ha.le.trans (le_max_left _ _))
    · exact (Nat.sub_le _ _).trans (hj.le.trans (le_max_left _ _))
  · simp
lemma determinant_augmented_den_positive (n : Word → ℕ) (rho : Word → RationalPair)
    (entry : Word × (ℕ × ℕ) → Word) (hRho : ∀ w,0 < (rho w).2) :
    ∀ x i,0 < (augmentedRationalInputs rho (determinantInputChoose n) (determinantEntrySource n entry)
      (determinantInputConstant n) x i).2 := by
  intro x i
  unfold augmentedRationalInputs
  split_ifs
  · exact determinantInputConstant_den_positive n (x,i)
  · exact hRho _
end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
namespace APSCounting893.Main
lemma explicitRationalPair_height (r : Bool × (ℕ × ℕ)) :
    (explicitRationalPair r).1.natAbs.bits.length=r.2.1.bits.length ∧
    (explicitRationalPair r).2.bits.length=r.2.2.bits.length := by
  rcases r with ⟨s,n,d⟩
  cases s <;> simp [explicitRationalPair]
end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma natural_bits_length_le_bound (a B : ℕ) (h : a ≤ B) : a.bits.length ≤ B := by
  simpa only [Nat.size_eq_bits_len] using Nat.size_le.mpr (h.trans_lt Nat.lt_two_pow_self)
lemma determinant_explicit_constant_height (n : Word → ℕ) (hN : ∀ x,n x ≤ x.length) (x i : Word) :
    (explicitRationalPair (determinantInputConstant n (x,i))).1.natAbs.bits.length ≤ x.length+1 ∧
      (explicitRationalPair (determinantInputConstant n (x,i))).2.bits.length ≤ x.length+1 := by
  have hb:=determinantInputConstant_bound n (x,i)
  have hnBound:=hN x
  have hMax : max (n x) 1 ≤ x.length+1:=by omega
  rw [(explicitRationalPair_height _).1,(explicitRationalPair_height _).2]
  exact ⟨natural_bits_length_le_bound _ _ (hb.1.trans hMax),
    natural_bits_length_le_bound _ _ (hb.2.trans hMax)⟩
lemma determinant_common_height_bound (c d L : ℕ) :
    2^polyBound c d L ≤ 2^polyBound (c+2) (d+1) L ∧
      L+1 ≤ 2^polyBound (c+2) (d+1) L := by
  have hPow : 1 ≤ (L+1)^d:=Nat.one_le_pow _ _ (by omega)
  have hOld : polyBound c d L ≤ polyBound (c+2) (d+1) L := by
    unfold polyBound
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (Nat.le_succ d))
  have hCoeff : 1 ≤ (c+2)*(L+1)^d:=by
    simpa only [one_mul] using Nat.mul_le_mul (by omega : 1 ≤ c+2) hPow
  have hBase : L+1 ≤ polyBound (c+2) (d+1) L := by
    calc
      L+1=1*(L+1):=by omega
      _ ≤ ((c+2)*(L+1)^d)*(L+1):=Nat.mul_le_mul_right _ hCoeff
      _ = _ := by simp only [polyBound,pow_succ,Nat.mul_assoc]
  exact ⟨Nat.pow_le_pow_right (by decide) hOld,
    hBase.trans (Nat.le_of_lt Nat.lt_two_pow_self)⟩
lemma determinant_augmented_input_height
    (n : Word → ℕ) (hN : ∀ x,n x ≤ x.length) (rho : Word → RationalPair)
    (entry : Word × (ℕ × ℕ) → Word) (c d : ℕ)
    (hEntry : ∀ x a b,a < n x → b < n x →
      (rho (entry (x,(a,b)))).1.natAbs.bits.length ≤ 2^polyBound c d x.length ∧
      (rho (entry (x,(a,b)))).2.bits.length ≤ 2^polyBound c d x.length) :
    ∀ x i,
      (augmentedRationalInputs rho (determinantInputChoose n) (determinantEntrySource n entry)
        (determinantInputConstant n) x i).1.natAbs.bits.length ≤ 2^polyBound (c+2) (d+1) x.length ∧
      (augmentedRationalInputs rho (determinantInputChoose n) (determinantEntrySource n entry)
        (determinantInputConstant n) x i).2.bits.length ≤ 2^polyBound (c+2) (d+1) x.length := by
  intro x i
  have hCommon:=determinant_common_height_bound c d x.length
  unfold augmentedRationalInputs
  split_ifs with hChoose
  · have hConst:=determinant_explicit_constant_height n hN x i
    exact ⟨hConst.1.trans hCommon.2,hConst.2.trans hCommon.2⟩
  · have hZero : n x≠0 := by
      intro hz
      apply hChoose
      simp [determinantInputChoose,hz]
    have hPos : 0 < n x:=Nat.pos_of_ne_zero hZero
    let t:=ofBits (unframe i)
    let r:=(ofBits (dropFrame i)-n x*n x)%n x
    have hr : r < n x:=Nat.mod_lt _ hPos
    have hCol : determinantTupleDigit n x t r < n x:=Nat.mod_lt _ hPos
    have hSource : determinantEntrySource n entry (x,i)=entry (x,(r,determinantTupleDigit n x t r)) := by
      simp only [determinantEntrySource,hZero,if_false]
      rfl
    rw [hSource]
    have hHeight:=hEntry x r (determinantTupleDigit n x t r) hr hCol
    exact ⟨hHeight.1.trans hCommon.1,hHeight.2.trans hCommon.1⟩
end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
namespace APSCounting893.Main
lemma explicit_rational_nat_difference (a b D : ℕ) :
    (explicitRationalPair (decide (b < a),((b-a)+(a-b),D))).value=
      ((b : ℚ)-a)/(D : ℚ) := by
  by_cases h : b < a
  · have hZero : b-a=0:=Nat.sub_eq_zero_of_le (Nat.le_of_lt h)
    have hCast : ((a-b : ℕ) : ℚ)=(a : ℚ)-b:=Nat.cast_sub (Nat.le_of_lt h)
    simp only [explicitRationalPair,RationalPair.value,h,decide_true,ite_true,hZero,zero_add,
      Int.cast_neg,Int.cast_natCast,hCast]
    congr 1
    ring
  · have hLe : a ≤ b:=by omega
    have hZero : a-b=0:=Nat.sub_eq_zero_of_le hLe
    have hCast : ((b-a : ℕ) : ℚ)=(b : ℚ)-a:=Nat.cast_sub hLe
    simp only [explicitRationalPair,RationalPair.value,h,decide_false,ite_false,hZero,add_zero,
      Bool.false_eq_true,Int.cast_natCast,hCast]
end APSCounting893.Main
end Component_8

section Component_9
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def determinantArithmeticLeaf {K : Type} [Field K] (n : ℕ)
    (M : ℕ → ℕ → K) (t q : ℕ) : K :=
  if n=0 then 1
  else if q < n*n then
    let i:=q/n
    let j:=q%n
    if i < j then
      (((t/n^j%n : ℕ) : K)-(t/n^i%n : ℕ))/((j : K)-i)
    else 1
  else
    let i:=(q-n*n)%n
    M i (t/n^i%n)

end APSCounting893.Main
end Component_9

section Component_10
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma determinant_input_value
    (n : Word → ℕ) (hN : ∀ x,n x ≤ x.length) (rho : Word → RationalPair)
    (entry : Word × (ℕ × ℕ) → Word) (x : Word) (t q : ℕ) :
    (augmentedRationalInputs rho (determinantInputChoose n) (determinantEntrySource n entry)
      (determinantInputConstant n) x (frame t.bits++q.bits)).value=
    determinantArithmeticLeaf (n x)
      (fun a b=>(rho (entry (x,(a,b)))).value) t q := by
  have hT : ofBits (unframe (frame t.bits++q.bits))=t := by
    simp only [unframe_frame_append,ofBits,Nat.foldr_bit_bits]
  have hQ : ofBits (dropFrame (frame t.bits++q.bits))=q := by
    simp only [dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
  by_cases hZero : n x=0
  · simp [augmentedRationalInputs,determinantInputChoose,determinantInputConstant,
      determinantArithmeticLeaf,hZero,explicitRationalPair,RationalPair.value]
  have hPos : 0 < n x:=Nat.pos_of_ne_zero hZero
  by_cases hPair : q < n x*n x
  · have hi : q/n x < n x:=(Nat.div_lt_iff_lt_mul hPos).mpr hPair
    have hj : q%n x < n x:=Nat.mod_lt _ hPos
    have hDi:=determinantTupleDigit_correct n x t (q/n x) ((Nat.le_of_lt hi).trans (hN x))
    have hDj:=determinantTupleDigit_correct n x t (q%n x) ((Nat.le_of_lt hj).trans (hN x))
    by_cases hIJ : q/n x < q%n x
    · simp only [augmentedRationalInputs,determinantInputChoose,determinantInputConstant,
        determinantArithmeticLeaf,hZero,if_false,hT,hQ,hPair,decide_true,ite_true,hIJ]
      rw [explicit_rational_nat_difference,hDi,hDj,Nat.cast_sub (Nat.le_of_lt hIJ)]
    · simp only [augmentedRationalInputs,determinantInputChoose,determinantInputConstant,
        determinantArithmeticLeaf,hZero,if_false,hT,hQ,hPair,decide_true,ite_true,hIJ]
      simp [explicitRationalPair,RationalPair.value]
  · have hi : (q-n x*n x)%n x < n x:=Nat.mod_lt _ hPos
    have hDi:=determinantTupleDigit_correct n x t ((q-n x*n x)%n x) ((Nat.le_of_lt hi).trans (hN x))
    simp only [augmentedRationalInputs,determinantInputChoose,determinantEntrySource,
      determinantArithmeticLeaf,hZero,if_false,hT,hQ,hPair,decide_false,Bool.false_eq_true,hDi]
end APSCounting893.Main
end Component_10

section Component_11
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma ordinary_matrix_determinant_access
    (n : Word → ℕ) (rho : Word → RationalPair) (entry : Word × (ℕ × ℕ) → Word)
    (j c d : ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hN : ∀ x,n x ≤ x.length)
    (hEntry : ComputableTidilyInPolyTime entry (encPair encBits (encPair encNat encNat)) encBits)
    (hBits : AtCHLevel j (RationalOutputBitLanguage rho))
    (hDen : ∀ w,0 < (rho w).2)
    (hHeight : ∀ x a b,a < n x → b < n x →
      (rho (entry (x,(a,b)))).1.natAbs.bits.length ≤ 2^polyBound c d x.length ∧
      (rho (entry (x,(a,b)))).2.bits.length ≤ 2^polyBound c d x.length) :
    ∃ (sigma : Word → RationalPair) (C E : ℕ),
      AtCHLevel (j+8897) (RationalOutputBitLanguage sigma) ∧
      (∀ x,0 < (sigma x).2) ∧
      (∀ x,(sigma x).1.natAbs.bits.length ≤ 2^polyBound C E x.length ∧
        (sigma x).2.bits.length ≤ 2^polyBound C E x.length) ∧
      ∀ x,(sigma x).value=
        (Matrix.of (fun a b : Fin (n x)=>(rho (entry (x,(a.val,b.val)))).value)).det := by
  let v:=augmentedRationalInputs rho (determinantInputChoose n) (determinantEntrySource n entry)
    (determinantInputConstant n)
  have hvBits : AtCHLevel (j+2) (RationalInputBitLanguage v) :=
    augment_rational_coefficient_oracle hBits (determinantInputChoose n) (determinantEntrySource n entry)
      (determinantInputConstant n) (native_determinantInputChoose n hn)
      (native_determinantEntrySource n entry hn hEntry) (native_determinantInputConstant n hn)
  have hvHeight:=determinant_augmented_input_height n hN rho entry c d hHeight
  obtain ⟨sigma,C,E,hLevel,hPos,hOutHeight,hValue⟩:=uniform_matrix_determinant_coefficient_access
    n (fun x a b=>(rho (entry (x,(a,b)))).value) v (j+2) (c+2) (d+1) hn hN hvBits
    (fun x i=>(hvHeight x i).1) (fun x i=>(hvHeight x i).2)
    (determinant_augmented_den_positive n rho entry hDen)
    (determinant_input_value n hN rho entry)
  refine ⟨sigma,C,E,?_,hPos,hOutHeight,hValue⟩
  simpa only [Nat.add_assoc] using hLevel
end APSCounting893.Main
end Component_11

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution
    (n : Word → ℕ) (rho : Word → RationalPair) (entry : Word × (ℕ × ℕ) → Word)
    (j c d : ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hN : ∀ x,n x ≤ x.length)
    (hEntry : ComputableTidilyInPolyTime entry (encPair encBits (encPair encNat encNat)) encBits)
    (hBits : AtCHLevel j (RationalOutputBitLanguage rho))
    (hDen : ∀ w,0 < (rho w).2)
    (hHeight : ∀ x a b,a<n x → b<n x →
      (rho (entry (x,(a,b)))).1.natAbs.bits.length ≤ 2^polyBound c d x.length ∧
      (rho (entry (x,(a,b)))).2.bits.length ≤ 2^polyBound c d x.length) :
    ∃ (sigma : Word → RationalPair) (C E : ℕ),
      AtCHLevel (j+8897) (RationalOutputBitLanguage sigma) ∧
      (∀ x,0<(sigma x).2) ∧
      (∀ x,(sigma x).1.natAbs.bits.length ≤ 2^polyBound C E x.length ∧
        (sigma x).2.bits.length ≤ 2^polyBound C E x.length) ∧
      ∀ x,(sigma x).value=
        (Matrix.of (fun a b : Fin (n x)=>(rho (entry (x,(a.val,b.val)))).value)).det := by
  exact ordinary_matrix_determinant_access n rho entry j c d hn hN hEntry hBits hDen hHeight
