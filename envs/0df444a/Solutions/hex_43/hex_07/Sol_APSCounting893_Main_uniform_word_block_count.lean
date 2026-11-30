-- Prove2me | solution 1 for APSCounting893.Main.uniform_word_block_count
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T09:42:18.464331+00:00
-- url     : https://prove2.me/submissions/5c772a23-78f1-4a3c-98e0-1a6195f5c41f

import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_49.hex_b4.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Words
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Fin.Basic
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace APSCounting893.Main
open Cslib.BitString
open Turing.MultiTapeTM

lemma ofBits_eq_lsbValue (w : Word) : ofBits w=lsbValue w := by
  exact (lsbValue_eq_foldr_bit w).symm

lemma words_below_threshold_ncard (s t : ℕ) (ht : t ≤ 2^s) :
    Set.ncard {w : Word | w.length=s ∧ ofBits w<t}=t := by
  have he : {w : Word | w.length=s ∧ ofBits w<t}=
      lowBits s '' {n : ℕ | n<t} := by
    ext w
    constructor
    · rintro ⟨hlen,hval⟩
      refine ⟨ofBits w,hval,?_⟩
      rw [ofBits_eq_lsbValue,←hlen,lowBits_lsbValue]
    · rintro ⟨n,hn,rfl⟩
      refine ⟨length_lowBits _ _,?_⟩
      rw [ofBits_eq_lsbValue,lsbValue_lowBits (hn.trans_le ht)]
      exact hn
  have hi : Set.InjOn (lowBits s) {n : ℕ | n<t} := by
    intro n hn m hm he
    have hv := congrArg lsbValue he
    simpa only [lsbValue_lowBits (hn.trans_le ht),lsbValue_lowBits (hm.trans_le ht)] using hv
  rw [he,hi.ncard_image]
  have hr : {n : ℕ | n<t}=(Finset.range t : Set ℕ) := by ext n;simp
  rw [hr]
  simp

lemma words_fixed_length_ncard (s : ℕ) : Set.ncard {w : Word | w.length=s}=2^s := by
  have he : {w : Word | w.length=s}={w : Word | w.length=s ∧ ofBits w<2^s} := by
    ext w
    constructor
    · intro h
      have hlen : w.length=s := h
      exact ⟨h,by simpa only [hlen,ofBits] using Nat.foldr_bit_lt w⟩
    · exact And.left
  rw [he,words_below_threshold_ncard s (2^s) le_rfl]

lemma words_at_least_threshold_ncard (s t : ℕ) :
    Set.ncard {w : Word | w.length=s ∧ t≤ofBits w}=2^s-t := by
  classical
  let U : Set Word := {w | w.length=s}
  let V : Set Word := {w | w.length=s ∧ ofBits w<t}
  have hu : U.Finite := by
    apply Set.finite_of_ncard_ne_zero
    apply Nat.ne_of_gt
    rw [show U={w : Word | w.length=s} by rfl,words_fixed_length_ncard]
    positivity
  have hv : V ⊆ U := fun _ h => h.1
  have he : {w : Word | w.length=s ∧ t≤ofBits w}=U\V := by ext w;simp [U,V];omega
  rw [he,Set.ncard_sdiff hv (hu.subset hv),show U={w : Word | w.length=s} by rfl,words_fixed_length_ncard]
  by_cases ht : t≤2^s
  · rw [show V={w : Word | w.length=s ∧ ofBits w<t} by rfl,words_below_threshold_ncard s t ht]
  · have hV : V=U := by
      ext w
      constructor
      · exact fun h => h.1
      · intro h;refine ⟨h,?_⟩
        have hlen : w.length=s := h
        have hb : ofBits w<2^s := by simpa only [hlen,ofBits] using Nat.foldr_bit_lt w
        omega
    rw [hV,show U={w : Word | w.length=s} by rfl,words_fixed_length_ncard]
    omega

end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
open Cslib.BitString
open Turing.MultiTapeTM

noncomputable def fixedWidthWordArrayEquiv (r : ℕ) :
    {w : Word // w.length=r} ≃ (Fin r → Bool) where
  toFun w := fun i => w.val.getD i.val false
  invFun f := ⟨List.ofFn f,List.length_ofFn⟩
  left_inv := by
    intro w
    apply Subtype.ext
    apply List.ext_getElem
    · simp [w.property]
    · intro i hi hj
      simp only [List.getElem_ofFn]
      exact List.getD_eq_getElem w.val false hj
  right_inv := by
    intro f
    funext i
    simp [List.getD_eq_getElem, i.isLt]

noncomputable def fixedWidthWordNatEquiv (r : ℕ) :
    {w : Word // w.length=r} ≃ Fin (2^r) where
  toFun w := ⟨ofBits w.val,by
    have h := Nat.foldr_bit_lt w.val
    simpa only [←w.property,ofBits] using h⟩
  invFun d := ⟨lowBits r d.val,length_lowBits _ _⟩
  left_inv := by
    intro w
    apply Subtype.ext
    change lowBits r (ofBits w.val)=w.val
    rw [ofBits_eq_lsbValue]
    exact (congrArg (fun n => lowBits n (lsbValue w.val)) w.property).symm.trans
      (lowBits_lsbValue w.val)
  right_inv := by
    intro d
    apply Fin.ext
    change ofBits (lowBits r d.val)=d.val
    rw [ofBits_eq_lsbValue,lsbValue_lowBits d.isLt]

noncomputable def fixedWidthArrayNatEquiv (r : ℕ) :
    (Fin r → Bool) ≃ Fin (2^r) :=
  (fixedWidthWordArrayEquiv r).symm.trans (fixedWidthWordNatEquiv r)

lemma fixed_width_array_nat_value (r : ℕ) (f : Fin r → Bool) :
    (fixedWidthArrayNatEquiv r f).val=ofBits (List.ofFn f) := rfl

end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
open Cslib.BitString Turing.MultiTapeTM

noncomputable def bitArraySplitEquiv (s k : ℕ) :
    (Fin (s*k) → Bool) ≃ (Fin s → Fin k → Bool) where
  toFun f := fun i j => f (finProdFinEquiv (i,j))
  invFun f := fun p => f (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
  left_inv := by
    intro f
    funext p
    have h : finProdFinEquiv ((finProdFinEquiv.symm p).1,
        (finProdFinEquiv.symm p).2)=p :=
      finProdFinEquiv.apply_symm_apply p
    exact congrArg f h
  right_inv := by
    intro f
    funext i j
    simp

noncomputable def blockWordEquiv (s k : ℕ) :
    {w : Word // w.length=s*k} ≃ (Fin s → Fin (2^k)) :=
  ((fixedWidthWordArrayEquiv (s*k)).trans (bitArraySplitEquiv s k)).trans
    (Equiv.piCongrRight (fun _ => fixedWidthArrayNatEquiv k))

lemma fixed_word_chunk_eq_array {s k : ℕ} (w : Word) (hw : w.length=s*k)
    (i : Fin s) :
    (w.drop (i.val*k)).take k =
      List.ofFn (fun j : Fin k => w.getD (finProdFinEquiv (i,j)).val false) := by
  have hEnd : i.val*k+k ≤ w.length := by
    have h := Nat.mul_le_mul_right k (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at h
    omega
  have hRemain : k ≤ w.length-i.val*k := by omega
  apply List.ext_getElem
  · simp [List.length_take,List.length_drop,Nat.min_eq_left hRemain]
  · intro j hj hj'
    have hjk : j < k := by simpa only [List.length_ofFn] using hj'
    have hIndex : i.val*k+j < w.length := by omega
    rw [List.getElem_take,List.getElem_drop,List.getElem_ofFn]
    rw [List.getD_eq_getElem w false (by
      change j+k*i.val < w.length
      simpa only [Nat.mul_comm,Nat.add_comm] using hIndex)]
    congr 1
    change i.val*k+j=j+k*i.val
    ac_rfl

lemma block_word_equiv_value {s k : ℕ} (w : {w : Word // w.length=s*k}) (i : Fin s) :
    (blockWordEquiv s k w i).val=ofBits ((w.val.drop (i.val*k)).take k) := by
  rw [fixed_word_chunk_eq_array w.val w.property i]
  rfl

end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
open Cslib.BitString Turing.MultiTapeTM

lemma of_bits_lt_width (w : Word) (k : ℕ) (h : w.length ≤ k) : ofBits w < 2^k := by
  have hh : ofBits w < 2^w.length := by
    simpa only [ofBits] using Nat.foldr_bit_lt w
  exact hh.trans_le (Nat.pow_le_pow_right (by decide) h)

def wordBlockSamples (s k : ℕ) (w : Word) : Fin s → Fin (2^k) :=
  fun i => ⟨ofBits ((w.drop (i.val*k)).take k),of_bits_lt_width _ k (List.length_take_le _ _)⟩

lemma word_block_samples_equiv (s k : ℕ) (w : {w : Word // w.length=s*k}) :
    wordBlockSamples s k w.val=blockWordEquiv s k w := by
  funext i
  apply Fin.ext
  exact (block_word_equiv_value w i).symm

lemma uniform_word_block_count_proof (s k : ℕ) (Good : (Fin s → ℕ) → Prop) :
    Set.ncard {w : Word | w.length=s*k ∧
      Good (fun i => ofBits ((w.drop (i.val*k)).take k))} =
      Set.ncard {theta : Fin s → Fin (2^k) | Good (fun i => (theta i).val)} := by
  classical
  let e := blockWordEquiv s k
  apply Set.ncard_congr (fun w hw => wordBlockSamples s k w)
  · intro w hw
    exact hw.2
  · intro w v hw hv hEq
    have he : e ⟨w,hw.1⟩=e ⟨v,hv.1⟩ := by
      rw [←word_block_samples_equiv,←word_block_samples_equiv]
      exact hEq
    exact congrArg Subtype.val (e.injective he)
  · intro theta hTheta
    let w := e.symm theta
    have hSample : wordBlockSamples s k w.val=theta :=
      (word_block_samples_equiv s k w).trans (e.apply_symm_apply theta)
    refine ⟨w.val,⟨w.property,?_⟩,hSample⟩
    change Good (fun i => (wordBlockSamples s k w.val i).val)
    rw [hSample]
    exact hTheta

end APSCounting893.Main
end Component_3

open APSCounting893.Main
theorem solution (s k : ℕ)
    (Good : (Fin s → ℕ) → Prop) :
    Set.ncard {w : Word | w.length=s*k ∧
      Good (fun i => Turing.MultiTapeTM.ofBits ((w.drop (i.val*k)).take k))} =
      Set.ncard {theta : Fin s → Fin (2^k) | Good (fun i => (theta i).val)} := by
  exact uniform_word_block_count_proof s k Good
