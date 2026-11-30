-- Prove2me | solution 1 for APSCounting893.Main.uniform_resultant_degree_metadata
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T02:04:41.478582+00:00
-- url     : https://prove2.me/submissions/79184860-e762-4531-ba70-e6f37279b680

import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_binaryListProduct :
    ComputableTidilyInPolyTime (List.prod : List ℕ → ℕ) (encList encNat) encNat := by
  have hq:=fst (encPair (encList encNat) encNat) encNat
  have h:=foldlWith_of_bounded_growth (encA:=encNat) (encL:=encList encNat)
    (encB:=encNat) (par:=fun l : List ℕ=>l) (list:=fun l=>l)
    (step:=fun _ s a=>s*a) id' id' (const 1)
    (binary_mul.comp (hq.snd'.prod (snd _ _)))
    (growth:=fun l=>(encList encNat l).length+1) (.add .self (.const 1))
    (fun l s a ha=>by
      have hh:=length_le_encList_of_mem encNat ha
      simp only [encNat_apply,Nat.size_eq_bits_len] at hh ⊢
      have hm:=Nat.size_mul_le s a
      omega)
  simpa only [←List.prod_eq_foldl] using h
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def boundedBinarySum (n : Word → ℕ) (term : Word × ℕ → ℕ) (x : Word) : ℕ :=
  ((List.range (min (n x) x.length)).map (fun i=>term (x,i))).sum
lemma native_bounded_sum_range :
    ComputableTidilyInPolyTime List.range encUnary (encList encNat) := by
  have h:=(map unary_to_binary).comp range
  apply h.of_enc_eq
  intro n
  congr 1
  exact (List.map_id (List.range n)).symm
lemma native_boundedBinarySum (n : Word → ℕ) (term : Word × ℕ → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (ht : ComputableTidilyInPolyTime term (encPair encBits encNat) encNat) :
    ComputableTidilyInPolyTime (boundedBinarySum n term) encBits encNat := by
  have hLength:=unary_to_binary.comp length_bits
  have hClamp : ComputableTidilyInPolyTime (fun x=>min (n x) x.length) encBits encNat := by
    apply (ite_decide (binary_le' hn hLength) hn hLength).of_enc_eq
    intro x
    by_cases hx : n x ≤ x.length
    · simp only [Function.comp_apply,hx,ite_true,min_eq_left hx]
    · simp only [Function.comp_apply,hx,ite_false,min_eq_right (by omega : x.length ≤ n x)]
  have hUnary:=binary_to_unary_bounded hClamp length_bits (fun x=>Nat.min_le_right _ _)
  exact binary_sum.comp (mapWithInput (native_bounded_sum_range.comp hUnary) ht)
lemma boundedBinarySum_of_le (n : Word → ℕ) (term : Word × ℕ → ℕ)
    (x : Word) (hn : n x ≤ x.length) :
    boundedBinarySum n term x=∑ i : Fin (n x),term (x,i.val) := by
  unfold boundedBinarySum
  rw [min_eq_left hn]
  have h (m : ℕ) : ((List.range m).map (fun i=>term (x,i))).sum=
      ∑ i∈Finset.range m,term (x,i) := by
    induction m with
    | zero=>simp
    | succ m hm=>
      simp only [List.range_succ,List.map_append,List.map_singleton,List.sum_append,List.sum_cons,
        List.sum_nil,add_zero,Finset.sum_range_succ,hm]
  rw [h]
  exact (Fin.sum_univ_eq_sum_range (fun i=>term (x,i)) (n x)).symm
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def boundedBinaryProduct (n : Word → ℕ) (term : Word × ℕ → ℕ) (x : Word) : ℕ :=
  ((List.range (min (n x) x.length)).map (fun i=>term (x,i))).prod
lemma native_boundedBinaryProduct (n : Word → ℕ) (term : Word × ℕ → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (ht : ComputableTidilyInPolyTime term (encPair encBits encNat) encNat) :
    ComputableTidilyInPolyTime (boundedBinaryProduct n term) encBits encNat := by
  have hLength:=unary_to_binary.comp length_bits
  have hClamp : ComputableTidilyInPolyTime (fun x=>min (n x) x.length) encBits encNat := by
    apply (ite_decide (binary_le' hn hLength) hn hLength).of_enc_eq
    intro x
    by_cases hx : n x ≤ x.length
    · simp only [Function.comp_apply,hx,ite_true,min_eq_left hx]
    · simp only [Function.comp_apply,hx,ite_false,min_eq_right (by omega : x.length ≤ n x)]
  have hUnary:=binary_to_unary_bounded hClamp length_bits (fun x=>Nat.min_le_right _ _)
  exact native_binaryListProduct.comp (mapWithInput (native_bounded_sum_range.comp hUnary) ht)
lemma list_range_map_prod_fin (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).prod=∏ i : Fin n,f i.val := by
  rw [Fin.prod_univ_eq_prod_range]
  induction n with
  | zero=>simp
  | succ n hn=>
    simp only [List.range_succ,List.map_append,List.map_singleton,List.prod_append,List.prod_cons,
      List.prod_nil,mul_one,Finset.prod_range_succ,hn]
lemma boundedBinaryProduct_of_le (n : Word → ℕ) (term : Word × ℕ → ℕ)
    (x : Word) (hn : n x ≤ x.length) :
    boundedBinaryProduct n term x=∏ i : Fin (n x),term (x,i.val) := by
  unfold boundedBinaryProduct
  rw [min_eq_left hn,list_range_map_prod_fin]
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def degreeMetadataIndexWord (q : Word × ℕ) : Word:=frame q.1++q.2.bits
lemma native_degreeMetadataIndexWord :
    ComputableTidilyInPolyTime degreeMetadataIndexWord (encPair encBits encNat) encBits :=
  bitsAppend ((bitsFrame encBits).comp (fst encBits encNat)) (natBits.comp (snd encBits encNat))
def degreePrefixProduct (degree : Word × ℕ → ℕ) (q : Word × ℕ) : ℕ :=
  boundedBinaryProduct (fun w=>ofBits (dropFrame w))
    (fun p=>degree (unframe p.1,p.2)) (degreeMetadataIndexWord q)
def degreePrefixSum (degree : Word × ℕ → ℕ) (q : Word × ℕ) : ℕ :=
  boundedBinarySum (fun w=>ofBits (dropFrame w))
    (fun p=>degree (unframe p.1,p.2)) (degreeMetadataIndexWord q)
lemma native_degreePrefixProduct (degree : Word × ℕ → ℕ)
    (hd : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat) :
    ComputableTidilyInPolyTime (degreePrefixProduct degree) (encPair encBits encNat) encNat :=
  (native_boundedBinaryProduct _ _ (bitsToNat.comp ComputableTidilyInPolyTime.dropFrame)
    (hd.comp ((ComputableTidilyInPolyTime.unframe.comp (fst encBits encNat)).prod
      (snd encBits encNat)))).comp native_degreeMetadataIndexWord
lemma native_degreePrefixSum (degree : Word × ℕ → ℕ)
    (hd : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat) :
    ComputableTidilyInPolyTime (degreePrefixSum degree) (encPair encBits encNat) encNat :=
  (native_boundedBinarySum _ _ (bitsToNat.comp ComputableTidilyInPolyTime.dropFrame)
    (hd.comp ((ComputableTidilyInPolyTime.unframe.comp (fst encBits encNat)).prod
      (snd encBits encNat)))).comp native_degreeMetadataIndexWord
def omittedDegreeProduct (n : Word → ℕ) (degree : Word × ℕ → ℕ) (w : Word) : ℕ :=
  boundedBinaryProduct (fun u=>n (unframe u))
    (fun q=>if q.2=ofBits (dropFrame q.1) then 1 else degree (unframe q.1,q.2)) w
lemma native_omittedDegreeProduct (n : Word → ℕ) (degree : Word × ℕ → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hd : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat) :
    ComputableTidilyInPolyTime (omittedDegreeProduct n degree) encBits encNat := by
  have hx:=fst encBits encNat
  have hi:=bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp hx)
  have hValue:=hd.comp ((ComputableTidilyInPolyTime.unframe.comp hx).prod (snd encBits encNat))
  exact native_boundedBinaryProduct _ _ (hn.comp ComputableTidilyInPolyTime.unframe)
    (ite_decide (decide_eq' (snd encBits encNat) hi) (const 1) hValue)
def resultantDegreeMetadata (n : Word → ℕ) (degree : Word × ℕ → ℕ) (x : Word) : ℕ :=
  boundedBinarySum n (fun q=>omittedDegreeProduct n degree (degreeMetadataIndexWord q)) x
lemma native_resultantDegreeMetadata (n : Word → ℕ) (degree : Word × ℕ → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hd : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat) :
    ComputableTidilyInPolyTime (resultantDegreeMetadata n degree) encBits encNat :=
  native_boundedBinarySum _ _ hn ((native_omittedDegreeProduct n degree hn hd).comp native_degreeMetadataIndexWord)
lemma degreePrefixProduct_correct (degree : Word × ℕ → ℕ) (x : Word) (k : ℕ)
    (hk : k ≤ x.length) :
    degreePrefixProduct degree (x,k)=∏ i : Fin k,degree (x,i.val) := by
  have hLen : k ≤ (frame x++k.bits).length := by
    simp only [List.length_append,length_frame]
    omega
  simp only [degreePrefixProduct,boundedBinaryProduct,degreeMetadataIndexWord,
    unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
  rw [min_eq_left hLen,list_range_map_prod_fin]
lemma degree_sum_range_fin (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum=∑ i : Fin n,f i.val := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero=>simp
  | succ n hn=>
    simp only [List.range_succ,List.map_append,List.map_singleton,List.sum_append,List.sum_cons,
      List.sum_nil,add_zero,Finset.sum_range_succ,hn]
lemma degreePrefixSum_correct (degree : Word × ℕ → ℕ) (x : Word) (k : ℕ)
    (hk : k ≤ x.length) :
    degreePrefixSum degree (x,k)=∑ i : Fin k,degree (x,i.val) := by
  have hLen : k ≤ (frame x++k.bits).length := by
    simp only [List.length_append,length_frame]
    omega
  simp only [degreePrefixSum,boundedBinarySum,degreeMetadataIndexWord,
    unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
  rw [min_eq_left hLen,degree_sum_range_fin]
lemma omittedDegreeProduct_frame (n : Word → ℕ) (degree : Word × ℕ → ℕ)
    (x : Word) (k : ℕ) (hn : n x ≤ x.length) :
    omittedDegreeProduct n degree (frame x++k.bits)=
      ∏ i : Fin (n x),if i.val=k then 1 else degree (x,i.val) := by
  have hLen : n x ≤ (frame x++k.bits).length := by
    simp only [List.length_append,length_frame]
    omega
  simp only [omittedDegreeProduct,boundedBinaryProduct,unframe_frame_append,
    dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
  rw [min_eq_left hLen,list_range_map_prod_fin]
lemma resultantDegreeMetadata_correct (n : Word → ℕ) (degree : Word × ℕ → ℕ)
    (x : Word) (hn : n x ≤ x.length) :
    resultantDegreeMetadata n degree x=
      ∑ i : Fin (n x),∏ k∈Finset.univ.erase i,degree (x,k.val) := by
  classical
  rw [resultantDegreeMetadata,boundedBinarySum_of_le _ _ x hn]
  apply Finset.sum_congr rfl
  intro i hi
  rw [show degreeMetadataIndexWord (x,i.val)=frame x++i.val.bits from rfl,
    omittedDegreeProduct_frame n degree x i.val hn]
  rw [←Finset.prod_erase_mul Finset.univ (fun k : Fin (n x)=>if k.val=i.val then 1 else degree (x,k.val))
    (Finset.mem_univ i)]
  simp only [ite_true,mul_one]
  apply Finset.prod_congr rfl
  intro k hk
  have hNe : k.val≠i.val := fun he=>(Finset.mem_erase.mp hk).1 (Fin.ext he)
  rw [if_neg hNe]
lemma uniform_resultant_degree_metadata_proof
    (n : Word → ℕ) (degree : Word × ℕ → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hd : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat) :
    ∃ (P S : Word × ℕ → ℕ) (M : Word → ℕ),
      ComputableTidilyInPolyTime P (encPair encBits encNat) encNat ∧
      ComputableTidilyInPolyTime S (encPair encBits encNat) encNat ∧
      ComputableTidilyInPolyTime M encBits encNat ∧
      (∀ (x : Word) (k : ℕ),k ≤ x.length →
        P (x,k)=(∏ i : Fin k,degree (x,i.val)) ∧
        S (x,k)=(∑ i : Fin k,degree (x,i.val))) ∧
      ∀ x,n x ≤ x.length →
        M x=(∑ i : Fin (n x),∏ k∈Finset.univ.erase i,degree (x,k.val)) := by
  exact ⟨degreePrefixProduct degree,degreePrefixSum degree,resultantDegreeMetadata n degree,
    native_degreePrefixProduct degree hd,native_degreePrefixSum degree hd,
    native_resultantDegreeMetadata n degree hn hd,
    (fun x k hk=>⟨degreePrefixProduct_correct degree x k hk,degreePrefixSum_correct degree x k hk⟩),
    fun x hx=>resultantDegreeMetadata_correct n degree x hx⟩
end APSCounting893.Main
end Component_3

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution
    (n : Word → ℕ) (degree : Word × ℕ → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hd : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat) :
    ∃ (P S : Word × ℕ → ℕ) (M : Word → ℕ),
      ComputableTidilyInPolyTime P (encPair encBits encNat) encNat ∧
      ComputableTidilyInPolyTime S (encPair encBits encNat) encNat ∧
      ComputableTidilyInPolyTime M encBits encNat ∧
      (∀ (x : Word) (k : ℕ),k ≤ x.length →
        P (x,k)=(∏ i : Fin k,degree (x,i.val)) ∧
        S (x,k)=(∑ i : Fin k,degree (x,i.val))) ∧
      ∀ x,n x ≤ x.length →
        M x=(∑ i : Fin (n x),∏ k∈Finset.univ.erase i,degree (x,k.val)) := by
  exact uniform_resultant_degree_metadata_proof n degree hn hd
