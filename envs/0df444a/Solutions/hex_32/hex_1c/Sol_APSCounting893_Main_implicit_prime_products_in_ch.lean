-- Prove2me | solution 1 for APSCounting893.Main.implicit_prime_products_in_ch
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:25:50.377802+00:00
-- url     : https://prove2.me/submissions/7a718e6a-5d42-476b-84f2-44b9520c6d7b

import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_18.hex_3f.Def_APSCounting893_Main_ImplicitCountingArithmetic
import Definitions.hex_70.hex_a7.Def_APSCounting893_Main_ImplicitPrimeProducts
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_b4.hex_fa.Def_APSCounting893_Main_SmallPrimeResidueOracles
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_32.hex_31.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Fold
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Definitions.hex_3b.hex_a3.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder_Nat
import Definitions.hex_3a.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Frame_Basic
import Definitions.hex_fe.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Length
import Definitions.hex_49.hex_b4.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Words
import Mathlib
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Theorems.hex_33.hex_ab.Thm_APSCounting893_Main_bounded_least_witness_graph_in_ch
import Theorems.hex_63.hex_9f.Thm_APSCounting893_Main_bounded_majority_oracle_pp
import Theorems.hex_9e.hex_89.Thm_APSCounting893_Main_bounded_quantification_oracle_pp
import Theorems.hex_11.hex_69.Thm_APSCounting893_Main_implicit_binary_to_residue_graph
import Theorems.hex_02.hex_a0.Thm_APSCounting893_Main_native_polynomial_oracle_preimage
import Theorems.hex_0a.hex_4d.Thm_APSCounting893_Main_packed_discrete_log_product
import Theorems.hex_3e.hex_ff.Thm_APSCounting893_Main_stack_program_polynomial_simulation
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
lemma unframe_pairWord (x y : Word) : Turing.MultiTapeTM.unframe (pairWord x y)=x :=
  Turing.MultiTapeTM.unframe_frame_append x y
lemma dropFrame_pairWord (x y : Word) : Turing.MultiTapeTM.dropFrame (pairWord x y)=y :=
  Turing.MultiTapeTM.dropFrame_frame_append x y
end APSCounting893.Main
end Component_0

section Component_1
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
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
lemma boundedLeastValue_lt (A : Language) (a b : ℕ) (x : Word) :
    boundedLeastValue A a b x < 2^polyBound a b x.length := by
  classical
  unfold boundedLeastValue
  split_ifs with h
  · exact (Nat.find_spec h).1
  · positivity

lemma AtCHLevel.bounded_least_graph {A : Language} {j : ℕ} (hA : AtCHLevel j A) (a b : ℕ) :
    AtCHLevel (j+8) (NaturalGraphLanguage (boundedLeastValue A a b)) :=
  bounded_least_witness_graph_in_ch A j a b hA
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
set_option linter.constructorNameAsVariable false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma modularPowerStep_bound (p : ℕ) (z : ℕ × ℕ) (b : Bool) :
    (modularPowerStep p z b).1 < max 2 p ∧ (modularPowerStep p z b).2 < max 2 p := by
  have hp : 0 < max 2 p := lt_of_lt_of_le (by decide : 0<2) (le_max_left _ _)
  cases b <;> exact ⟨Nat.mod_lt _ hp,Nat.mod_lt _ hp⟩

lemma modularPowerFold_bound (p : ℕ) (w : List Bool) (z : ℕ × ℕ)
    (hz : z.1 < max 2 p ∧ z.2 < max 2 p) :
    (w.foldl (modularPowerStep p) z).1 < max 2 p ∧
      (w.foldl (modularPowerStep p) z).2 < max 2 p := by
  induction w generalizing z with
  | nil => exact hz
  | cons b w ih => exact ih _ (modularPowerStep_bound p z b)

lemma modularPowerFold_cast (p : ℕ) (w : List Bool) (z : ℕ × ℕ) :
    ((w.foldl (modularPowerStep p) z).1 : ZMod (max 2 p))=
      (z.1 : ZMod (max 2 p))*(z.2 : ZMod (max 2 p))^(ofBits w) := by
  induction w generalizing z with
  | nil => simp [ofBits]
  | cons b w ih =>
    rw [List.foldl_cons,ih]
    cases b with
    | false =>
      simp only [modularPowerStep,Bool.false_eq_true,ite_false,ofBits,List.foldr_cons,Nat.bit_false,
        ZMod.natCast_mod,Nat.cast_mul]
      rw [←pow_two,←pow_mul]
    | true =>
      simp only [modularPowerStep,ite_true,ofBits,List.foldr_cons,Nat.bit_true,
        ZMod.natCast_mod,Nat.cast_mul]
      rw [←pow_two,←pow_mul,pow_succ]
      ring

lemma modularPowerFold_value (p : ℕ) (w : List Bool) (z : ℕ × ℕ) :
    (w.foldl (modularPowerStep p) z).1 % max 2 p=
      (z.1*z.2^(ofBits w))%max 2 p := by
  have hh := modularPowerFold_cast p w z
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp (by simpa only [Nat.cast_mul,Nat.cast_pow] using hh)

lemma modularPower_eq_pow_mod (a e p : ℕ) : modularPower a e p=a^e%max 2 p := by
  have hp : 0 < max 2 p := lt_of_lt_of_le (by decide : 0<2) (le_max_left _ _)
  have hb := (modularPowerFold_bound p e.bits (1%max 2 p,a%max 2 p)
    ⟨Nat.mod_lt _ hp,Nat.mod_lt _ hp⟩).1
  change modularPower a e p < max 2 p at hb
  have hv : (modularPower a e p : ZMod (max 2 p))=(a : ZMod (max 2 p))^e := by
    simpa only [modularPower,ofBits,Nat.foldr_bit_bits,ZMod.natCast_mod,Nat.cast_one,one_mul]
      using modularPowerFold_cast p e.bits (1%max 2 p,a%max 2 p)
  have hh := (ZMod.natCast_eq_natCast_iff' (modularPower a e p) (a^e) (max 2 p)).mp
    (by simpa only [Nat.cast_pow] using hv)
  rwa [Nat.mod_eq_of_lt hb] at hh

end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_power_modulus : ComputableTidilyInPolyTime (fun p : ℕ => max 2 p) encNat encNat := by
  have hi := id' (encIn:=encNat)
  have hc := binary_le' (const 2) hi
  have hh := ite_decide hc hi (const 2)
  apply hh.of_enc_eq
  intro p
  by_cases hp : 2 ≤ p
  · simp only [if_pos hp,max_eq_right hp]
  · simp only [if_neg hp,max_eq_left (by omega : p ≤ 2)]

lemma native_modularPowerStep : ComputableTidilyInPolyTime
    (fun q : (ℕ × (ℕ × ℕ)) × Bool => modularPowerStep q.1.1 q.1.2 q.2)
    (encPair (encPair encNat (encPair encNat encNat)) encBool) (encPair encNat encNat) := by
  have hi := id' (encIn:=encPair (encPair encNat (encPair encNat encNat)) encBool)
  have hp := native_power_modulus.comp hi.fst'.fst'
  have hs := hi.fst'.snd'.fst'
  have ht := hi.fst'.snd'.snd'
  have hyes := binary_mod' (binary_mul' hs ht) hp
  have hno := binary_mod' hs hp
  have hfirst := hi.snd'.cond hyes hno
  have hsecond := binary_mod' (binary_mul' ht ht) hp
  exact hfirst.prod hsecond

lemma power_modulus_bits (p : ℕ) : (max 2 p).bits.length ≤ p.bits.length+2 := by
  by_cases hp : 2 ≤ p
  · rw [max_eq_right hp];omega
  · rw [max_eq_left (by omega : p ≤ 2)]
    change 2 ≤ p.bits.length+2
    omega

lemma modularPowerStep_encoding_bound (p : ℕ) (z : ℕ × ℕ) (b : Bool) :
    (encPair encNat encNat (modularPowerStep p z b)).length ≤ 3*p.bits.length+7 := by
  have hz := modularPowerStep_bound p z b
  have hsize (v : ℕ) (hv : v < max 2 p) : v.bits.length ≤ p.bits.length+2 := by
    have hh : v.bits.length ≤ (max 2 p).bits.length := by
      simpa only [Nat.size_eq_bits_len] using Nat.size_le_size (Nat.le_of_lt hv)
    exact hh.trans (power_modulus_bits p)
  have h1 := hsize _ hz.1
  have h2 := hsize _ hz.2
  simp only [length_encPair,encNat_apply]
  omega

lemma native_modularPower : ComputableTidilyInPolyTime
    (fun q : ℕ × (ℕ × ℕ) => modularPower q.2.1 q.2.2 q.1)
    (encPair encNat (encPair encNat encNat)) encNat := by
  let encI := encPair encNat (encPair encNat encNat)
  have hinput := id' (encIn:=encI)
  have hp := native_power_modulus.comp hinput.fst'
  have hinit := (binary_mod' (const 1) hp).prod (binary_mod' hinput.snd'.fst' hp)
  have hlist := natBits.comp hinput.snd'.snd'
  have hi := fst (encPair encI (encPair encNat encNat)) encBool
  have hb := snd (encPair encI (encPair encNat encNat)) encBool
  have hstep := native_modularPowerStep.comp ((hi.fst'.fst'.prod hi.snd').prod hb)
  have hfold : ComputableTidilyInPolyTime
      (fun q : ℕ × (ℕ × ℕ) => q.2.2.bits.foldl (modularPowerStep q.1)
        (1%max 2 q.1,q.2.1%max 2 q.1)) encI (encPair encNat encNat) := by
    apply foldlWithInput_of_bounded_growth (growth:=fun q : ℕ × (ℕ × ℕ) => 3*q.1.bits.length+7)
      hinit ⟨hlist,hstep,inferInstance,inferInstance⟩
    refine ⟨PolyBounded.of_forall_le 10 1 ?_,?_⟩
    · intro q
      have hp := length_le_encPair_left encNat (encPair encNat encNat) q
      simp only [encNat_apply] at hp
      simp only [pow_one]
      dsimp only [encI]
      omega
    · intro q z b _
      exact (modularPowerStep_encoding_bound q.1 z b).trans (Nat.le_add_left _ _)
  exact hfold.fst'

end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
namespace APSCounting893.Main
lemma boundedLeastValue_witness_mem (A : Language) (a b : ℕ) (x : Word)
    (h : ∃ e : ℕ,e < 2^polyBound a b x.length ∧ A (Turing.MultiTapeTM.frame x++e.bits)) :
    boundedLeastValue A a b x < 2^polyBound a b x.length ∧
      A (Turing.MultiTapeTM.frame x++(boundedLeastValue A a b x).bits) := by
  classical
  unfold boundedLeastValue
  rw [dif_pos h]
  exact Nat.find_spec h


end APSCounting893.Main
end Component_6

section Component_7

end Component_7

section Component_8
set_option autoImplicit false
set_option maxHeartbeats 4000000

section CodecPart_0

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma unaryPrefix_append_injective (a b : ℕ) (u v : Word)
    (h : List.replicate a true ++ false :: u = List.replicate b true ++ false :: v) :
    a = b ∧ u = v := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero => simpa using h
      | succ b => simp [List.replicate_succ] at h
  | succ a ih =>
      cases b with
      | zero => simp [List.replicate_succ] at h
      | succ b =>
          simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
          obtain ⟨hab, huv⟩ := ih b h
          exact ⟨congrArg Nat.succ hab, huv⟩

lemma nat_bits_fold (n : ℕ) : n.bits.foldr Nat.bit 0 = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih => simp only [Nat.bits_append_bit n b hn, List.foldr_cons, ih]

lemma encodeNat_append_injective (a b : ℕ) (u v : Word)
    (h : encodeNat a ++ u = encodeNat b ++ v) : a = b ∧ u = v := by
  have hh : List.replicate a.bits.length true ++ false :: (a.bits ++ u) =
      List.replicate b.bits.length true ++ false :: (b.bits ++ v) := by
    simpa only [encodeNat, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using h
  obtain ⟨hlen, hsuffix⟩ := unaryPrefix_append_injective _ _ _ _ hh
  have hbits : a.bits = b.bits := by
    have ht := congrArg (List.take a.bits.length) hsuffix
    rw [List.take_left] at ht
    rwa [hlen, List.take_left] at ht
  have hab : a = b := by
    have ht := congrArg (List.foldr Nat.bit 0) hbits
    simpa only [nat_bits_fold] using ht
  subst b
  exact ⟨rfl, List.append_cancel_left hsuffix⟩

lemma encodeNatList_append_injective (l l' : List ℕ) (u v : Word)
    (h : encodeList encodeNat l ++ u = encodeList encodeNat l' ++ v) : l = l' ∧ u = v := by
  have hh : encodeNat l.length ++ (l.flatMap encodeNat ++ u) =
      encodeNat l'.length ++ (l'.flatMap encodeNat ++ v) := by simpa only [encodeList, List.append_assoc] using h
  obtain ⟨hlen, hsuffix⟩ := encodeNat_append_injective _ _ _ _ hh
  clear h hh
  induction l generalizing l' with
  | nil =>
      have hl' : l' = [] := List.length_eq_zero_iff.mp hlen.symm
      subst l'
      exact ⟨rfl, hsuffix⟩
  | cons a l ih =>
      cases l' with
      | nil => simp at hlen
      | cons b l' =>
          have hh : encodeNat a ++ (l.flatMap encodeNat ++ u) =
              encodeNat b ++ (l'.flatMap encodeNat ++ v) := by
            simpa only [List.flatMap_cons, List.append_assoc] using hsuffix
          obtain ⟨hab, hs⟩ := encodeNat_append_injective _ _ _ _ hh
          obtain ⟨hll, huv⟩ := ih l' (Nat.succ.inj hlen) hs
          exact ⟨congrArg₂ List.cons hab hll, huv⟩

lemma coefficientPart_append_injective (p p' : CoefficientPart) (u v : Word)
    (h : p.encode ++ u = p'.encode ++ v) : p = p' ∧ u = v := by
  cases p <;> cases p' <;> simp_all [CoefficientPart.encode]

lemma coefficientQuery_injective {k : ℕ}
    (x x' : Word) (e e' : Fin (k + 1) →₀ ℕ) (part part' : CoefficientPart) (q q' : ℕ)
    (h : coefficientQuery x e part q = coefficientQuery x' e' part' q') :
    x = x' ∧ e = e' ∧ part = part' ∧ q = q' := by
  have hh := encodeNat_append_injective x.length x'.length
    (x ++ encodeList encodeNat (List.ofFn (fun i => e i)) ++ part.encode ++ encodeNat q)
    (x' ++ encodeList encodeNat (List.ofFn (fun i => e' i)) ++ part'.encode ++ encodeNat q')
    (by simpa only [coefficientQuery, List.append_assoc] using h)
  have hx : x = x' := by
    have ht := congrArg (List.take x.length) hh.2
    simp only [List.append_assoc] at ht
    rw [List.take_left] at ht
    rwa [hh.1, List.take_left] at ht
  subst x'
  have hs := List.append_cancel_left (show
    x ++ (encodeList encodeNat (List.ofFn (fun i => e i)) ++ part.encode ++ encodeNat q) =
    x ++ (encodeList encodeNat (List.ofFn (fun i => e' i)) ++ part'.encode ++ encodeNat q') from
      by simpa only [List.append_assoc] using hh.2)
  obtain ⟨helist, hs⟩ := encodeNatList_append_injective _ _
    (part.encode ++ encodeNat q) (part'.encode ++ encodeNat q')
    (by simpa only [List.append_assoc] using hs)
  have he : e = e' := by
    apply Finsupp.ext
    intro i
    exact congrFun (List.ofFn_injective helist) i
  obtain ⟨hpart, hq⟩ := coefficientPart_append_injective _ _ _ _ hs
  have hq' : q = q' := (encodeNat_append_injective q q' [] [] (by simpa using hq)).1
  exact ⟨rfl, he, hpart, hq'⟩

lemma coefficientBitLanguage_query_iff {k : ℕ} (rho : CoefficientRepresentation k)
    (x : Word) (e : Fin (k + 1) →₀ ℕ) (part : CoefficientPart) (q : ℕ) :
    CoefficientBitLanguage rho (coefficientQuery x e part q) ↔ representationBit (rho x e) part q = true := by
  constructor
  · rintro ⟨x', e', part', q', h, hb⟩
    obtain ⟨hx, he, hp, hq⟩ := coefficientQuery_injective _ _ _ _ _ _ _ _ h
    subst x'; subst e'; subst part'; subst q'
    exact hb
  · intro h
    exact ⟨x, e, part, q, rfl, h⟩

end APSCounting893.Main
end CodecPart_0

section CodecPart_1

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace APSCounting893.Main

def incrementBits : Word → Word
  | [] => [true]
  | false :: w => true :: w
  | true :: w => false :: incrementBits w

lemma incrementBits_length_le (w : Word) : (incrementBits w).length ≤ w.length + 1 := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [incrementBits] <;> omega

lemma incrementBits_nat_bits (n : ℕ) : incrementBits n.bits = (n + 1).bits := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih =>
      cases b with
      | false =>
          rw [Nat.bits_append_bit n false hn]
          have heq : Nat.bit false n + 1 = Nat.bit true n := by simp [Nat.bit_val]
          rw [heq, Nat.bits_append_bit n true (by intro; rfl)]
          rfl
      | true =>
          rw [Nat.bits_append_bit n true hn]
          change false :: incrementBits n.bits = _
          rw [ih]
          have heq : Nat.bit true n + 1 = Nat.bit false (n + 1) := by simp [Nat.bit_val]; omega
          rw [heq, Nat.bits_append_bit (n + 1) false (by intro h; omega)]

lemma incrementBits_ne_nil (w : Word) : incrementBits w ≠ [] := by
  cases w with
  | nil => decide
  | cons b w => cases b <;> simp [incrementBits]

lemma canonicalBits_tail (b : Bool) (w : Word) (h : canonicalBits (b :: w) = true) :
    canonicalBits w = true := by
  cases w <;> simpa [canonicalBits] using h

lemma bitsValue_pos_of_canonical {w : Word} (h : canonicalBits w = true) (hne : w ≠ []) :
    0 < bitsValue w := by
  induction w with
  | nil => exact (hne rfl).elim
  | cons b w ih =>
      cases w with
      | nil =>
          have hb : b = true := h
          subst b
          decide
      | cons c w =>
          have ht : 0 < bitsValue (c :: w) := ih (canonicalBits_tail b _ h) (by simp)
          cases b <;> simp only [bitsValue, List.foldr_cons, Nat.bit_val] at ht ⊢ <;> omega

lemma bitsValue_bits_of_canonical (w : Word) (h : canonicalBits w = true) :
    (bitsValue w).bits = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
      have hw := canonicalBits_tail b w h
      change (Nat.bit b (bitsValue w)).bits = b :: w
      rw [Nat.bits_append_bit (bitsValue w) b]
      · rw [ih hw]
      · intro hn
        by_cases hz : w = []
        · subst w
          exact h
        · exact ((bitsValue_pos_of_canonical hw hz).ne' hn).elim

lemma canonicalBits_nat_bits (n : ℕ) : canonicalBits n.bits = true := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih =>
      rw [Nat.bits_append_bit n b hn]
      by_cases hz : n = 0
      · subst n
        exact hn rfl
      · have hnil : n.bits ≠ [] := by
          intro heq
          have hv := nat_bits_fold n
          rw [heq] at hv
          exact hz hv.symm
        cases hw : n.bits with
        | nil => exact (hnil hw).elim
        | cons c w => simpa [canonicalBits, hw] using ih

lemma canonicalBits_append_singleton (w : Word) (b : Bool) : canonicalBits (w ++ [b]) = b := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      cases w with
      | nil => rfl
      | cons c w => exact ih

lemma canonicalBits_eq_reverse_headD (w : Word) : canonicalBits w = w.reverse.headD true := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih => simp [canonicalBits_append_singleton]

lemma nat_bits_reverse_head (n : ℕ) : n.bits.reverse.headD true = true := by
  rw [← canonicalBits_eq_reverse_headD, canonicalBits_nat_bits]

end APSCounting893.Main
end CodecPart_1

section CodecPart_2

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace APSCounting893.Main

lemma readUnary_code (k : ℕ) (rest : Word) :
    readUnary (List.replicate k true ++ false :: rest) = some (k, rest) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, readUnary, ih, Option.map_some]

lemma readUnary_inverse (w : Word) (k : ℕ) (rest : Word) (h : readUnary w = some (k, rest)) :
    w = List.replicate k true ++ false :: rest := by
  induction w generalizing k rest with
  | nil => simp [readUnary] at h
  | cons b w ih =>
      cases b with
      | false =>
          have heq : (0, w) = (k, rest) := by simpa [readUnary] using h
          cases heq
          rfl
      | true =>
          cases hw : readUnary w with
          | none => simp [readUnary, hw] at h
          | some p =>
              have heq : (p.1 + 1, p.2) = (k, rest) := by simpa [readUnary, hw] using h
              obtain ⟨hk, hr⟩ := Prod.mk.inj heq
              subst k
              rw [← hr, ih p.1 p.2 hw]
              simp [List.replicate_succ]

lemma decodeNat_code (n : ℕ) (rest : Word) : decodeNat (encodeNat n ++ rest) = some (n, rest) := by
  have hw : encodeNat n ++ rest = List.replicate n.bits.length true ++ false :: (n.bits ++ rest) := by
    simp [encodeNat, List.append_assoc]
  rw [hw]
  simp [decodeNat, readUnary_code, List.take_left, canonicalBits_nat_bits, bitsValue, nat_bits_fold]

lemma decodeNat_inverse (w : Word) (n : ℕ) (rest : Word) (h : decodeNat w = some (n, rest)) :
    w = encodeNat n ++ rest := by
  cases hu : readUnary w with
  | none => simp [decodeNat, hu] at h
  | some p =>
      have hw := readUnary_inverse w p.1 p.2 hu
      by_cases hlen : p.1 ≤ p.2.length
      · by_cases hc : canonicalBits (p.2.take p.1) = true
        · have heq : (bitsValue (p.2.take p.1), p.2.drop p.1) = (n, rest) := by
            simpa [decodeNat, hu, hlen, hc] using h
          obtain ⟨hn, hr⟩ := Prod.mk.inj heq
          have hb : n.bits = p.2.take p.1 := by rw [← hn]; exact bitsValue_bits_of_canonical _ hc
          have hk : n.bits.length = p.1 := by rw [hb, List.length_take, Nat.min_eq_left hlen]
          rw [hw]
          simp only [encodeNat, hk]
          rw [hb, ← hr]
          simp [List.append_assoc]
        · simp [decodeNat, hu, hlen, hc] at h
      · simp [decodeNat, hu, hlen] at h

lemma readUnary_none_iff (w : Word) : readUnary w = none ↔ w = List.replicate w.length true := by
  induction w with
  | nil => simp [readUnary]
  | cons b w ih =>
      cases b with
      | false => simp [readUnary, List.replicate_succ]
      | true => simpa [readUnary, List.replicate_succ] using ih

lemma readUnary_length (w : Word) (k : ℕ) (rest : Word) (h : readUnary w = some (k, rest)) :
    w.length = k + 1 + rest.length := by
  rw [readUnary_inverse w k rest h]
  simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

end APSCounting893.Main
end CodecPart_2
end Component_8

section Component_9
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma naturalBitQuery_correct (F : Word → ℕ) (x : Word) (q : ℕ) :
    NaturalBitLanguage F (naturalBitQuery x q) ↔ (F x).testBit q=true := by
  constructor
  · rintro ⟨y,r,he,hbit⟩
    have hframe := Turing.MultiTapeTM.frame_append_inj he
    have hy : x=y := hframe.1
    have hq : q=r := (encodeNat_append_injective q r [] [] (by simpa only [List.append_nil] using hframe.2)).1
    simpa only [hy,hq] using hbit
  · intro h;exact ⟨x,q,rfl,h⟩

end APSCounting893.Main
end Component_9

section Component_10

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace APSCounting893.Main

noncomputable def haltMachine (b : Bool) : OracleMachine where
  states := 1
  alphabet := 0
  tapes := 4
  inputTape := 0
  randomTape := 1
  queryTape := 2
  outputTape := 3
  distinctTapes := by decide
  initial := 0
  transition := fun _ _ => .halt b

lemma haltMachine_answer_one (b : Bool) (A : Language) (x w : Word) :
    (machineRun (haltMachine b) A x w 1).answer = some b := rfl

lemma constant_inOracleP (A : Language) (b : Bool) : InOracleP A (fun _ => b = true) := by
  refine ⟨haltMachine b, 1, 0, ?_⟩
  intro x
  exact ⟨b, haltMachine_answer_one b A x [], Iff.rfl⟩

lemma constant_inOraclePP (A : Language) (b : Bool) : InOraclePP A (fun _ => b = true) := by
  refine ⟨haltMachine b, 1, 0, 0, 0, ?_, ?_⟩
  · intro x w hw
    rw [show polyBound 1 0 x.length = 1 by simp [polyBound], haltMachine_answer_one]
    rfl
  · intro x
    simp only [polyBound, pow_zero, mul_one, zero_mul, pow_zero, haltMachine_answer_one]
    cases b <;> simp

lemma constant_inCountingHierarchy (b : Bool) : InCountingHierarchy (fun _ => b = true) := by
  exact ⟨0, constant_inOracleP (fun _ => False) b⟩

lemma constant_atCHLevel (j : ℕ) (b : Bool) : AtCHLevel j (fun _ => b = true) := by
  induction j with
  | zero => exact constant_inOracleP _ b
  | succ j ih => exact ⟨fun _ => b = true, ih, constant_inOraclePP _ b⟩

lemma machineStep_halted (M : OracleMachine) (A : Language) (cfg : MachineConfig M)
    (h : cfg.answer.isSome) : machineStep M A cfg = cfg := by
  simp only [machineStep, if_pos h]

lemma machineRun_succ (M : OracleMachine) (A : Language) (x w : Word) (t : ℕ) :
    machineRun M A x w (t + 1) = machineStep M A (machineRun M A x w t) := by
  exact Function.iterate_succ_apply' _ _ _

lemma machineRun_halted_persistent (M : OracleMachine) (A : Language) (x w : Word)
    (t s : ℕ) (h : (machineRun M A x w t).answer.isSome) :
    machineRun M A x w (t + s) = machineRun M A x w t := by
  induction s with
  | zero => simp
  | succ s ih =>
      rw [Nat.add_succ]
      rw [machineRun_succ]
      rw [ih, machineStep_halted M A _ h]

end APSCounting893.Main
end Component_10

section Component_11

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

noncomputable def negateMachine (M : OracleMachine) : OracleMachine :=
  { M with transition := fun q symbols => match M.transition q symbols with
    | .step q write move => .step q write move
    | .query yes no => .query yes no
    | .halt b => .halt (!b) }

def negateConfig (M : OracleMachine) (cfg : MachineConfig M) : MachineConfig (negateMachine M) where
  state := cfg.state
  tapes := cfg.tapes
  answer := cfg.answer.map Bool.not

lemma negateMachine_step (M : OracleMachine) (A : Language) (cfg : MachineConfig M) :
    machineStep (negateMachine M) A (negateConfig M cfg) = negateConfig M (machineStep M A cfg) := by
  classical
  rcases cfg with ⟨q, tapes, answer⟩
  cases answer with
  | some b => rfl
  | none =>
      cases h : M.transition q (fun j => (tapes j).read (tapes j).head) with
      | step q' write move => simp [machineStep, negateMachine, negateConfig, h]
      | query yes no => simp [machineStep, negateMachine, negateConfig, h]
      | halt b => simp [machineStep, negateMachine, negateConfig, h]

lemma negateMachine_initial (M : OracleMachine) (x w : Word) :
    initialConfig (negateMachine M) x w = negateConfig M (initialConfig M x w) := rfl

lemma negateMachine_run (M : OracleMachine) (A : Language) (x w : Word) (t : ℕ) :
    machineRun (negateMachine M) A x w t = negateConfig M (machineRun M A x w t) := by
  induction t with
  | zero => exact negateMachine_initial M x w
  | succ t ih =>
      rw [machineRun_succ, machineRun_succ, ih, negateMachine_step]

lemma InOracleP.compl {A L : Language} (hL : InOracleP A L) : InOracleP A (fun x => ¬ L x) := by
  obtain ⟨M, c, d, hM⟩ := hL
  refine ⟨negateMachine M, c, d, ?_⟩
  intro x
  obtain ⟨b, hb, hbx⟩ := hM x
  refine ⟨!b, ?_, ?_⟩
  · rw [negateMachine_run]
    change (machineRun M A x [] (polyBound c d x.length)).answer.map Bool.not = some (!b)
    rw [hb]
    rfl
  · cases b <;> simp_all

lemma InOracleP.inOraclePP {A L : Language} (hL : InOracleP A L) : InOraclePP A L := by
  obtain ⟨M, c, d, hM⟩ := hL
  refine ⟨M, c, d, 0, 0, ?_, ?_⟩
  · intro x w hw
    have hw0 : w = [] := List.length_eq_zero_iff.mp (by simpa [polyBound] using hw)
    subst w
    obtain ⟨b, hb, _⟩ := hM x
    rw [hb]
    rfl
  · intro x
    obtain ⟨b, hb, hbx⟩ := hM x
    have hset : {w : Word | w.length = polyBound 0 0 x.length ∧
        (machineRun M A x w (polyBound c d x.length)).answer = some true} =
        if b then {[]} else ∅ := by
      ext w
      simp only [polyBound, zero_mul, List.length_eq_zero_iff, Set.mem_setOf_eq]
      by_cases hw : w = []
      · subst w
        dsimp [polyBound] at hb
        cases b <;> simp [hb]
      · simp [hw]
    rw [hset]
    cases b <;> simp_all [polyBound]

end APSCounting893.Main
end Component_11

section Component_12
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

def taggedOracle (A : Language) : Language
  | false::false::rest => A rest
  | false::true::rest => ¬ A rest
  | true::b::_ => b=true
  | _ => False

def taggedOracleProgram : StackProgram (Fin 7) 0 where
  initial:=0
  transition:=fun q =>
    if q=0 then .pop 0 1 2 6
    else if q=1 then .pop 0 3 4 6
    else if q=2 then .pop 0 6 5 6
    else if q=3 then .query 0 5 6
    else if q=4 then .query 0 6 5
    else .halt (decide (q=5))

lemma taggedOracleProgram_answer (A : Language) (x : Word) :
    (taggedOracleProgram.run A x [] 4).answer=
      some (@decide (taggedOracle A x) (Classical.propDecidable _)) := by
  classical
  cases x with
  | nil => simp [taggedOracle,taggedOracleProgram,StackProgram.run,StackProgram.step,
      StackProgram.initialConfig,Function.iterate_succ_apply']
  | cons b rest =>
    cases b with
    | false =>
      cases rest with
      | nil => simp [taggedOracle,taggedOracleProgram,StackProgram.run,StackProgram.step,
          StackProgram.initialConfig,Function.iterate_succ_apply']
      | cons mode rest =>
        cases mode <;> by_cases ha : A rest <;>
          simp [taggedOracle,taggedOracleProgram,StackProgram.run,StackProgram.step,
            StackProgram.initialConfig,Function.iterate_succ_apply',ha]
    | true =>
      cases rest with
      | nil => simp [taggedOracle,taggedOracleProgram,StackProgram.run,StackProgram.step,
          StackProgram.initialConfig,Function.iterate_succ_apply']
      | cons b rest => cases b <;>
          simp [taggedOracle,taggedOracleProgram,StackProgram.run,StackProgram.step,
            StackProgram.initialConfig,Function.iterate_succ_apply']

lemma taggedOracle_inOracleP (A : Language) : InOracleP A (taggedOracle A) := by
  apply stack_program_polynomial_simulation taggedOracleProgram A (taggedOracle A) 4 0
  intro x
  refine ⟨@decide (taggedOracle A x) (Classical.propDecidable _),?_,by simp⟩
  simpa only [polyBound,pow_zero,mul_one] using taggedOracleProgram_answer A x

lemma AtCHLevel.tagged {j : ℕ} {A : Language} (hA : AtCHLevel j A) :
    AtCHLevel (j+1) (taggedOracle A) := ⟨A,hA,(taggedOracle_inOracleP A).inOraclePP⟩

end APSCounting893.Main
end Component_12

section Component_13
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace APSCounting893.Main

lemma AtCHLevel.native_tagged_preimage {j : ℕ} {A : Language} (hA : AtCHLevel j A)
    (f : Word → Word)
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) :
    AtCHLevel (j+2) (fun x => taggedOracle A (f x)) := by
  exact ⟨taggedOracle A,hA.tagged,(native_polynomial_oracle_preimage f hf (taggedOracle A)).inOraclePP⟩

lemma AtCHLevel.native_tagged_majority {j : ℕ} {A : Language} (hA : AtCHLevel j A)
    (f : Word → Word)
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
    (a b : ℕ) :
    AtCHLevel (j+3) (fun x => 2^polyBound a b x.length <
      2*Set.ncard {w : Word | w.length=polyBound a b x.length ∧ taggedOracle A (f (pairWord x w))}) := by
  exact ⟨fun z => taggedOracle A (f z),hA.native_tagged_preimage f hf,
    bounded_majority_oracle_pp _ a b⟩

end APSCounting893.Main
end Component_13

section Component_14
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace APSCounting893.Main

lemma AtCHLevel.native_tagged_exists {j : ℕ} {A : Language} (hA : AtCHLevel j A)
    (f : Word → Word)
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
    (a b : ℕ) (ha : 0 < a) :
    AtCHLevel (j+3) (fun x => ∃ w : Word,w.length=polyBound a b x.length ∧
      taggedOracle A (f (pairWord x w))) := by
  have hp := hA.native_tagged_preimage f hf
  exact ⟨_,hp,(bounded_quantification_oracle_pp _ a b ha).1⟩

lemma AtCHLevel.native_tagged_forall {j : ℕ} {A : Language} (hA : AtCHLevel j A)
    (f : Word → Word)
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
    (a b : ℕ) (ha : 0 < a) :
    AtCHLevel (j+3) (fun x => ∀ w : Word,w.length=polyBound a b x.length →
      taggedOracle A (f (pairWord x w))) := by
  have hp := hA.native_tagged_preimage f hf
  exact ⟨_,hp,(bounded_quantification_oracle_pp _ a b ha).2⟩

end APSCounting893.Main
end Component_14

section Component_15
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def naturalLessQuery (z : Word) : Word :=
  let whole := Turing.MultiTapeTM.unframe z
  let witnessWord := Turing.MultiTapeTM.dropFrame z
  if ofBits (Turing.MultiTapeTM.dropFrame whole)<ofBits witnessWord then
    [false,false]++Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe whole)++witnessWord
  else [true,false]

lemma native_naturalLessQuery : ComputableTidilyInPolyTime naturalLessQuery encBits encBits := by
  have hwhole := ComputableTidilyInPolyTime.unframe
  have hw := ComputableTidilyInPolyTime.dropFrame
  have ht := bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp hwhole)
  have hv := bitsToNat.comp hw
  have hcmp := binary_lt' ht hv
  have hdomain := ComputableTidilyInPolyTime.unframe.comp hwhole
  have hyes := bitsAppend (const [false,false]) (bitsAppend ((bitsFrame encBits).comp hdomain) hw)
  have hh := ite_decide hcmp hyes (const [true,false])
  exact hh.of_enc_eq (fun z => rfl)

lemma naturalLessQuery_semantics (F : Word → ℕ) (z w : Word) :
    taggedOracle (NaturalGraphLanguage F) (naturalLessQuery (pairWord z w)) ↔
      ofBits (Turing.MultiTapeTM.dropFrame z)<ofBits w ∧
        F (Turing.MultiTapeTM.unframe z)=ofBits w := by
  have he : pairWord z w=Turing.MultiTapeTM.frame z++w := rfl
  rw [he]
  simp only [naturalLessQuery,unframe_frame_append,dropFrame_frame_append]
  by_cases h : ofBits (Turing.MultiTapeTM.dropFrame z)<ofBits w
  · simp [h,taggedOracle,NaturalGraphLanguage,unframe_frame_append,dropFrame_frame_append,List.append_assoc]
  · simp [h,taggedOracle]

end APSCounting893.Main
end Component_15

section Component_16
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_polyBound_unary (a b : ℕ) : ComputableTidilyInPolyTime
    (polyBound a b) encUnary encUnary := by
  have hi := id' (encIn:=encUnary)
  have hplus := unary_add.comp (hi.prod (const 1))
  have hp := (unary_pow b).comp hplus
  have hh := unary_mul.comp ((const a).prod hp)
  exact hh.of_enc_eq (fun n => rfl)

def smallSumQuery (a b c d : ℕ) (z : Word) : Word :=
  let countInput := Turing.MultiTapeTM.unframe z
  let x := Turing.MultiTapeTM.unframe countInput
  let w := Turing.MultiTapeTM.dropFrame z
  let r := polyBound a b x.length
  let s := polyBound c d x.length
  if r+s≤w.length ∧ (w.drop (r+s)).all (!·)=true then
    [false,false]++Turing.MultiTapeTM.frame (Turing.MultiTapeTM.frame x++w.take r)++
      (w.drop r).take s
  else [true,false]

lemma native_smallSumQuery (a b c d : ℕ) : ComputableTidilyInPolyTime
    (smallSumQuery a b c d) encBits encBits := by
  have hx := ComputableTidilyInPolyTime.unframe.comp ComputableTidilyInPolyTime.unframe
  have hw := ComputableTidilyInPolyTime.dropFrame
  have hn := length_bits.comp hx
  have hr := (native_polyBound_unary a b).comp hn
  have hs := (native_polyBound_unary c d).comp hn
  have htotal := unary_add.comp (hr.prod hs)
  have hlength := length_bits.comp hw
  have hlengthok := unary_le' htotal hlength
  have hpad := bitsDropWithInput hw htotal
  have hbitsok := allWithEncoding (encA:=encBool) (encL:=encBits)
    (bool_not.comp (snd encBits encBool)) (id' (encIn:=encBits)) hpad
  have hguard := decide_and hlengthok (decide_eq' hbitsok (const true))
  have hindex := bitsTakeWithInput hw hr
  have hvalue := bitsTakeWithInput (bitsDropWithInput hw hr) hs
  have hterm := bitsAppend ((bitsFrame encBits).comp hx) hindex
  have hquery := bitsAppend (const [false,false]) (bitsAppend ((bitsFrame encBits).comp hterm) hvalue)
  have hh := ite_decide hguard hquery (const [true,false])
  exact hh.of_enc_eq (fun z => rfl)

end APSCounting893.Main
end Component_16

section Component_17
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
set_option linter.constructorNameAsVariable false
namespace APSCounting893.Main
open Turing.MultiTapeTM

def packedTermRoot (z : Word) : Word := unframe (unframe z)
def packedTermPrime (z : Word) : ℕ := ofBits (Turing.MultiTapeTM.dropFrame (packedTermRoot z))
def packedTermGenerator (z : Word) : ℕ := ofBits (Turing.MultiTapeTM.dropFrame (Turing.MultiTapeTM.unframe z))
def packedTermPower (a b : ℕ) (z : Word) : ℕ :=
  polyBound a b (Turing.MultiTapeTM.unframe (packedTermRoot z)).length+(packedTermPrime z).bits.length+1
def packedTermFlag (a b : ℕ) (z : Word) : ℕ := 2^packedTermPower a b z
def packedTermDomain (z : Word) : Word := Turing.MultiTapeTM.frame (packedTermRoot z)++Turing.MultiTapeTM.dropFrame z
def packedTermCandidate (a b : ℕ) (z : Word) (e : ℕ) : ℕ :=
  if e=packedTermFlag a b z then 0 else modularPower (packedTermGenerator z) e (packedTermPrime z)

def packedTermPredicate (R : Word → ℕ) (a b : ℕ) (q : Word) : Prop :=
  let z := Turing.MultiTapeTM.unframe q
  let e := ofBits (Turing.MultiTapeTM.dropFrame q)
  (e < packedTermPrime z-1 ∨ e=packedTermFlag a b z) ∧
    R (packedTermDomain z)=packedTermCandidate a b z e

noncomputable def packedTermValue (R : Word → ℕ) (a b : ℕ) : Word → ℕ :=
  boundedLeastValue (packedTermPredicate R a b) (a+3) (b+2)

attribute [local irreducible] packedTermPredicate packedTermValue boundedLeastValue Nat.find

lemma word_value_bits_length (w : Word) : (ofBits w).bits.length ≤ w.length := by
  rw [Nat.size_eq_bits_len]
  apply Nat.size_le.mpr
  exact Nat.foldr_bit_lt w

lemma packedTerm_fields_length (z : Word) :
    (Turing.MultiTapeTM.unframe (packedTermRoot z)).length ≤ z.length ∧
      (packedTermPrime z).bits.length ≤ z.length := by
  have h1 := length_unframe_add_dropFrame_le z
  have h2 := length_unframe_add_dropFrame_le (Turing.MultiTapeTM.unframe z)
  have h3 := length_unframe_add_dropFrame_le (Turing.MultiTapeTM.unframe (Turing.MultiTapeTM.unframe z))
  have hp := word_value_bits_length (Turing.MultiTapeTM.dropFrame (packedTermRoot z))
  unfold packedTermPrime packedTermRoot at hp ⊢
  omega

lemma packedTermPower_bound (a b : ℕ) (z : Word) :
    packedTermPower a b z+1 ≤ polyBound (a+3) (b+2) z.length := by
  have hf := packedTerm_fields_length z
  have hp : ((Turing.MultiTapeTM.unframe (packedTermRoot z)).length+1)^b ≤ (z.length+1)^(b+2) :=
    (Nat.pow_le_pow_left (by omega) b).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hlin : z.length+1 ≤ (z.length+1)^(b+2) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ z.length+1) (by omega : 1 ≤ b+2)
  unfold packedTermPower polyBound
  nlinarith [Nat.mul_le_mul_left a hp]

lemma packedTermFlag_bound (a b : ℕ) (z : Word) :
    packedTermFlag a b z < 2^polyBound (a+3) (b+2) z.length := by
  unfold packedTermFlag
  exact Nat.pow_lt_pow_right (by decide) (by have h := packedTermPower_bound a b z;omega)

lemma packedTermPrime_lt_flag (a b : ℕ) (z : Word) :
    packedTermPrime z < packedTermFlag a b z := by
  have hp : packedTermPrime z < 2^(packedTermPrime z).bits.length := by
    simpa only [Nat.foldr_bit_bits] using Nat.foldr_bit_lt (packedTermPrime z).bits
  exact hp.trans_le (Nat.pow_le_pow_right (by decide) (by unfold packedTermPower;omega))

lemma packedTermPredicate_code (R : Word → ℕ) (a b : ℕ) (z : Word) (e : ℕ) :
    packedTermPredicate R a b (Turing.MultiTapeTM.frame z++e.bits) ↔
      (e < packedTermPrime z-1 ∨ e=packedTermFlag a b z) ∧
        R (packedTermDomain z)=packedTermCandidate a b z e := by
  simp only [packedTermPredicate,unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]

lemma packedTermValue_length (R : Word → ℕ) (a b : ℕ) (z : Word) :
    (packedTermValue R a b z).bits.length ≤ polyBound (a+3) (b+2) z.length := by
  rw [Nat.size_eq_bits_len]
  apply Nat.size_le.mpr
  simpa only [packedTermValue] using boundedLeastValue_lt (packedTermPredicate R a b) (a+3) (b+2) z

end APSCounting893.Main
end Component_17

section Component_18
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def packedTermQuery (a b : ℕ) (q : Word) : Word :=
  let z := Turing.MultiTapeTM.unframe q
  let e := ofBits (Turing.MultiTapeTM.dropFrame q)
  if e < packedTermPrime z-1 ∨ e=packedTermFlag a b z then
    [false,false]++Turing.MultiTapeTM.frame (packedTermDomain z)++
      (packedTermCandidate a b z e).bits
  else [true,false]

lemma native_packedTermQuery (a b : ℕ) : ComputableTidilyInPolyTime
    (packedTermQuery a b) encBits encBits := by
  have hz := ComputableTidilyInPolyTime.unframe
  have hhead := ComputableTidilyInPolyTime.unframe.comp hz
  have hroot := ComputableTidilyInPolyTime.unframe.comp hhead
  have hx := ComputableTidilyInPolyTime.unframe.comp hroot
  have hp := bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp hroot)
  have hg := bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp hhead)
  have he := bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
  have hr := (native_polyBound_unary a b).comp (length_bits.comp hx)
  have hplen := length_bits.comp (natBits.comp hp)
  have hpower := unary_add.comp ((unary_add.comp (hr.prod hplen)).prod (const 1))
  have hflag := binary_two_pow.comp hpower
  have hflagEq := decide_eq' he hflag
  have hpow := native_modularPower.comp (hp.prod (hg.prod he))
  have hcand := ite_decide hflagEq (const 0) hpow
  have hguard := decide_or (binary_lt' he (binary_sub' hp (const 1))) hflagEq
  have hdomain := bitsAppend ((bitsFrame encBits).comp hroot)
    (ComputableTidilyInPolyTime.dropFrame.comp hz)
  have hquery := bitsAppend (const [false,false])
    (bitsAppend ((bitsFrame encBits).comp hdomain) (natBits.comp hcand))
  have hh := ite_decide hguard hquery (const [true,false])
  exact hh.of_enc_eq (fun q => rfl)

lemma packedTermQuery_semantics (R : Word → ℕ) (a b : ℕ) (q : Word) :
    taggedOracle (NaturalGraphLanguage R) (packedTermQuery a b q) ↔
      packedTermPredicate R a b q := by
  unfold packedTermQuery packedTermPredicate
  by_cases h : ofBits (Turing.MultiTapeTM.dropFrame q) <
        packedTermPrime (Turing.MultiTapeTM.unframe q)-1 ∨
      ofBits (Turing.MultiTapeTM.dropFrame q)=packedTermFlag a b (Turing.MultiTapeTM.unframe q)
  · rw [if_pos h]
    simp only [List.append_assoc,List.cons_append,List.nil_append,
      taggedOracle,NaturalGraphLanguage,unframe_frame_append,
      dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
    constructor
    · intro he;exact ⟨h,he⟩
    · intro he;exact he.2
  · rw [if_neg h]
    simp [taggedOracle,h]

lemma AtCHLevel.packed_term_graph {R : Word → ℕ} {j : ℕ}
    (hR : AtCHLevel j (NaturalGraphLanguage R)) (a b : ℕ) :
    AtCHLevel (j+10) (NaturalGraphLanguage (packedTermValue R a b)) := by
  have hp := hR.native_tagged_preimage (packedTermQuery a b)
    (native_packedTermQuery a b).computableInPolyTime
  have hA : AtCHLevel (j+2) (packedTermPredicate R a b) := by
    convert hp using 1
    funext q
    exact propext (packedTermQuery_semantics R a b q).symm
  simpa only [packedTermValue,Nat.add_assoc] using hA.bounded_least_graph (a+3) (b+2)

end APSCounting893.Main
end Component_18

section Component_19
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM
attribute [local irreducible] packedTermPredicate packedTermValue boundedLeastValue Nat.find

lemma prime_modular_power_ne_zero (p g e : ℕ) (hp : p.Prime)
    (hg : 0 < g) (hgp : g < p) : modularPower g e p ≠ 0 := by
  rw [modularPower_eq_pow_mod,max_eq_right hp.two_le]
  intro h
  have hd : p ∣ g^e := Nat.dvd_of_mod_eq_zero h
  exact Nat.not_dvd_of_pos_of_lt hg hgp (hp.dvd_of_dvd_pow hd)

lemma packedTermValue_prime_spec (R : Word → ℕ) (a b : ℕ) (z : Word)
    (hp : (packedTermPrime z).Prime)
    (hg : GeneratorProperty (packedTermPrime z) (packedTermGenerator z))
    (hR : R (packedTermDomain z) < packedTermPrime z) :
    (R (packedTermDomain z)=0 ↔ packedTermValue R a b z=packedTermFlag a b z) ∧
    (R (packedTermDomain z)≠0 →
      packedTermValue R a b z < packedTermPrime z-1 ∧
        modularPower (packedTermGenerator z) (packedTermValue R a b z)
          (packedTermPrime z)=R (packedTermDomain z)) := by
  classical
  have hex : ∃ e : ℕ,e < 2^polyBound (a+3) (b+2) z.length ∧
      packedTermPredicate R a b (Turing.MultiTapeTM.frame z++e.bits) := by
    by_cases hz : R (packedTermDomain z)=0
    · refine ⟨packedTermFlag a b z,packedTermFlag_bound a b z,?_⟩
      rw [packedTermPredicate_code]
      exact ⟨Or.inr rfl,by simp only [packedTermCandidate,hz,ite_true]⟩
    · obtain ⟨e,he,heq⟩ := hg.2.2 (R (packedTermDomain z)) (by omega) hR
      have hef : e≠packedTermFlag a b z := by
        have hh := packedTermPrime_lt_flag a b z
        omega
      refine ⟨e,?_,?_⟩
      · exact (by have h := packedTermPrime_lt_flag a b z;omega :
          e < packedTermFlag a b z).trans (packedTermFlag_bound a b z)
      · rw [packedTermPredicate_code]
        exact ⟨Or.inl he,by simpa only [packedTermCandidate,if_neg hef] using heq.symm⟩
  have hs := boundedLeastValue_witness_mem (packedTermPredicate R a b) (a+3) (b+2) z hex
  have hmem : packedTermPredicate R a b
      (Turing.MultiTapeTM.frame z++(packedTermValue R a b z).bits) := by
    simpa only [packedTermValue] using hs.2
  rw [packedTermPredicate_code] at hmem
  constructor
  · constructor
    · intro hz
      rcases hmem.1 with he | he
      · by_contra hne
        have hpow : modularPower (packedTermGenerator z) (packedTermValue R a b z)
            (packedTermPrime z)=0 := by
          simpa only [packedTermCandidate,if_neg hne,hz] using hmem.2.symm
        exact prime_modular_power_ne_zero _ _ _ hp hg.1 hg.2.1 hpow
      · exact he
    · intro he
      simpa only [packedTermCandidate,if_pos he] using hmem.2
  · intro hz
    have hef : packedTermValue R a b z≠packedTermFlag a b z := by
      intro he
      exact hz (by simpa only [packedTermCandidate,if_pos he] using hmem.2)
    refine ⟨hmem.1.resolve_right hef,?_⟩
    simpa only [packedTermCandidate,if_neg hef] using hmem.2.symm

end APSCounting893.Main
end Component_19

section Component_20
set_option autoImplicit false
namespace APSCounting893.Main

noncomputable def indexedNaturalSumWithWidth (F : Word → ℕ) (width : Word → ℕ) (x : Word) : ℕ :=
  ∑ i : Fin (2^width x),F (Turing.MultiTapeTM.frame x++Cslib.BitString.lowBits (width x) i.val)

end APSCounting893.Main
end Component_20

section Component_21
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def variableSumQuery (rho sigma : Word → ℕ) (z : Word) : Word :=
  let x := Turing.MultiTapeTM.unframe (Turing.MultiTapeTM.unframe z)
  let w := Turing.MultiTapeTM.dropFrame z
  if rho x+sigma x≤w.length ∧ (w.drop (rho x+sigma x)).all (!·)=true then
    [false,false]++Turing.MultiTapeTM.frame (Turing.MultiTapeTM.frame x++w.take (rho x))++
      (w.drop (rho x)).take (sigma x)
  else [true,false]

lemma native_variableSumQuery (rho sigma : Word → ℕ)
    (hrho : ComputableTidilyInPolyTime rho encBits encUnary)
    (hsigma : ComputableTidilyInPolyTime sigma encBits encUnary) :
    ComputableTidilyInPolyTime (variableSumQuery rho sigma) encBits encBits := by
  have hx := ComputableTidilyInPolyTime.unframe.comp ComputableTidilyInPolyTime.unframe
  have hw := ComputableTidilyInPolyTime.dropFrame
  have hr := hrho.comp hx
  have hs := hsigma.comp hx
  have htotal := unary_add.comp (hr.prod hs)
  have hlengthok := unary_le' htotal (length_bits.comp hw)
  have hpad := bitsDropWithInput hw htotal
  have hbitsok := allWithEncoding (encA:=encBool) (encL:=encBits)
    (bool_not.comp (snd encBits encBool)) (id' (encIn:=encBits)) hpad
  have hguard := decide_and hlengthok (decide_eq' hbitsok (const true))
  have hindex := bitsTakeWithInput hw hr
  have hvalue := bitsTakeWithInput (bitsDropWithInput hw hr) hs
  have hterm := bitsAppend ((bitsFrame encBits).comp hx) hindex
  have hquery := bitsAppend (const [false,false]) (bitsAppend ((bitsFrame encBits).comp hterm) hvalue)
  have hh := ite_decide hguard hquery (const [true,false])
  exact hh.of_enc_eq (fun z => rfl)

lemma variableSumQuery_semantics (F : Word → ℕ) (rho sigma : Word → ℕ) (z w : Word) :
    let x := Turing.MultiTapeTM.unframe z
    taggedOracle (NaturalLessLanguage F) (variableSumQuery rho sigma (pairWord z w)) ↔
      rho x+sigma x≤w.length ∧ (w.drop (rho x+sigma x)).all (!·)=true ∧
      ofBits ((w.drop (rho x)).take (sigma x))<F (Turing.MultiTapeTM.frame x++w.take (rho x)) := by
  have he : pairWord z w=Turing.MultiTapeTM.frame z++w := rfl
  dsimp only
  rw [he]
  simp only [variableSumQuery,unframe_frame_append,dropFrame_frame_append]
  split_ifs with h
  · simp [h,taggedOracle,NaturalLessLanguage,unframe_frame_append,dropFrame_frame_append,List.append_assoc]
  · simp only [taggedOracle,Bool.false_eq_true,false_iff]
    rintro ⟨hL,hpad,_⟩
    exact h ⟨hL,hpad⟩

end APSCounting893.Main
end Component_21

section Component_22
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace APSCounting893.Main

def zeroPadWord (k : ℕ) (w : Word) : Word := w++List.replicate k false

lemma zeroPadWord_injective (k : ℕ) : Function.Injective (zeroPadWord k) := by
  intro u v h
  exact List.append_cancel_right h

lemma zero_padded_set_ncard (G : Set Word) (k : ℕ) :
    ((zeroPadWord k) '' G).ncard=G.ncard := (zeroPadWord_injective k).injOn.ncard_image

lemma zero_padded_set_characterization (G : Set Word) (r N : ℕ)
    (hG : G ⊆ {w : Word | w.length=r}) (hN : r≤N) :
    zeroPadWord (N-r) '' G = {w : Word | w.length=N ∧ w.take r ∈ G ∧
      w.drop r=List.replicate (N-r) false} := by
  ext w
  constructor
  · rintro ⟨u,hu,rfl⟩
    have hlen : u.length=r := hG hu
    refine ⟨?_,?_,?_⟩
    · simp only [zeroPadWord,List.length_append,List.length_replicate,hlen];omega
    · unfold zeroPadWord
      have he : (u++List.replicate (N-r) false).take r=u := by simpa only [hlen] using (show (u++List.replicate (N-r) false).take u.length=u from List.take_left)
      rw [he];exact hu
    · unfold zeroPadWord
      simpa only [hlen] using (show (u++List.replicate (N-r) false).drop u.length=List.replicate (N-r) false from List.drop_left)
  · rintro ⟨hlen,hmem,htail⟩
    refine ⟨w.take r,hmem,?_⟩
    unfold zeroPadWord
    rw [←htail,List.take_append_drop]

end APSCounting893.Main
end Component_22

section Component_23
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace APSCounting893.Main
open Turing.MultiTapeTM Cslib.BitString

noncomputable def fixedWordEquivFin (s : ℕ) : {w : Word // w.length=s} ≃ Fin (2^s) where
  toFun:=fun w => ⟨ofBits w.1,by simpa only [←w.2,ofBits] using Nat.foldr_bit_lt w.1⟩
  invFun:=fun i => ⟨lowBits s i.val,length_lowBits _ _⟩
  left_inv:=by
    intro w;apply Subtype.ext
    change lowBits s (ofBits w.1)=w.1
    simpa only [w.2,ofBits_eq_lsbValue] using lowBits_lsbValue w.1
  right_inv:=by
    intro i;apply Fin.ext
    change ofBits (lowBits s i.val)=i.val
    simpa only [ofBits_eq_lsbValue] using lsbValue_lowBits i.isLt

noncomputable def splitFixedWords (r s : ℕ) :
    {w : Word // w.length=r+s} ≃ {u : Word // u.length=r} × {v : Word // v.length=s} where
  toFun:=fun w => (⟨w.1.take r,by simp only [List.length_take,w.2];omega⟩,
    ⟨w.1.drop r,by simp only [List.length_drop,w.2];omega⟩)
  invFun:=fun p => ⟨p.1.1++p.2.1,by simp only [List.length_append,p.1.2,p.2.2]⟩
  left_inv:=by intro w;apply Subtype.ext;exact List.take_append_drop _ _
  right_inv:=by
    intro p
    apply Prod.ext <;> apply Subtype.ext
    · change (p.1.1++p.2.1).take r=p.1.1
      have h : (p.1.1++p.2.1).take p.1.1.length=p.1.1 := List.take_left
      simpa only [p.1.2] using h
    · change (p.1.1++p.2.1).drop r=p.2.1
      have h : (p.1.1++p.2.1).drop p.1.1.length=p.2.1 := List.drop_left
      simpa only [p.1.2] using h

end APSCounting893.Main
end Component_23

section Component_24
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace APSCounting893.Main

lemma weighted_counting_card {ι : Type} [Fintype ι] (B : ℕ) (v : ι → ℕ)
    (hv : ∀ i,v i≤B) :
    Fintype.card {z : ι × Fin B // z.2.val<v z.1}=∑ i,v i := by
  classical
  let e : {z : ι × Fin B // z.2.val<v z.1} ≃ (Σ i,Fin (v i)) :=
    { toFun:=fun z => ⟨z.1.1,⟨z.1.2.val,z.2⟩⟩
      invFun:=fun z => ⟨(z.1,⟨z.2.val,z.2.isLt.trans_le (hv z.1)⟩),z.2.isLt⟩
      left_inv:=by intro z;cases z; rfl
      right_inv:=by intro z;cases z;rfl }
  rw [Fintype.card_congr e,Fintype.card_sigma]
  simp

end APSCounting893.Main
end Component_24

section Component_25
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace APSCounting893.Main
open Turing.MultiTapeTM Cslib.BitString

noncomputable def wordPairFinEquiv (r s : ℕ) :
    {w : Word // w.length=r+s} ≃ Fin (2^r) × Fin (2^s) :=
  (splitFixedWords r s).trans ((fixedWordEquivFin r).prodCongr (fixedWordEquivFin s))

lemma weighted_word_counting (r s : ℕ) (v : Word → ℕ)
    (hv : ∀ w : Word,w.length=r → v w≤2^s) :
    Set.ncard {w : Word | w.length=r+s ∧ ofBits (w.drop r)<v (w.take r)}=
      ∑ i : Fin (2^r),v (lowBits r i.val) := by
  classical
  let code : Fin (2^r) × Fin (2^s) → Word := fun z => lowBits r z.1.val++lowBits s z.2.val
  let S : Set (Fin (2^r) × Fin (2^s)) := {z | z.2.val<v (lowBits r z.1.val)}
  have hinj : Function.Injective code := by
    intro z z' he
    apply (wordPairFinEquiv r s).symm.injective
    apply Subtype.ext
    exact he
  have himage : {w : Word | w.length=r+s ∧ ofBits (w.drop r)<v (w.take r)}=code '' S := by
    ext w
    constructor
    · rintro ⟨hlen,hlt⟩
      let z := wordPairFinEquiv r s ⟨w,hlen⟩
      have hback : code z=w := congrArg Subtype.val ((wordPairFinEquiv r s).symm_apply_apply ⟨w,hlen⟩)
      have ht : (code z).take r=lowBits r z.1.val := by
        have hh : (lowBits r z.1.val++lowBits s z.2.val).take (lowBits r z.1.val).length=lowBits r z.1.val := List.take_left
        simpa only [length_lowBits] using hh
      have hd : (code z).drop r=lowBits s z.2.val := by
        have hh : (lowBits r z.1.val++lowBits s z.2.val).drop (lowBits r z.1.val).length=lowBits s z.2.val := List.drop_left
        simpa only [length_lowBits] using hh
      refine ⟨z,?_,hback⟩
      change z.2.val<v (lowBits r z.1.val)
      rw [←hback,hd,ofBits_eq_lsbValue,lsbValue_lowBits z.2.isLt,ht] at hlt
      exact hlt
    · rintro ⟨z,hz,rfl⟩
      refine ⟨by simp [code],?_⟩
      have ht : (code z).take r=lowBits r z.1.val := by
        have hh : (lowBits r z.1.val++lowBits s z.2.val).take (lowBits r z.1.val).length=lowBits r z.1.val := List.take_left
        simpa only [length_lowBits] using hh
      have hd : (code z).drop r=lowBits s z.2.val := by
        have hh : (lowBits r z.1.val++lowBits s z.2.val).drop (lowBits r z.1.val).length=lowBits s z.2.val := List.drop_left
        simpa only [length_lowBits] using hh
      rw [hd,ofBits_eq_lsbValue,lsbValue_lowBits z.2.isLt,ht]
      exact hz
  rw [himage,hinj.injOn.ncard_image]
  change Nat.card {z : Fin (2^r) × Fin (2^s) // z.2.val<v (lowBits r z.1.val)}=_
  rw [Nat.card_eq_fintype_card]
  exact weighted_counting_card (2^s) (fun i : Fin (2^r) => v (lowBits r i.val))
    (fun i => hv _ (length_lowBits _ _))

end APSCounting893.Main
end Component_25

section Component_26
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace APSCounting893.Main
open Turing.MultiTapeTM Cslib.BitString

lemma all_false_eq_replicate (w : Word) :
    w.all (!·)=true ↔ w=List.replicate w.length false := by
  induction w with
  | nil => simp
  | cons bit w ih => cases bit <;> simp [List.replicate_succ,ih]

lemma smallSumQuery_semantics (F : Word → ℕ) (a b c d : ℕ) (z w : Word) :
    let x := Turing.MultiTapeTM.unframe z
    let r := polyBound a b x.length
    let s := polyBound c d x.length
    taggedOracle (NaturalLessLanguage F) (smallSumQuery a b c d (pairWord z w)) ↔
      r+s≤w.length ∧ (w.drop (r+s)).all (!·)=true ∧
      ofBits ((w.drop r).take s)<F (Turing.MultiTapeTM.frame x++w.take r) := by
  have he : pairWord z w=Turing.MultiTapeTM.frame z++w := rfl
  dsimp only
  rw [he]
  simp only [smallSumQuery,unframe_frame_append,dropFrame_frame_append]
  split_ifs with h
  · simp [h,taggedOracle,NaturalLessLanguage,unframe_frame_append,dropFrame_frame_append,List.append_assoc]
  · simp only [taggedOracle,Bool.false_eq_true,false_iff]
    rintro ⟨hL,hpad,_⟩
    exact h ⟨hL,hpad⟩

lemma smallSum_word_clock (a b c d : ℕ) (z : Word) :
    polyBound a b (Turing.MultiTapeTM.unframe z).length+
      polyBound c d (Turing.MultiTapeTM.unframe z).length+1≤
      polyBound (a+c+2) (max b d+1) z.length := by
  let U := (z.length+1)^(max b d+1)
  have hU : 1≤U := Nat.one_le_pow _ _ (by omega)
  have hlen := length_unframe_add_dropFrame_le z
  have hr : polyBound a b (Turing.MultiTapeTM.unframe z).length≤a*U :=
    Nat.mul_le_mul_left a ((Nat.pow_le_pow_left (by omega) b).trans
      (Nat.pow_le_pow_right (by omega) (by omega : b ≤ max b d+1)))
  have hs : polyBound c d (Turing.MultiTapeTM.unframe z).length≤c*U :=
    Nat.mul_le_mul_left c ((Nat.pow_le_pow_left (by omega) d).trans
      (Nat.pow_le_pow_right (by omega) (by omega : d ≤ max b d+1)))
  change _≤(a+c+2)*U
  nlinarith

end APSCounting893.Main
end Component_26

section Component_27
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace APSCounting893.Main
open Turing.MultiTapeTM Cslib.BitString

lemma weighted_zero_padded_word_count (r s N : ℕ) (v : Word → ℕ)
    (hN : r+s≤N) (hv : ∀ w : Word,w.length=r → v w≤2^s) :
    Set.ncard {w : Word | w.length=N ∧ (w.drop (r+s)).all (!·)=true ∧
      ofBits ((w.drop r).take s)<v (w.take r)}=
        ∑ i : Fin (2^r),v (lowBits r i.val) := by
  classical
  let G : Set Word := {u | u.length=r+s ∧ ofBits (u.drop r)<v (u.take r)}
  have hg : G ⊆ {u : Word | u.length=r+s} := fun _ h => h.1
  have hpref (w : Word) (hlen : w.length=N) :
      w.take (r+s) ∈ G ↔ ofBits ((w.drop r).take s)<v (w.take r) := by
    change ((w.take (r+s)).length=r+s ∧
      ofBits ((w.take (r+s)).drop r)<v ((w.take (r+s)).take r)) ↔ _
    simp only [List.length_take,hlen,Nat.min_eq_left hN,List.drop_take,
      Nat.add_sub_cancel_left,List.take_take,Nat.min_eq_left (show r≤r+s by omega),true_and]
  have he : zeroPadWord (N-(r+s)) '' G={w : Word | w.length=N ∧
      (w.drop (r+s)).all (!·)=true ∧ ofBits ((w.drop r).take s)<v (w.take r)} := by
    rw [zero_padded_set_characterization G (r+s) N hg hN]
    ext w
    by_cases hlen : w.length=N
    · simp only [Set.mem_setOf_eq,hlen,true_and,hpref w hlen,all_false_eq_replicate,List.length_drop,hlen]
      exact and_comm
    · simp only [Set.mem_setOf_eq,hlen,false_and]
  rw [←he,zero_padded_set_ncard]
  exact weighted_word_counting r s v hv

lemma smallSum_count_identity (F : Word → ℕ) (a b c d : ℕ) (z : Word) (N : ℕ)
    (hN : polyBound a b (Turing.MultiTapeTM.unframe z).length+
      polyBound c d (Turing.MultiTapeTM.unframe z).length≤N)
    (hF : ∀ i : Word,i.length=polyBound a b (Turing.MultiTapeTM.unframe z).length →
      F (Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe z)++i)≤
        2^polyBound c d (Turing.MultiTapeTM.unframe z).length) :
    Set.ncard {w : Word | w.length=N ∧
      taggedOracle (NaturalLessLanguage F) (smallSumQuery a b c d (pairWord z w))}=
      indexedNaturalSum F a b (Turing.MultiTapeTM.unframe z) := by
  have he : {w : Word | w.length=N ∧
      taggedOracle (NaturalLessLanguage F) (smallSumQuery a b c d (pairWord z w))}=
      {w : Word | w.length=N ∧
        (w.drop (polyBound a b (Turing.MultiTapeTM.unframe z).length+
          polyBound c d (Turing.MultiTapeTM.unframe z).length)).all (!·)=true ∧
        ofBits ((w.drop (polyBound a b (Turing.MultiTapeTM.unframe z).length)).take
          (polyBound c d (Turing.MultiTapeTM.unframe z).length))<
          F (Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe z)++
            w.take (polyBound a b (Turing.MultiTapeTM.unframe z).length))} := by
    ext w
    simp only [Set.mem_setOf_eq,smallSumQuery_semantics]
    by_cases hlen : w.length=N
    · simp only [hlen,hN,true_and]
    · simp only [hlen,false_and]
  rw [he]
  exact weighted_zero_padded_word_count _ _ N _ hN hF

end APSCounting893.Main
end Component_27

section Component_28
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma variableSum_count_identity (F : Word → ℕ) (rho sigma : Word → ℕ) (z : Word) (N : ℕ)
    (hN : rho (Turing.MultiTapeTM.unframe z)+sigma (Turing.MultiTapeTM.unframe z)≤N)
    (hF : ∀ i : Word,i.length=rho (Turing.MultiTapeTM.unframe z) →
      F (Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe z)++i)≤
        2^sigma (Turing.MultiTapeTM.unframe z)) :
    Set.ncard {w : Word | w.length=N ∧
      taggedOracle (NaturalLessLanguage F) (variableSumQuery rho sigma (pairWord z w))}=
      indexedNaturalSumWithWidth F rho (Turing.MultiTapeTM.unframe z) := by
  have he : {w : Word | w.length=N ∧
      taggedOracle (NaturalLessLanguage F) (variableSumQuery rho sigma (pairWord z w))}=
      {w : Word | w.length=N ∧
        (w.drop (rho (Turing.MultiTapeTM.unframe z)+sigma (Turing.MultiTapeTM.unframe z))).all (!·)=true ∧
        ofBits ((w.drop (rho (Turing.MultiTapeTM.unframe z))).take (sigma (Turing.MultiTapeTM.unframe z)))<
          F (Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe z)++w.take (rho (Turing.MultiTapeTM.unframe z)))} := by
    ext w
    simp only [Set.mem_ofPred_eq,variableSumQuery_semantics]
    by_cases hlen : w.length=N
    · simp only [hlen,hN,true_and]
    · simp only [hlen,false_and]
  rw [he]
  exact weighted_zero_padded_word_count _ _ N _ hN hF

end APSCounting893.Main
end Component_28

section Component_29
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def countThresholdQuery (z : Word) : Word :=
  let x := Turing.MultiTapeTM.unframe z
  let w := Turing.MultiTapeTM.dropFrame z
  if w.headD false then [true,decide (ofBits (Turing.MultiTapeTM.dropFrame x) ≤ ofBits w.tail)]
  else [false,false]++Turing.MultiTapeTM.frame x++w.tail

lemma native_countThresholdQuery : ComputableTidilyInPolyTime countThresholdQuery encBits encBits := by
  have hx := ComputableTidilyInPolyTime.unframe
  have hw := ComputableTidilyInPolyTime.dropFrame
  have ht := bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp hx)
  have hr := bitsToNat.comp (bitsTail.comp hw)
  have hcmp := binary_le' ht hr
  have hyes := bitsCons (const true) (bitsCons hcmp (const []))
  have hno := bitsAppend (const [false,false]) (bitsAppend ((bitsFrame encBits).comp hx) (bitsTail.comp hw))
  have hhead := (headD (encA:=encBool) (encL:=encBits) false).comp hw
  have hh := ComputableTidilyInPolyTime.cond hhead hyes hno
  exact hh.of_enc_eq (fun z => rfl)

end APSCounting893.Main
end Component_29

section Component_30
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace APSCounting893.Main
open Turing.MultiTapeTM

def thresholdPaddedSeeds (G : Set Word) (s t : ℕ) : Set Word :=
  (List.cons false) '' G ∪ (List.cons true) '' {w : Word | w.length=s ∧ t≤ofBits w}

lemma thresholdPaddedSeeds_ncard (G : Set Word) (s t : ℕ)
    (hG : G ⊆ {w : Word | w.length=s}) :
    (thresholdPaddedSeeds G s t).ncard=G.ncard+(2^s-t) := by
  classical
  have hu : Set.Finite {w : Word | w.length=s} := Set.finite_of_ncard_pos (by
    rw [words_fixed_length_ncard];positivity)
  have hg := hu.subset hG
  have hh := hu.subset (show {w : Word | w.length=s ∧ t≤ofBits w} ⊆ {w : Word | w.length=s} from fun _ h => h.1)
  have hd : Disjoint ((List.cons false) '' G)
      ((List.cons true) '' {w : Word | w.length=s ∧ t≤ofBits w}) := by
    apply Set.disjoint_left.mpr
    rintro w ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
    simp at he
  have hi (b : Bool) : Function.Injective (List.cons b : Word → Word) := by
    intro u v he;exact List.cons.inj he |>.2
  rw [thresholdPaddedSeeds,Set.ncard_union_eq hd (hg.image _) (hh.image _),
    (hi false).injOn.ncard_image,(hi true).injOn.ncard_image,words_at_least_threshold_ncard]

lemma thresholdPaddedSeeds_majority (G : Set Word) (s t : ℕ)
    (hG : G ⊆ {w : Word | w.length=s}) :
    2^(s+1)<2*(thresholdPaddedSeeds G s t).ncard ↔ t<G.ncard := by
  rw [thresholdPaddedSeeds_ncard G s t hG,pow_succ]
  have hcard : G.ncard≤2^s := by
    rw [←words_fixed_length_ncard s]
    exact Set.ncard_le_ncard hG (Set.finite_of_ncard_pos (by rw [words_fixed_length_ncard];positivity))
  omega

end APSCounting893.Main
end Component_30

section Component_31
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma countThresholdQuery_semantics (A : Language) (x : Word) (b : Bool) (w : Word) :
    taggedOracle A (countThresholdQuery (pairWord x (b::w))) ↔
      if b then ofBits (Turing.MultiTapeTM.dropFrame x) ≤ ofBits w else A (pairWord x w) := by
  have he : pairWord x (b::w)=Turing.MultiTapeTM.frame x++(b::w) := rfl
  rw [he]
  simp only [countThresholdQuery,unframe_frame_append,dropFrame_frame_append,List.headD_cons,List.tail_cons]
  cases b <;> simp [taggedOracle,pairWord,Turing.MultiTapeTM.frame,List.append_assoc]

lemma countThresholdQuery_seed_set (A : Language) (x : Word) (s : ℕ) :
    {w : Word | w.length=s+1 ∧ taggedOracle A (countThresholdQuery (pairWord x w))}=
      thresholdPaddedSeeds {w : Word | w.length=s ∧ A (pairWord x w)}
        s (ofBits (Turing.MultiTapeTM.dropFrame x)) := by
  ext w
  cases w with
  | nil => simp [thresholdPaddedSeeds]
  | cons b w =>
    simp only [Set.mem_ofPred_eq]
    rw [countThresholdQuery_semantics]
    cases b <;> simp [thresholdPaddedSeeds,List.cons.injEq]

lemma countThresholdQuery_majority_iff (A : Language) (x : Word) (p : ℕ) (hp : 0 < p) :
    (2^p<2*Set.ncard {w : Word | w.length=p ∧ taggedOracle A (countThresholdQuery (pairWord x w))}) ↔
      ofBits (Turing.MultiTapeTM.dropFrame x)<Set.ncard {w : Word | w.length+1=p ∧ A (pairWord x w)} := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [countThresholdQuery_seed_set,thresholdPaddedSeeds_majority _ _ _ (fun _ h => h.1)]
  simp

lemma AtCHLevel.count_threshold {A : Language} {j : ℕ} (hA : AtCHLevel j A)
    (a b : ℕ) (ha : 0 < a) :
    AtCHLevel (j+3) (fun x => ofBits (Turing.MultiTapeTM.dropFrame x)<
      Set.ncard {w : Word | w.length+1=polyBound a b x.length ∧ A (pairWord x w)}) := by
  have hm := hA.native_tagged_majority countThresholdQuery native_countThresholdQuery.computableInPolyTime a b
  have he : (fun x => 2^polyBound a b x.length<2*Set.ncard {w : Word |
      w.length=polyBound a b x.length ∧ taggedOracle A (countThresholdQuery (pairWord x w))})=
      (fun x => ofBits (Turing.MultiTapeTM.dropFrame x)<
        Set.ncard {w : Word | w.length+1=polyBound a b x.length ∧ A (pairWord x w)}) := by
    funext x
    apply propext
    exact countThresholdQuery_majority_iff A x _ (Nat.mul_pos ha (by positivity))
  rw [he] at hm
  exact hm

end APSCounting893.Main
end Component_31

section Component_32
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def graphFromLessQuery (z : Word) : Word :=
  let whole := Turing.MultiTapeTM.unframe z
  let v := ofBits (Turing.MultiTapeTM.dropFrame whole)
  if (Turing.MultiTapeTM.dropFrame z).headD false then [false,true]++whole
  else if v=0 then [true,true]
  else [false,false]++Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe whole)++(v-1).bits

lemma native_graphFromLessQuery : ComputableTidilyInPolyTime graphFromLessQuery encBits encBits := by
  have hwhole := ComputableTidilyInPolyTime.unframe
  have hv := bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp hwhole)
  have hhead := (headD (encA:=encBool) (encL:=encBits) false).comp ComputableTidilyInPolyTime.dropFrame
  have hupper := bitsAppend (const [false,true]) hwhole
  have hlowerWord := bitsAppend ((bitsFrame encBits).comp (ComputableTidilyInPolyTime.unframe.comp hwhole))
    (natBits.comp (binary_sub' hv (const 1)))
  have hlower := ite_decide (decide_eq' hv (const 0)) (const [true,true])
    (bitsAppend (const [false,false]) hlowerWord)
  have hh := hhead.cond hupper hlower
  exact hh.of_enc_eq (fun z => rfl)

lemma graphFromLessQuery_semantics (F : Word → ℕ) (z : Word) (b : Bool) :
    taggedOracle (NaturalLessLanguage F) (graphFromLessQuery (pairWord z [b])) ↔
      if b then ¬ ofBits (Turing.MultiTapeTM.dropFrame z)<F (Turing.MultiTapeTM.unframe z)
      else ofBits (Turing.MultiTapeTM.dropFrame z)=0 ∨
        ofBits (Turing.MultiTapeTM.dropFrame z)-1<F (Turing.MultiTapeTM.unframe z) := by
  have he : pairWord z [b]=Turing.MultiTapeTM.frame z++[b] := rfl
  rw [he]
  simp only [graphFromLessQuery,unframe_frame_append,dropFrame_frame_append,List.headD_cons]
  cases b with
  | true => simp [taggedOracle,NaturalLessLanguage]
  | false =>
    by_cases hv : ofBits (Turing.MultiTapeTM.dropFrame z)=0
    · simp [hv,taggedOracle]
    · have hbits (n : ℕ) : ofBits n.bits=n := Nat.foldr_bit_bits n
      simp [hv,taggedOracle,NaturalLessLanguage,unframe_frame_append,dropFrame_frame_append,
        hbits,List.append_assoc]

lemma forall_one_bit_word (P : Word → Prop) :
    (∀ w : Word,w.length=1 → P w) ↔ P [false] ∧ P [true] := by
  constructor
  · intro h;exact ⟨h [false] rfl,h [true] rfl⟩
  · rintro ⟨hf,ht⟩ w hw
    cases w with
    | nil => simp at hw
    | cons b w =>
      have hnil : w=[] := List.length_eq_zero_iff.mp (by simpa using hw)
      subst w
      cases b <;> assumption

lemma AtCHLevel.graph_from_less {F : Word → ℕ} {j : ℕ}
    (hless : AtCHLevel j (NaturalLessLanguage F)) :
    AtCHLevel (j+3) (NaturalGraphLanguage F) := by
  have hh := hless.native_tagged_forall graphFromLessQuery
    native_graphFromLessQuery.computableInPolyTime 1 0 (by decide)
  have he : (fun z => ∀ w : Word,w.length=polyBound 1 0 z.length →
      taggedOracle (NaturalLessLanguage F) (graphFromLessQuery (pairWord z w)))=NaturalGraphLanguage F := by
    funext z
    apply propext
    simp only [polyBound,pow_zero,mul_one,forall_one_bit_word,graphFromLessQuery_semantics,
      Bool.false_eq_true,ite_false,ite_true]
    change (ofBits (Turing.MultiTapeTM.dropFrame z)=0 ∨
      ofBits (Turing.MultiTapeTM.dropFrame z)-1<F (Turing.MultiTapeTM.unframe z)) ∧
      ¬ ofBits (Turing.MultiTapeTM.dropFrame z)<F (Turing.MultiTapeTM.unframe z) ↔
      F (Turing.MultiTapeTM.unframe z)=ofBits (Turing.MultiTapeTM.dropFrame z)
    omega
  rw [he] at hh
  exact hh

end APSCounting893.Main
end Component_32

section Component_33
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma variable_sum_less_in_ch (F : Word → ℕ) (j a b c d : ℕ)
    (rho sigma : Word → ℕ)
    (hrho : ComputableTidilyInPolyTime rho encBits encUnary)
    (hsigma : ComputableTidilyInPolyTime sigma encBits encUnary)
    (hr : ∀ x,rho x≤polyBound a b x.length) (hs : ∀ x,sigma x≤polyBound c d x.length)
    (hless : AtCHLevel j (NaturalLessLanguage F))
    (hF : ∀ x i : Word,i.length=rho x →
      F (Turing.MultiTapeTM.frame x++i)≤2^sigma x) :
    AtCHLevel (j+5) (NaturalLessLanguage (indexedNaturalSumWithWidth F rho)) := by
  have hpre := hless.native_tagged_preimage (variableSumQuery rho sigma)
    (native_variableSumQuery rho sigma hrho hsigma).computableInPolyTime
  have hcount := hpre.count_threshold (a+c+2) (max b d+1) (by omega)
  have he : (fun z => ofBits (Turing.MultiTapeTM.dropFrame z)<
      Set.ncard {w : Word | w.length+1=polyBound (a+c+2) (max b d+1) z.length ∧
        taggedOracle (NaturalLessLanguage F) (variableSumQuery rho sigma (pairWord z w))})=
      NaturalLessLanguage (indexedNaturalSumWithWidth F rho) := by
    funext z
    apply propext
    let Q := polyBound (a+c+2) (max b d+1) z.length
    have hQ : 0<Q := by dsimp [Q,polyBound];positivity
    have hc := smallSum_word_clock a b c d z
    have hN : rho (Turing.MultiTapeTM.unframe z)+sigma (Turing.MultiTapeTM.unframe z)≤Q-1 := by
      have h1 := hr (Turing.MultiTapeTM.unframe z)
      have h2 := hs (Turing.MultiTapeTM.unframe z)
      dsimp [Q]
      omega
    have hset : {w : Word | w.length+1=Q ∧
        taggedOracle (NaturalLessLanguage F) (variableSumQuery rho sigma (pairWord z w))}=
        {w : Word | w.length=Q-1 ∧
          taggedOracle (NaturalLessLanguage F) (variableSumQuery rho sigma (pairWord z w))} := by
      ext w
      have hl : w.length+1=Q ↔ w.length=Q-1 := by omega
      simp only [Set.mem_ofPred_eq,hl]
    change ofBits (Turing.MultiTapeTM.dropFrame z)<Set.ncard {w : Word |
      w.length+1=Q ∧ taggedOracle (NaturalLessLanguage F) (variableSumQuery rho sigma (pairWord z w))} ↔ _
    rw [hset,variableSum_count_identity F rho sigma z (Q-1) hN (hF _)]
    rfl
  rw [he] at hcount
  simpa only [Nat.add_assoc] using hcount

lemma variable_sum_graph_in_ch (F : Word → ℕ) (j a b c d : ℕ)
    (rho sigma : Word → ℕ)
    (hrho : ComputableTidilyInPolyTime rho encBits encUnary)
    (hsigma : ComputableTidilyInPolyTime sigma encBits encUnary)
    (hr : ∀ x,rho x≤polyBound a b x.length) (hs : ∀ x,sigma x≤polyBound c d x.length)
    (hless : AtCHLevel j (NaturalLessLanguage F))
    (hF : ∀ x i : Word,i.length=rho x →
      F (Turing.MultiTapeTM.frame x++i)≤2^sigma x) :
    AtCHLevel (j+8) (NaturalGraphLanguage (indexedNaturalSumWithWidth F rho)) := by
  simpa only [Nat.add_assoc] using
    (variable_sum_less_in_ch F j a b c d rho sigma hrho hsigma hr hs hless hF).graph_from_less

end APSCounting893.Main
end Component_33

section Component_34
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace APSCounting893.Main
open Turing.MultiTapeTM Cslib.BitString
lemma variable_natural_sum_bits_bound (F : Word → ℕ) (rho sigma : Word → ℕ)
    (a b c d : ℕ) (hr : ∀ x,rho x ≤ polyBound a b x.length)
    (hs : ∀ x,sigma x ≤ polyBound c d x.length)
    (hF : ∀ x i : Word,i.length=rho x →
      F (Turing.MultiTapeTM.frame x++i) ≤ 2^sigma x) (x : Word) :
    (indexedNaturalSumWithWidth F rho x).bits.length ≤
      polyBound (a+c+1) (max b d) x.length := by
  have hsum : indexedNaturalSumWithWidth F rho x ≤ 2^(rho x+sigma x) := by
    unfold indexedNaturalSumWithWidth
    rw [pow_add]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] using
      Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin (2^rho x)) _ =>
        hF x (lowBits (rho x) i.val) (length_lowBits _ _))
  have hbits : (indexedNaturalSumWithWidth F rho x).bits.length ≤ rho x+sigma x+1 := by
    have hh := Nat.size_le_size hsum
    simpa only [Nat.size_eq_bits_len,Nat.size_pow] using hh
  apply hbits.trans
  let U := (x.length+1)^(max b d)
  have hU : 1 ≤ U := Nat.one_le_pow _ _ (by omega)
  have hrx : rho x ≤ a*U := (hr x).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
  have hsx : sigma x ≤ c*U := (hs x).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))
  change rho x+sigma x+1 ≤ (a+c+1)*U
  nlinarith


end APSCounting893.Main
end Component_34

section Component_35
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Cslib.BitString

lemma indexedNaturalSum_bits_bound (F : Word → ℕ) (a b c d : ℕ)
    (hF : ∀ x i : Word,i.length=polyBound a b x.length →
      F (Turing.MultiTapeTM.frame x++i)≤2^polyBound c d x.length) (x : Word) :
    (indexedNaturalSum F a b x).bits.length≤polyBound (a+c+1) (max b d) x.length := by
  let r := polyBound a b x.length
  let s := polyBound c d x.length
  have hsum : indexedNaturalSum F a b x≤2^(r+s) := by
    unfold indexedNaturalSum
    rw [pow_add]
    dsimp only [r,s]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] using
      Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin (2^polyBound a b x.length)) _ =>
        hF x (lowBits (polyBound a b x.length) i.val) (length_lowBits _ _))
  have hbits : (indexedNaturalSum F a b x).bits.length≤r+s+1 := by
    have hh := Nat.size_le_size hsum
    simpa only [Nat.size_eq_bits_len,Nat.size_pow] using hh
  apply hbits.trans
  let U := (x.length+1)^(max b d)
  have hU : 1≤U := Nat.one_le_pow _ _ (by omega)
  have hr : r≤a*U := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hs : s≤c*U := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  change r+s+1≤(a+c+1)*U
  nlinarith

lemma indexed_term_uniform_value_bound (F : Word → ℕ) (a b e f : ℕ)
    (hF : ∀ y,(F y).bits.length≤polyBound e f y.length) (x i : Word)
    (hi : i.length=polyBound a b x.length) :
    F (Turing.MultiTapeTM.frame x++i)<
      2^polyBound (e*(a+4)^f+1) ((b+1)*f) x.length := by
  have hx : 1≤(x.length+1)^(b+1) := Nat.one_le_pow _ _ (by omega)
  have hxl : x.length+1≤(x.length+1)^(b+1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (n:=x.length+1) (by omega) (show 1≤b+1 by omega)
  have hp : polyBound a b x.length≤a*(x.length+1)^(b+1) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ b))
  have hlen : (Turing.MultiTapeTM.frame x++i).length+1≤(a+4)*(x.length+1)^(b+1) := by
    simp only [List.length_append,length_frame,hi]
    nlinarith
  have hbound : polyBound e f (Turing.MultiTapeTM.frame x++i).length≤
      polyBound (e*(a+4)^f+1) ((b+1)*f) x.length := by
    apply (Nat.mul_le_mul_left e (Nat.pow_le_pow_left hlen f)).trans
    simp only [mul_pow,←pow_mul,polyBound]
    nlinarith [Nat.zero_le ((x.length+1)^((b+1)*f))]
  apply Nat.size_le.mp
  simpa only [Nat.size_eq_bits_len] using (hF _).trans hbound

end APSCounting893.Main
end Component_35

section Component_36
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma naturals_equal_iff_bounded_word_bits (a b p : ℕ)
    (ha : a.bits.length ≤ p) (hb : b.bits.length ≤ p) :
    a=b ↔ ∀ w : Word,w.length=p → a.testBit (ofBits w)=b.testBit (ofBits w) := by
  constructor
  · intro h;rw [h];simp
  · intro h
    apply Nat.eq_of_testBit_eq
    intro q
    by_cases hq : q<2^p
    · have hw := h (Cslib.BitString.lowBits p q) (Cslib.BitString.length_lowBits _ _)
      simpa only [ofBits_eq_lsbValue,Cslib.BitString.lsbValue_lowBits hq] using hw
    · have hpq : p≤q := by
        have hpp : p≤2^p := Nat.lt_two_pow_self.le
        omega
      have haa : a<2^q := (Nat.size_le.mp (by simpa only [Nat.size_eq_bits_len] using ha.trans hpq))
      have hbb : b<2^q := (Nat.size_le.mp (by simpa only [Nat.size_eq_bits_len] using hb.trans hpq))
      rw [Nat.testBit_eq_false_of_lt haa,Nat.testBit_eq_false_of_lt hbb]

lemma graph_bit_clock_bounds (F : Word → ℕ) (a b : ℕ)
    (hF : ∀ x,(F x).bits.length≤polyBound a b x.length) (z : Word) :
    (F (Turing.MultiTapeTM.unframe z)).bits.length≤polyBound (a+1) (b+1) z.length ∧
      (ofBits (Turing.MultiTapeTM.dropFrame z)).bits.length≤polyBound (a+1) (b+1) z.length := by
  have hlen := length_unframe_add_dropFrame_le z
  have hword := Nat.foldr_bit_lt (Turing.MultiTapeTM.dropFrame z)
  have hv : (ofBits (Turing.MultiTapeTM.dropFrame z)).bits.length≤(Turing.MultiTapeTM.dropFrame z).length := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr hword
  have hp : z.length+1≤(z.length+1)^(b+1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (n:=z.length+1) (by omega) (show 1≤b+1 by omega)
  have hpow : ((Turing.MultiTapeTM.unframe z).length+1)^b≤(z.length+1)^(b+1) :=
    (Nat.pow_le_pow_left (by omega) b).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ b))
  constructor
  · apply (hF _).trans
    change a*((Turing.MultiTapeTM.unframe z).length+1)^b≤(a+1)*(z.length+1)^(b+1)
    exact Nat.mul_le_mul (Nat.le_succ a) hpow
  · apply hv.trans
    change _≤(a+1)*(z.length+1)^(b+1)
    nlinarith

end APSCounting893.Main
end Component_36

section Component_37
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace APSCounting893.Main
open Turing.MultiTapeTM Cslib.BitString

lemma natural_short_less_in_ch (F : Word → ℕ) (j a b : ℕ)
    (hF : ∀ x,(F x).bits.length≤polyBound a b x.length)
    (hgraph : AtCHLevel j (NaturalGraphLanguage F)) :
    AtCHLevel (j+3) (NaturalLessLanguage F) := by
  have hh := hgraph.native_tagged_exists naturalLessQuery
    native_naturalLessQuery.computableInPolyTime (a+1) (b+1) (by omega)
  have he : (fun z => ∃ w : Word,w.length=polyBound (a+1) (b+1) z.length ∧
      taggedOracle (NaturalGraphLanguage F) (naturalLessQuery (pairWord z w)))=NaturalLessLanguage F := by
    funext z
    apply propext
    change (∃ w : Word,w.length=polyBound (a+1) (b+1) z.length ∧
      taggedOracle (NaturalGraphLanguage F) (naturalLessQuery (pairWord z w))) ↔
      ofBits (Turing.MultiTapeTM.dropFrame z)<F (Turing.MultiTapeTM.unframe z)
    simp only [naturalLessQuery_semantics]
    constructor
    · rintro ⟨w,hlen,hlt,heq⟩
      simpa only [heq] using hlt
    · intro h
      have hb := (graph_bit_clock_bounds F a b hF z).1
      have hp : F (Turing.MultiTapeTM.unframe z)<2^polyBound (a+1) (b+1) z.length :=
        Nat.size_le.mp (by simpa only [Nat.size_eq_bits_len] using hb)
      refine ⟨lowBits _ (F (Turing.MultiTapeTM.unframe z)),length_lowBits _ _,?_,?_⟩
      · simpa only [ofBits_eq_lsbValue,lsbValue_lowBits hp] using h
      · simp only [ofBits_eq_lsbValue,lsbValue_lowBits hp]
  rw [he] at hh
  exact hh

end APSCounting893.Main
end Component_37

section Component_38
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def packedIndexWidth (a b : ℕ) (header : Word) : ℕ :=
  polyBound a b (Turing.MultiTapeTM.unframe (Turing.MultiTapeTM.unframe header)).length

def packedSumValueWidth (a b : ℕ) (header : Word) : ℕ :=
  polyBound ((a+3)*(a+4)^(b+2)+1) ((b+1)*(b+2)) header.length

noncomputable def packedResidueSum (R : Word → ℕ) (a b : ℕ) : Word → ℕ :=
  indexedNaturalSumWithWidth (packedTermValue R a b) (packedIndexWidth a b)

lemma packedIndexWidth_bound (a b : ℕ) (header : Word) :
    packedIndexWidth a b header ≤ polyBound a b header.length := by
  have h1 := length_unframe_add_dropFrame_le header
  have h2 := length_unframe_add_dropFrame_le (Turing.MultiTapeTM.unframe header)
  exact Nat.mul_le_mul_left a (Nat.pow_le_pow_left (by omega) b)

lemma native_packedIndexWidth (a b : ℕ) : ComputableTidilyInPolyTime
    (packedIndexWidth a b) encBits encUnary := by
  exact (native_polyBound_unary a b).comp (length_bits.comp
    (ComputableTidilyInPolyTime.unframe.comp ComputableTidilyInPolyTime.unframe))

lemma native_packedSumValueWidth (a b : ℕ) : ComputableTidilyInPolyTime
    (packedSumValueWidth a b) encBits encUnary :=
  (native_polyBound_unary _ _).comp length_bits

lemma packed_term_sum_value_bound (R : Word → ℕ) (a b : ℕ) (x i : Word)
    (hi : i.length=packedIndexWidth a b x) :
    packedTermValue R a b (Turing.MultiTapeTM.frame x++i) ≤
      2^packedSumValueWidth a b x := by
  have hilen : i.length ≤ polyBound a b x.length :=
    hi.le.trans (packedIndexWidth_bound a b x)
  have hx : 1 ≤ (x.length+1)^(b+1) := Nat.one_le_pow _ _ (by omega)
  have hxl : x.length+1 ≤ (x.length+1)^(b+1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (n:=x.length+1) (by omega)
      (show 1 ≤ b+1 by omega)
  have hp : polyBound a b x.length ≤ a*(x.length+1)^(b+1) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ b))
  have hlen : (Turing.MultiTapeTM.frame x++i).length+1 ≤ (a+4)*(x.length+1)^(b+1) := by
    simp only [List.length_append,length_frame]
    nlinarith
  have hbound : polyBound (a+3) (b+2) (Turing.MultiTapeTM.frame x++i).length ≤
      packedSumValueWidth a b x := by
    apply (Nat.mul_le_mul_left (a+3) (Nat.pow_le_pow_left hlen (b+2))).trans
    simp only [mul_pow,←pow_mul,polyBound,packedSumValueWidth]
    nlinarith [Nat.zero_le ((x.length+1)^((b+1)*(b+2)))]
  have hbits := (packedTermValue_length R a b (Turing.MultiTapeTM.frame x++i)).trans hbound
  exact (Nat.size_le.mp (by simpa only [Nat.size_eq_bits_len] using hbits)).le

lemma AtCHLevel.packed_residue_sum_graph {R : Word → ℕ} {j : ℕ}
    (hR : AtCHLevel j (NaturalGraphLanguage R)) (a b : ℕ) :
    AtCHLevel (j+21) (NaturalGraphLanguage (packedResidueSum R a b)) := by
  have ht := hR.packed_term_graph a b
  have hl := natural_short_less_in_ch (packedTermValue R a b) (j+10) (a+3) (b+2)
    (packedTermValue_length R a b) ht
  have hs := variable_sum_graph_in_ch (packedTermValue R a b) (j+13) a b
    ((a+3)*(a+4)^(b+2)+1) ((b+1)*(b+2)) (packedIndexWidth a b) (packedSumValueWidth a b)
    (native_packedIndexWidth a b) (native_packedSumValueWidth a b)
    (packedIndexWidth_bound a b) (fun _ => Nat.le_refl _) hl
    (packed_term_sum_value_bound R a b)
  simpa only [packedResidueSum,Nat.add_assoc] using hs

lemma packedResidueSum_bits_bound (R : Word → ℕ) (a b : ℕ) (x : Word) :
    (packedResidueSum R a b x).bits.length ≤
      polyBound (a+((a+3)*(a+4)^(b+2)+1)+1)
        (max b ((b+1)*(b+2))) x.length := by
  exact variable_natural_sum_bits_bound (packedTermValue R a b)
    (packedIndexWidth a b) (packedSumValueWidth a b) a b _ _
    (packedIndexWidth_bound a b) (fun _ => Nat.le_refl _)
    (packed_term_sum_value_bound R a b) x

end APSCounting893.Main
end Component_38

section Component_39
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace APSCounting893.Main

lemma prime_field_bounded_discrete_logs (p : ℕ) (hp : p.Prime) :
    ∃ g : ℕ,g<p ∧ ∀ a : ℕ,0<a → a<p → ∃ e : ℕ,e<p-1 ∧ g^e%p=a := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨g,hg⟩ := IsCyclic.exists_monoid_generator (α:=(ZMod p)ˣ)
  refine ⟨(g : ZMod p).val,ZMod.val_lt _,?_⟩
  intro a ha hpa
  have hanz : (a : ZMod p)≠0 := by
    intro h
    have he := congrArg ZMod.val h
    have hh : a=0 := by simpa only [ZMod.val_natCast,ZMod.val_zero,Nat.mod_eq_of_lt hpa] using he
    omega
  obtain ⟨e,he⟩ := hg (Units.mk0 (a : ZMod p) hanz)
  let r := e%orderOf g
  have hgorder : orderOf g=Fintype.card ((ZMod p)ˣ) := by
    rw [←Nat.card_eq_fintype_card]
    apply orderOf_eq_card_of_forall_mem_zpowers
    intro u
    exact mem_powers_iff_mem_zpowers.mp (hg u)
  have horder : orderOf g=p-1 := by
    rw [hgorder]
    simp only [ZMod.card_units_eq_totient,Nat.totient_prime hp]
  refine ⟨r,?_,?_⟩
  · exact (Nat.mod_lt e (by omega : 0<orderOf g)).trans_le (by omega)
  · have hr : g^r=Units.mk0 (a : ZMod p) hanz := by
      rw [show r=e%orderOf g by rfl,pow_mod_orderOf]
      exact he
    have hh : (((g : ZMod p).val^r : ℕ) : ZMod p)=(a : ZMod p) := by
      simpa only [Nat.cast_pow,ZMod.natCast_zmod_val,Units.val_pow_eq_pow_val,Units.val_mk0]
        using congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hr
    have hv := congrArg ZMod.val hh
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt hpa] using hv

end APSCounting893.Main
end Component_39

section Component_40
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace APSCounting893.Main

lemma prime_field_positive_bounded_discrete_logs (p : ℕ) (hp : p.Prime) :
    ∃ g : ℕ,0 < g ∧ g < p ∧
      ∀ a : ℕ,0 < a → a < p → ∃ e : ℕ,e < p-1 ∧ g^e%p=a := by
  by_cases hp2 : p=2
  · subst p
    refine ⟨1,by decide,by decide,?_⟩
    intro a ha hap
    have ha1 : a=1 := by omega
    subst a
    exact ⟨0,by decide,by norm_num⟩
  · obtain ⟨g,hg,hall⟩ := prime_field_bounded_discrete_logs p hp
    have hp3 : 3 ≤ p := by have h2 := hp.two_le;omega
    have hpos : 0 < g := by
      by_contra hn
      have hg0 : g=0 := by omega
      obtain ⟨e,he,hpow⟩ := hall 2 (by decide) (by omega)
      rw [hg0] at hpow
      cases e with
      | zero => simp only [pow_zero,Nat.mod_eq_of_lt (by omega : 1 < p)] at hpow;omega
      | succ e => simp only [zero_pow (Nat.succ_ne_zero e),Nat.zero_mod] at hpow;omega
    exact ⟨g,hpos,hg,hall⟩

end APSCounting893.Main
end Component_40

section Component_41
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
set_option linter.constructorNameAsVariable false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
attribute [local irreducible] generatorVerifier generatorValue boundedLeastValue Nat.find
lemma native_generatorVerifier : ComputableTidilyInPolyTime generatorVerifier encBits encBool := by
  have h1 := ComputableTidilyInPolyTime.unframe
  have hr := ComputableTidilyInPolyTime.unframe.comp h1
  have hp := bitsToNat.comp (ComputableTidilyInPolyTime.unframe.comp hr)
  have hg := bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp hr)
  have ha := bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp h1)
  have he := bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
  have hguard := bool_and' (binary_lt' (const 0) hg) (binary_lt' hg hp)
  have hout := bool_or.comp ((decide_eq' ha (const 0)).prod (binary_le' hp ha))
  have hpow := native_modularPower.comp (hp.prod (hg.prod he))
  have hvalid := bool_and' (binary_lt' he (binary_sub' hp (const 1))) (decide_eq' hpow ha)
  have hh := bool_and' hguard (bool_or.comp (hout.prod hvalid))
  exact hh.of_enc_eq (fun z => by unfold generatorVerifier;rfl)

lemma generatorVerifier_semantics (root v w : Word) :
    generatorVerifier (pairWord (pairWord root v) w)=true ↔
      (0 < ofBits (Turing.MultiTapeTM.dropFrame root) ∧
        ofBits (Turing.MultiTapeTM.dropFrame root) < ofBits (Turing.MultiTapeTM.unframe root)) ∧
      ((ofBits v=0 ∨ ofBits (Turing.MultiTapeTM.unframe root) ≤ ofBits v) ∨
        (ofBits w < ofBits (Turing.MultiTapeTM.unframe root)-1 ∧
          modularPower (ofBits (Turing.MultiTapeTM.dropFrame root)) (ofBits w)
            (ofBits (Turing.MultiTapeTM.unframe root))=ofBits v)) := by
  simp only [generatorVerifier,unframe_pairWord,dropFrame_pairWord,
    Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]

lemma generatorLanguage_code (x : Word) (g : ℕ) :
    generatorLanguage (Turing.MultiTapeTM.frame x++g.bits) ↔ GeneratorProperty (ofBits x) g := by
  simp only [generatorLanguage,unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]

lemma generatorProperty_exists (p : ℕ) (hp : p.Prime) : ∃ g : ℕ,GeneratorProperty p g := by
  obtain ⟨g,hpos,hgp,hg⟩ := prime_field_positive_bounded_discrete_logs p hp
  refine ⟨g,hpos,hgp,?_⟩
  intro a ha hap
  obtain ⟨e,he,hpow⟩ := hg a ha hap
  exact ⟨e,he,by simpa only [modularPower_eq_pow_mod,max_eq_right hp.two_le] using hpow⟩
end APSCounting893.Main
end Component_41

section Component_42
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace APSCounting893.Main
open Turing.MultiTapeTM Cslib.BitString

def readWordField (W i : ℕ) (w : Word) : Word := (w.drop (i*W)).take W
def readNatField (W i : ℕ) (w : Word) : ℕ := ofBits (readWordField W i w)

def encodeFixedNatFields (W : ℕ) (values : List ℕ) : Word := values.flatMap (lowBits W)

lemma encodeFixedNatFields_length (W : ℕ) (values : List ℕ) :
    (encodeFixedNatFields W values).length=values.length*W := by
  induction values with
  | nil => simp [encodeFixedNatFields]
  | cons v vs ih =>
    simp only [encodeFixedNatFields,List.flatMap_cons,List.length_append,length_lowBits,List.length_cons,Nat.add_mul,one_mul] at *
    omega

lemma readWordField_zero (W v : ℕ) (rest : Word) :
    readWordField W 0 (lowBits W v++rest)=lowBits W v := by
  unfold readWordField
  simp only [Nat.zero_mul,List.drop_zero]
  simpa only [length_lowBits] using
    (show (lowBits W v++rest).take (lowBits W v).length=lowBits W v from List.take_left)

lemma readWordField_successor (W v i : ℕ) (rest : Word) :
    readWordField W (i+1) (lowBits W v++rest)=readWordField W i rest := by
  unfold readWordField
  rw [Nat.add_mul,one_mul,Nat.add_comm (i*W),←List.drop_drop]
  have hd : (lowBits W v++rest).drop W=rest := by
    simpa only [length_lowBits] using
      (show (lowBits W v++rest).drop (lowBits W v).length=rest from List.drop_left)
  rw [hd]

lemma readWordField_encode (W : ℕ) (values : List ℕ) (rest : Word) (i : ℕ) (hi : i<values.length) :
    readWordField W i (encodeFixedNatFields W values++rest)=lowBits W values[i] := by
  induction values generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
    cases i with
    | zero => simpa only [encodeFixedNatFields,List.flatMap_cons,List.append_assoc,List.getElem_cons_zero] using
        readWordField_zero W v (encodeFixedNatFields W vs++rest)
    | succ i =>
      simp only [encodeFixedNatFields,List.flatMap_cons,List.append_assoc,List.getElem_cons_succ]
      rw [readWordField_successor]
      exact ih i (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hi)

lemma readNatField_encode (W : ℕ) (values : List ℕ) (rest : Word) (i : ℕ) (hi : i<values.length)
    (hv : values[i]<2^W) :
    readNatField W i (encodeFixedNatFields W values++rest)=values[i] := by
  unfold readNatField
  rw [readWordField_encode W values rest i hi,ofBits_eq_lsbValue,lsbValue_lowBits hv]

lemma readNatField_lt (W i : ℕ) (w : Word) : readNatField W i w<2^W := by
  have hlen : (readWordField W i w).length≤W := by simp [readWordField]
  have hbits := Nat.foldr_bit_lt (readWordField W i w)
  exact hbits.trans_le (Nat.pow_le_pow_right (by decide) hlen)

end APSCounting893.Main
end Component_42

section Component_43
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM

def residueProductRoot (q : Word) : Word :=
  unframe (unframe (unframe (unframe q)))

def residueProductOuter (q : Word) : Word :=
  dropFrame (unframe (unframe (unframe q)))

def residueProductBase (q : Word) : Word :=
  unframe (residueProductRoot q)

def residueProductPrime (q : Word) : ℕ :=
  ofBits (dropFrame (residueProductBase q))

def residueProductWidth (a b : ℕ) (root : Word) : ℕ :=
  let c := a+((a+3)*(a+4)^(b+2)+1)+1
  let d := max b ((b+1)*(b+2))
  polyBound (c*3^d+3) (d+1) root.length

def residueProductGenerator (a b : ℕ) (q : Word) : ℕ :=
  readNatField (residueProductWidth a b (residueProductRoot q)) 0 (residueProductOuter q)

def residueProductSumCandidate (a b : ℕ) (q : Word) : ℕ :=
  readNatField (residueProductWidth a b (residueProductRoot q)) 1 (residueProductOuter q)

def residueProductAWord (q : Word) : Word :=
  dropFrame (unframe (unframe q))

def residueProductEWord (q : Word) : Word := dropFrame (unframe q)

def residueProductHeader (a b : ℕ) (q : Word) : Word :=
  pairWord (residueProductBase q) (residueProductGenerator a b q).bits

def residueProductOutput (a b : ℕ) (q : Word) : ℕ :=
  let root := residueProductRoot q
  let original := unframe (residueProductBase q)
  let p := residueProductPrime q
  let S := residueProductSumCandidate a b q
  let H := 2^(polyBound a b original.length+p.bits.length+1)
  if H ≤ S then 0 else modularPower (residueProductGenerator a b q) S p

def residueProductQuery (a b : ℕ) (q : Word) : Word :=
  let g := residueProductGenerator a b q
  let p := residueProductPrime q
  if 0 < g ∧ g < p ∧
      residueProductOutput a b q=ofBits (dropFrame (residueProductRoot q)) then
    if (dropFrame q).headD false then
      let genRoot := pairWord p.bits g.bits
      if generatorVerifier (pairWord (pairWord genRoot (residueProductAWord q))
          (residueProductEWord q)) then [true,true] else [true,false]
    else [false,false]++frame (residueProductHeader a b q)++
      (residueProductSumCandidate a b q).bits
  else [true,false]

end APSCounting893.Main
end Component_43

section Component_44
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_readWordField {α : Type} {encA : α ↪ Word} {width : α → ℕ} {word : α → Word}
    (hW : ComputableTidilyInPolyTime width encA encUnary)
    (hw : ComputableTidilyInPolyTime word encA encBits) (i : ℕ) :
    ComputableTidilyInPolyTime (fun x => readWordField (width x) i (word x)) encA encBits := by
  exact bitsTakeWithInput (bitsDropWithInput hw (unary_mul.comp ((const i).prod hW))) hW

lemma native_readNatField {α : Type} {encA : α ↪ Word} {width : α → ℕ} {word : α → Word}
    (hW : ComputableTidilyInPolyTime width encA encUnary)
    (hw : ComputableTidilyInPolyTime word encA encBits) (i : ℕ) :
    ComputableTidilyInPolyTime (fun x => readNatField (width x) i (word x)) encA encNat :=
  bitsToNat.comp (native_readWordField hW hw i)

end APSCounting893.Main
end Component_44

section Component_45
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
attribute [local irreducible] residueProductRoot residueProductBase residueProductPrime
  residueProductOuter residueProductWidth residueProductGenerator residueProductSumCandidate
  residueProductAWord residueProductEWord residueProductHeader residueProductOutput modularPower

lemma native_residueProductRoot : ComputableTidilyInPolyTime residueProductRoot encBits encBits := by
  have h1 := ComputableTidilyInPolyTime.unframe
  have h2 := ComputableTidilyInPolyTime.unframe.comp h1
  have h3 := ComputableTidilyInPolyTime.unframe.comp h2
  exact (ComputableTidilyInPolyTime.unframe.comp h3).of_enc_eq
    (fun q => by unfold residueProductRoot;rfl)

lemma native_residueProductBase : ComputableTidilyInPolyTime residueProductBase encBits encBits :=
  (ComputableTidilyInPolyTime.unframe.comp native_residueProductRoot).of_enc_eq
    (fun q => by unfold residueProductBase;rfl)

lemma native_residueProductPrime : ComputableTidilyInPolyTime residueProductPrime encBits encNat :=
  (bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp native_residueProductBase)).of_enc_eq
    (fun q => by unfold residueProductPrime;rfl)

lemma native_residueProductOuter : ComputableTidilyInPolyTime residueProductOuter encBits encBits := by
  have h1 := ComputableTidilyInPolyTime.unframe
  have h2 := ComputableTidilyInPolyTime.unframe.comp h1
  have h3 := ComputableTidilyInPolyTime.unframe.comp h2
  exact (ComputableTidilyInPolyTime.dropFrame.comp h3).of_enc_eq
    (fun q => by unfold residueProductOuter;rfl)

lemma native_residueProductWidth (a b : ℕ) : ComputableTidilyInPolyTime
    (residueProductWidth a b) encBits encUnary := by
  let c := a+((a+3)*(a+4)^(b+2)+1)+1
  let d := max b ((b+1)*(b+2))
  exact ((native_polyBound_unary (c*3^d+3) (d+1)).comp length_bits).of_enc_eq
    (fun q => by unfold residueProductWidth;rfl)

lemma native_residueProductGenerator (a b : ℕ) : ComputableTidilyInPolyTime
    (residueProductGenerator a b) encBits encNat :=
  (native_readNatField ((native_residueProductWidth a b).comp native_residueProductRoot)
    native_residueProductOuter 0).of_enc_eq (fun q => by unfold residueProductGenerator;rfl)

lemma native_residueProductSumCandidate (a b : ℕ) : ComputableTidilyInPolyTime
    (residueProductSumCandidate a b) encBits encNat :=
  (native_readNatField ((native_residueProductWidth a b).comp native_residueProductRoot)
    native_residueProductOuter 1).of_enc_eq (fun q => by unfold residueProductSumCandidate;rfl)

lemma native_residueProductAWord : ComputableTidilyInPolyTime residueProductAWord encBits encBits :=
  (ComputableTidilyInPolyTime.dropFrame.comp
    (ComputableTidilyInPolyTime.unframe.comp ComputableTidilyInPolyTime.unframe)).of_enc_eq
    (fun q => by unfold residueProductAWord;rfl)

lemma native_residueProductEWord : ComputableTidilyInPolyTime residueProductEWord encBits encBits :=
  (ComputableTidilyInPolyTime.dropFrame.comp ComputableTidilyInPolyTime.unframe).of_enc_eq
    (fun q => by unfold residueProductEWord;rfl)

lemma native_residueProductHeader (a b : ℕ) : ComputableTidilyInPolyTime
    (residueProductHeader a b) encBits encBits :=
  (bitsAppend ((bitsFrame encBits).comp native_residueProductBase)
    (natBits.comp (native_residueProductGenerator a b))).of_enc_eq
      (fun q => by unfold residueProductHeader;rfl)

lemma native_residueProductOutput (a b : ℕ) : ComputableTidilyInPolyTime
    (residueProductOutput a b) encBits encNat := by
  have hindex := (native_polyBound_unary a b).comp
    (length_bits.comp (ComputableTidilyInPolyTime.unframe.comp native_residueProductBase))
  have hplen := length_bits.comp (natBits.comp native_residueProductPrime)
  have hflag := binary_two_pow.comp
    (unary_add.comp ((unary_add.comp (hindex.prod hplen)).prod (const 1)))
  have hS := native_residueProductSumCandidate a b
  have hpow := native_modularPower.comp
    (native_residueProductPrime.prod ((native_residueProductGenerator a b).prod hS))
  exact (ite_decide (binary_le' hflag hS) (const 0) hpow).of_enc_eq
    (fun q => by unfold residueProductOutput;rfl)

end APSCounting893.Main
end Component_45

section Component_46
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
attribute [local irreducible] residueProductQuery residueProductRoot residueProductBase residueProductPrime
  residueProductOuter residueProductWidth residueProductGenerator residueProductSumCandidate
  residueProductAWord residueProductEWord residueProductHeader residueProductOutput generatorVerifier modularPower

lemma native_residueProductQuery (a b : ℕ) : ComputableTidilyInPolyTime
    (residueProductQuery a b) encBits encBits := by
  have hp := native_residueProductPrime
  have hg := native_residueProductGenerator a b
  have hS := native_residueProductSumCandidate a b
  have hu := bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp native_residueProductRoot)
  have hguard := decide_and (binary_lt' (const 0) hg)
    (decide_and (binary_lt' hg hp) (decide_eq' (native_residueProductOutput a b) hu))
  have hsumQuery := bitsAppend (const [false,false])
    (bitsAppend ((bitsFrame encBits).comp (native_residueProductHeader a b)) (natBits.comp hS))
  have hgenRoot := bitsAppend ((bitsFrame encBits).comp (natBits.comp hp)) (natBits.comp hg)
  have hgenA := bitsAppend ((bitsFrame encBits).comp hgenRoot) native_residueProductAWord
  have hgenInput := bitsAppend ((bitsFrame encBits).comp hgenA) native_residueProductEWord
  have hgen := native_generatorVerifier.comp hgenInput
  have hgenQuery := hgen.cond (const (encMid:=encBits) [true,true]) (const [true,false])
  have hselector := (headD (encA:=encBool) (encL:=encBits) false).comp
    ComputableTidilyInPolyTime.dropFrame
  have hbody := hselector.cond hgenQuery hsumQuery
  exact (ite_decide hguard hbody (const [true,false])).of_enc_eq
    (fun q => by unfold residueProductQuery;rfl)

end APSCounting893.Main
end Component_46

section Component_47
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM
attribute [local irreducible] residueProductQuery generatorVerifier modularPower

lemma residueProductQuery_matrix (R : Word → ℕ) (a b : ℕ)
    (root outer aw ew : Word) (mode : Bool) :
    let g := readNatField (residueProductWidth a b root) 0 outer
    let S := readNatField (residueProductWidth a b root) 1 outer
    let base := Turing.MultiTapeTM.unframe root
    let p := ofBits (Turing.MultiTapeTM.dropFrame base)
    let H := 2^(polyBound a b (Turing.MultiTapeTM.unframe base).length+p.bits.length+1)
    taggedOracle (NaturalGraphLanguage (packedResidueSum R a b))
      (residueProductQuery a b
        (pairWord (pairWord (pairWord (pairWord root outer) aw) ew) [mode])) ↔
      (0 < g ∧ g < p ∧
        (if H ≤ S then 0 else modularPower g S p)=ofBits (Turing.MultiTapeTM.dropFrame root)) ∧
      (if mode then
        generatorVerifier (pairWord (pairWord (pairWord p.bits g.bits) aw) ew)=true
      else packedResidueSum R a b (pairWord base g.bits)=S) := by
  dsimp only
  simp only [residueProductQuery,residueProductGenerator,residueProductSumCandidate,
    residueProductRoot,residueProductOuter,residueProductBase,residueProductPrime,
    residueProductOutput,residueProductHeader,residueProductAWord,residueProductEWord,
    unframe_pairWord,dropFrame_pairWord,List.headD_cons]
  by_cases h : 0 < readNatField (residueProductWidth a b root) 0 outer ∧
      readNatField (residueProductWidth a b root) 0 outer <
        ofBits (Turing.MultiTapeTM.dropFrame (Turing.MultiTapeTM.unframe root)) ∧
      (if 2^(polyBound a b (Turing.MultiTapeTM.unframe (Turing.MultiTapeTM.unframe root)).length+
          (ofBits (Turing.MultiTapeTM.dropFrame (Turing.MultiTapeTM.unframe root))).bits.length+1) ≤
          readNatField (residueProductWidth a b root) 1 outer
       then 0 else modularPower (readNatField (residueProductWidth a b root) 0 outer)
          (readNatField (residueProductWidth a b root) 1 outer)
          (ofBits (Turing.MultiTapeTM.dropFrame (Turing.MultiTapeTM.unframe root))))=
        ofBits (Turing.MultiTapeTM.dropFrame root)
  · rw [if_pos h]
    cases mode with
    | false =>
      simp only [Bool.false_eq_true,ite_false,List.append_assoc,List.cons_append,List.nil_append,
        taggedOracle,NaturalGraphLanguage,unframe_frame_append,dropFrame_frame_append,
        ofBits,Nat.foldr_bit_bits]
      constructor
      · intro he;exact ⟨h,he⟩
      · intro he;exact he.2
    | true =>
      simp only [ite_true]
      cases hv : generatorVerifier
        (pairWord (pairWord (pairWord
          (ofBits (Turing.MultiTapeTM.dropFrame (Turing.MultiTapeTM.unframe root))).bits
          (readNatField (residueProductWidth a b root) 0 outer).bits) aw) ew) <;>
        simp only [Bool.false_eq_true,ite_false,ite_true,taggedOracle,and_false,and_true,iff_false,true_iff,iff_true]
      exact h
  · rw [if_neg h]
    simp [taggedOracle,h]

end APSCounting893.Main
end Component_47

section Component_48
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma residueProductWidth_pos (a b : ℕ) (root : Word) :
    0 < residueProductWidth a b root := by
  unfold residueProductWidth polyBound
  positivity

lemma residueProductWidth_large (a b : ℕ) (root : Word) :
    root.length+1 ≤ residueProductWidth a b root := by
  let c := a+((a+3)*(a+4)^(b+2)+1)+1
  let d := max b ((b+1)*(b+2))
  have hpow : root.length+1 ≤ (root.length+1)^(d+1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ root.length+1)
      (by omega : 1 ≤ d+1)
  change root.length+1 ≤ (c*3^d+3)*(root.length+1)^(d+1)
  exact hpow.trans (Nat.le_mul_of_pos_left _ (by omega))

lemma residueProductHeader_length (root : Word) (g : ℕ)
    (hg : g < ofBits (Turing.MultiTapeTM.dropFrame (Turing.MultiTapeTM.unframe root))) :
    (pairWord (Turing.MultiTapeTM.unframe root) g.bits).length ≤ 3*root.length+1 := by
  have h1 := length_unframe_add_dropFrame_le root
  have h2 := length_unframe_add_dropFrame_le (Turing.MultiTapeTM.unframe root)
  have hp := word_value_bits_length (Turing.MultiTapeTM.dropFrame (Turing.MultiTapeTM.unframe root))
  have hgb : g.bits.length ≤
      (ofBits (Turing.MultiTapeTM.dropFrame (Turing.MultiTapeTM.unframe root))).bits.length := by
    simpa only [Nat.size_eq_bits_len] using Nat.size_le_size hg.le
  have he : pairWord (Turing.MultiTapeTM.unframe root) g.bits =
      Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe root)++g.bits := rfl
  rw [he]
  simp only [List.length_append,length_frame]
  omega

lemma residueProductSum_bits_bound (R : Word → ℕ) (a b : ℕ) (root : Word) (g : ℕ)
    (hg : g < ofBits (Turing.MultiTapeTM.dropFrame (Turing.MultiTapeTM.unframe root))) :
    (packedResidueSum R a b (pairWord (Turing.MultiTapeTM.unframe root) g.bits)).bits.length ≤
      residueProductWidth a b root := by
  let c := a+((a+3)*(a+4)^(b+2)+1)+1
  let d := max b ((b+1)*(b+2))
  have hs := packedResidueSum_bits_bound R a b (pairWord (Turing.MultiTapeTM.unframe root) g.bits)
  have hh := residueProductHeader_length root g hg
  have hb : (pairWord (Turing.MultiTapeTM.unframe root) g.bits).length+1 ≤ 3*(root.length+1) := by omega
  apply hs.trans
  change c*((pairWord (Turing.MultiTapeTM.unframe root) g.bits).length+1)^d ≤
    (c*3^d+3)*(root.length+1)^(d+1)
  apply (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hb d)).trans
  simp only [mul_pow]
  rw [←Nat.mul_assoc]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (Nat.le_succ d))

lemma residueProduct_prime_bits_bound (root : Word) :
    (ofBits (Turing.MultiTapeTM.dropFrame (Turing.MultiTapeTM.unframe root))).bits.length ≤ root.length := by
  have h1 := length_unframe_add_dropFrame_le root
  have h2 := length_unframe_add_dropFrame_le (Turing.MultiTapeTM.unframe root)
  have hp := word_value_bits_length (Turing.MultiTapeTM.dropFrame (Turing.MultiTapeTM.unframe root))
  omega

end APSCounting893.Main
end Component_48

section Component_49
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM

def residueProductGuard (a b : ℕ) (root : Word) (g S : ℕ) : Prop :=
  let base := Turing.MultiTapeTM.unframe root
  let p := ofBits (Turing.MultiTapeTM.dropFrame base)
  let H := 2^(polyBound a b (Turing.MultiTapeTM.unframe base).length+p.bits.length+1)
  0 < g ∧ g < p ∧ (if H ≤ S then 0 else modularPower g S p)=
    ofBits (Turing.MultiTapeTM.dropFrame root)

def residueProductInnerCertificate (R : Word → ℕ) (a b : ℕ) (root outer : Word) : Prop :=
  ∀ aw : Word,aw.length=residueProductWidth a b (pairWord root outer) →
    ∃ ew : Word,ew.length=residueProductWidth a b (pairWord (pairWord root outer) aw) ∧
      ∀ sw : Word,sw.length=1 →
        taggedOracle (NaturalGraphLanguage (packedResidueSum R a b))
          (residueProductQuery a b (pairWord (pairWord (pairWord (pairWord root outer) aw) ew) sw))

def residueProductCertificateLanguage (R : Word → ℕ) (a b : ℕ) : Language :=
  fun root => ∃ outer : Word,outer.length=2*residueProductWidth a b root ∧
    residueProductInnerCertificate R a b root outer

lemma AtCHLevel.residue_product_certificate {R : Word → ℕ} {j : ℕ}
    (hR : AtCHLevel j (NaturalGraphLanguage R)) (a b : ℕ) :
    AtCHLevel (j+27) (residueProductCertificateLanguage R a b) := by
  let c := a+((a+3)*(a+4)^(b+2)+1)+1
  let d := max b ((b+1)*(b+2))
  let C := c*3^d+3
  let D := d+1
  have hC : 0 < C := by dsimp [C];omega
  have hsum := hR.packed_residue_sum_graph a b
  have hp := hsum.native_tagged_preimage (residueProductQuery a b)
    (native_residueProductQuery a b).computableInPolyTime
  let A : Language := fun q =>
    taggedOracle (NaturalGraphLanguage (packedResidueSum R a b)) (residueProductQuery a b q)
  have hA : AtCHLevel (j+23) A := hp
  have hsel : AtCHLevel (j+24) (fun q => ∀ sw : Word,sw.length=polyBound 1 0 q.length →
      A (pairWord q sw)) :=
    ⟨_,hA,(bounded_quantification_oracle_pp _ 1 0 (by decide)).2⟩
  have he : AtCHLevel (j+25) (fun q => ∃ ew : Word,ew.length=polyBound C D q.length ∧
      ∀ sw : Word,sw.length=polyBound 1 0 (pairWord q ew).length →
        A (pairWord (pairWord q ew) sw)) :=
    ⟨_,hsel,(bounded_quantification_oracle_pp _ C D hC).1⟩
  have ha : AtCHLevel (j+26) (fun q => ∀ aw : Word,aw.length=polyBound C D q.length →
      ∃ ew : Word,ew.length=polyBound C D (pairWord q aw).length ∧
        ∀ sw : Word,sw.length=polyBound 1 0 (pairWord (pairWord q aw) ew).length →
          A (pairWord (pairWord (pairWord q aw) ew) sw)) :=
    ⟨_,he,(bounded_quantification_oracle_pp _ C D hC).2⟩
  have hout : AtCHLevel (j+27) (fun root =>
      ∃ outer : Word,outer.length=polyBound (2*C) D root.length ∧
        ∀ aw : Word,aw.length=polyBound C D (pairWord root outer).length →
          ∃ ew : Word,ew.length=polyBound C D (pairWord (pairWord root outer) aw).length ∧
            ∀ sw : Word,sw.length=polyBound 1 0 (pairWord (pairWord (pairWord root outer) aw) ew).length →
              A (pairWord (pairWord (pairWord (pairWord root outer) aw) ew) sw)) :=
    ⟨_,ha,(bounded_quantification_oracle_pp _ (2*C) D (by omega)).1⟩
  unfold residueProductCertificateLanguage residueProductInnerCertificate
  simpa only [A,residueProductWidth,polyBound,pow_zero,mul_one,Nat.mul_assoc] using hout

end APSCounting893.Main
end Component_49

section Component_50
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Cslib.BitString
attribute [local irreducible] generatorVerifier modularPower

lemma generatorVerifier_prime_words (p g : ℕ) (aw ew : Word) :
    generatorVerifier (pairWord (pairWord (pairWord p.bits g.bits) aw) ew)=true ↔
      (0 < g ∧ g < p) ∧
      ((ofBits aw=0 ∨ p ≤ ofBits aw) ∨
        (ofBits ew < p-1 ∧ modularPower g (ofBits ew) p=ofBits aw)) := by
  simpa only [unframe_pairWord,dropFrame_pairWord,ofBits,Nat.foldr_bit_bits] using
    generatorVerifier_semantics (pairWord p.bits g.bits) aw ew

lemma generatorVerifier_bounded_words (p g u : ℕ) (v : Word → ℕ)
    (hU : p < 2^u) (hV : ∀ aw,p < 2^v aw) :
    (∀ aw : Word,aw.length=u → ∃ ew : Word,ew.length=v aw ∧
      generatorVerifier (pairWord (pairWord (pairWord p.bits g.bits) aw) ew)=true) ↔
      GeneratorProperty p g := by
  constructor
  · intro h
    let aw0 := List.replicate u false
    obtain ⟨ew0,hew0,hcheck0⟩ := h aw0 (by simp [aw0])
    have hs0 := (generatorVerifier_prime_words p g aw0 ew0).mp hcheck0
    refine ⟨hs0.1.1,hs0.1.2,?_⟩
    intro a ha hap
    let aw := lowBits u a
    have hval : ofBits aw=a := by
      simpa only [ofBits_eq_lsbValue] using lsbValue_lowBits (hap.trans hU)
    obtain ⟨ew,hew,hcheck⟩ := h aw (length_lowBits _ _)
    have hs := (generatorVerifier_prime_words p g aw ew).mp hcheck
    rw [hval] at hs
    rcases hs.2 with hbad | hgood
    · rcases hbad with hz | hpa
      · omega
      · exact (Nat.not_le_of_gt hap hpa).elim
    · exact ⟨ofBits ew,hgood⟩
  · rintro ⟨hg0,hgp,hall⟩ aw haw
    by_cases hout : ofBits aw=0 ∨ p ≤ ofBits aw
    · refine ⟨List.replicate (v aw) false,by simp,?_⟩
      exact (generatorVerifier_prime_words p g aw _).mpr ⟨⟨hg0,hgp⟩,Or.inl hout⟩
    · obtain ⟨e,he,hpow⟩ := hall (ofBits aw) (by omega) (by omega)
      have heB : e < 2^v aw := by have hb := hV aw;omega
      let ew := lowBits (v aw) e
      have hw : ofBits ew=e := by simpa only [ofBits_eq_lsbValue] using lsbValue_lowBits heB
      refine ⟨ew,length_lowBits _ _,?_⟩
      apply (generatorVerifier_prime_words p g aw ew).mpr
      rw [hw]
      exact ⟨⟨hg0,hgp⟩,Or.inr ⟨he,hpow⟩⟩

end APSCounting893.Main
end Component_50

section Component_51
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM
attribute [local irreducible] residueProductQuery generatorVerifier modularPower packedResidueSum residueProductWidth residueProductGuard

lemma residueProduct_all_selectors (R : Word → ℕ) (a b : ℕ) (root outer aw ew : Word) :
    (∀ sw : Word,sw.length=1 →
      taggedOracle (NaturalGraphLanguage (packedResidueSum R a b))
        (residueProductQuery a b
          (pairWord (pairWord (pairWord (pairWord root outer) aw) ew) sw))) ↔
    residueProductGuard a b root
      (readNatField (residueProductWidth a b root) 0 outer)
      (readNatField (residueProductWidth a b root) 1 outer) ∧
    packedResidueSum R a b
      (pairWord (Turing.MultiTapeTM.unframe root)
        (readNatField (residueProductWidth a b root) 0 outer).bits)=
      readNatField (residueProductWidth a b root) 1 outer ∧
    generatorVerifier (pairWord (pairWord (pairWord
      (ofBits (Turing.MultiTapeTM.dropFrame (Turing.MultiTapeTM.unframe root))).bits
      (readNatField (residueProductWidth a b root) 0 outer).bits) aw) ew)=true := by
  rw [forall_one_bit_word]
  have hf := residueProductQuery_matrix R a b root outer aw ew false
  have ht := residueProductQuery_matrix R a b root outer aw ew true
  dsimp only at hf ht
  rw [hf,ht]
  simp only [Bool.false_eq_true,ite_false,ite_true,residueProductGuard]
  tauto

lemma root_le_pair_length (x y : Word) : x.length ≤ (pairWord x y).length := by
  have hh := length_unframe_add_dropFrame_le (pairWord x y)
  simp only [unframe_pairWord] at hh
  omega

lemma residueProduct_prime_lt_width (a b : ℕ) (root x : Word)
    (hlen : root.length ≤ x.length) :
    ofBits (Turing.MultiTapeTM.dropFrame (Turing.MultiTapeTM.unframe root)) <
      2^residueProductWidth a b x := by
  have hp := residueProduct_prime_bits_bound root
  have hw := residueProductWidth_large a b x
  apply Nat.size_le.mp
  simpa only [Nat.size_eq_bits_len] using (show
    (ofBits (Turing.MultiTapeTM.dropFrame (Turing.MultiTapeTM.unframe root))).bits.length ≤
      residueProductWidth a b x from by omega)

lemma residueProductInnerCertificate_spec (R : Word → ℕ) (a b : ℕ) (root outer : Word) :
    residueProductInnerCertificate R a b root outer ↔
    residueProductGuard a b root
      (readNatField (residueProductWidth a b root) 0 outer)
      (readNatField (residueProductWidth a b root) 1 outer) ∧
    packedResidueSum R a b (pairWord (Turing.MultiTapeTM.unframe root)
      (readNatField (residueProductWidth a b root) 0 outer).bits)=
        readNatField (residueProductWidth a b root) 1 outer ∧
    GeneratorProperty
      (ofBits (Turing.MultiTapeTM.dropFrame (Turing.MultiTapeTM.unframe root)))
      (readNatField (residueProductWidth a b root) 0 outer) := by
  let p := ofBits (Turing.MultiTapeTM.dropFrame (Turing.MultiTapeTM.unframe root))
  let g := readNatField (residueProductWidth a b root) 0 outer
  let u := residueProductWidth a b (pairWord root outer)
  let v (aw : Word) := residueProductWidth a b (pairWord (pairWord root outer) aw)
  have hU : p < 2^u := residueProduct_prime_lt_width a b root _ (root_le_pair_length root outer)
  have hV : ∀ aw,p < 2^v aw := by
    intro aw
    exact residueProduct_prime_lt_width a b root _
      ((root_le_pair_length root outer).trans (root_le_pair_length (pairWord root outer) aw))
  have hgen := generatorVerifier_bounded_words p g u v hU hV
  constructor
  · intro h
    let aw0 := List.replicate u false
    obtain ⟨ew0,hew0,hsel0⟩ := h aw0 (by simp [aw0,u])
    have hs0 := (residueProduct_all_selectors R a b root outer aw0 ew0).mp hsel0
    refine ⟨hs0.1,hs0.2.1,?_⟩
    apply hgen.mp
    intro aw haw
    obtain ⟨ew,hew,hsel⟩ := h aw haw
    exact ⟨ew,hew,((residueProduct_all_selectors R a b root outer aw ew).mp hsel).2.2⟩
  · rintro ⟨hguard,hs,hg⟩ aw haw
    obtain ⟨ew,hew,hcheck⟩ := hgen.mpr hg aw haw
    exact ⟨ew,hew,(residueProduct_all_selectors R a b root outer aw ew).mpr ⟨hguard,hs,hcheck⟩⟩

end APSCounting893.Main
end Component_51

section Component_52
set_option autoImplicit false
namespace APSCounting893.Main
lemma packed_log_product {ι : Type} [Fintype ι] (r p g : ℕ) (v e : ι → ℕ)
    (hp : 2 ≤ p) (hcard : Fintype.card ι ≤ 2^r)
    (he : ∀ i,(v i=0 ↔ e i=2^(r+p.bits.length+1)) ∧
      (v i≠0 → e i < p-1 ∧ g^(e i)%p=v i)) :
    (∏ i,v i)%p =
      if 2^(r+p.bits.length+1) ≤ ∑ i,e i then 0
      else modularPower g (∑ i,e i) p :=
  packed_discrete_log_product r p g v e hp hcard he
end APSCounting893.Main
end Component_52

section Component_53
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Cslib.BitString
attribute [local irreducible] packedTermValue boundedLeastValue Nat.find

lemma packedTerm_header_prime (header i : Word) :
    packedTermPrime (Turing.MultiTapeTM.frame header++i)=
      ofBits (Turing.MultiTapeTM.dropFrame (Turing.MultiTapeTM.unframe header)) := by
  simp only [packedTermPrime,packedTermRoot,unframe_frame_append]

lemma packedTerm_header_generator (header i : Word) :
    packedTermGenerator (Turing.MultiTapeTM.frame header++i)=
      ofBits (Turing.MultiTapeTM.dropFrame header) := by
  simp only [packedTermGenerator,unframe_frame_append]

lemma packedTerm_header_flag (a b : ℕ) (header i : Word) :
    packedTermFlag a b (Turing.MultiTapeTM.frame header++i)=
      2^(packedIndexWidth a b header+
        (ofBits (Turing.MultiTapeTM.dropFrame (Turing.MultiTapeTM.unframe header))).bits.length+1) := by
  simp only [packedTermFlag,packedTermPower,packedTermRoot,packedTermPrime,
    packedIndexWidth,unframe_frame_append]

lemma packedTerm_header_domain (header i : Word) :
    packedTermDomain (Turing.MultiTapeTM.frame header++i)=
      Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe header)++i := by
  simp only [packedTermDomain,packedTermRoot,unframe_frame_append,dropFrame_frame_append]

lemma packedResidueSum_product_spec (R : Word → ℕ) (a b : ℕ) (header : Word)
    (hp : (ofBits (Turing.MultiTapeTM.dropFrame (Turing.MultiTapeTM.unframe header))).Prime)
    (hg : GeneratorProperty
      (ofBits (Turing.MultiTapeTM.dropFrame (Turing.MultiTapeTM.unframe header)))
      (ofBits (Turing.MultiTapeTM.dropFrame header)))
    (hR : ∀ i : Fin (2^packedIndexWidth a b header),
      R (Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe header)++
        lowBits (packedIndexWidth a b header) i.val) <
          ofBits (Turing.MultiTapeTM.dropFrame (Turing.MultiTapeTM.unframe header))) :
    (∏ i : Fin (2^packedIndexWidth a b header),
      R (Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe header)++
        lowBits (packedIndexWidth a b header) i.val))%
      ofBits (Turing.MultiTapeTM.dropFrame (Turing.MultiTapeTM.unframe header)) =
    if 2^(packedIndexWidth a b header+
        (ofBits (Turing.MultiTapeTM.dropFrame (Turing.MultiTapeTM.unframe header))).bits.length+1)
        ≤ packedResidueSum R a b header then 0
    else modularPower (ofBits (Turing.MultiTapeTM.dropFrame header))
      (packedResidueSum R a b header)
      (ofBits (Turing.MultiTapeTM.dropFrame (Turing.MultiTapeTM.unframe header))) := by
  let p := ofBits (Turing.MultiTapeTM.dropFrame (Turing.MultiTapeTM.unframe header))
  let g := ofBits (Turing.MultiTapeTM.dropFrame header)
  let r := packedIndexWidth a b header
  let v (i : Fin (2^r)) := R (Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe header)++lowBits r i.val)
  let e (i : Fin (2^r)) := packedTermValue R a b (Turing.MultiTapeTM.frame header++lowBits r i.val)
  have he : ∀ i,(v i=0 ↔ e i=2^(r+p.bits.length+1)) ∧
      (v i≠0 → e i < p-1 ∧ g^(e i)%p=v i) := by
    intro i
    have hp' : (packedTermPrime (Turing.MultiTapeTM.frame header++lowBits r i.val)).Prime := by
      simpa only [packedTerm_header_prime] using hp
    have hg' : GeneratorProperty
        (packedTermPrime (Turing.MultiTapeTM.frame header++lowBits r i.val))
        (packedTermGenerator (Turing.MultiTapeTM.frame header++lowBits r i.val)) := by
      simpa only [packedTerm_header_prime,packedTerm_header_generator] using hg
    have hR' : R (packedTermDomain (Turing.MultiTapeTM.frame header++lowBits r i.val)) <
        packedTermPrime (Turing.MultiTapeTM.frame header++lowBits r i.val) := by
      simpa only [packedTerm_header_domain,packedTerm_header_prime] using hR i
    have hs := packedTermValue_prime_spec R a b
      (Turing.MultiTapeTM.frame header++lowBits r i.val) hp' hg' hR'
    simpa only [packedTerm_header_domain,packedTerm_header_prime,packedTerm_header_generator,
      packedTerm_header_flag,modularPower_eq_pow_mod,max_eq_right hp.two_le] using hs
  have hh := packed_log_product r p g v e hp.two_le (by simp) he
  exact hh

end APSCounting893.Main
end Component_53

section Component_54
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Cslib.BitString
attribute [local irreducible] packedResidueSum modularPower

def residueProductFiniteValue (R : Word → ℕ) (base : Word) (r : ℕ) : ℕ :=
  (∏ i : Fin (2^r),R (Turing.MultiTapeTM.frame base++lowBits r i.val))%
    ofBits (Turing.MultiTapeTM.dropFrame base)

def residueProductValue (R : Word → ℕ) (a b : ℕ) (base : Word) : ℕ :=
  residueProductFiniteValue R base (polyBound a b (Turing.MultiTapeTM.unframe base).length)

lemma residueProductValue_from_sum (R : Word → ℕ) (a b : ℕ) (base : Word) (g : ℕ)
    (hp : (ofBits (Turing.MultiTapeTM.dropFrame base)).Prime)
    (hg : GeneratorProperty (ofBits (Turing.MultiTapeTM.dropFrame base)) g)
    (hR : ∀ i : Fin (2^polyBound a b (Turing.MultiTapeTM.unframe base).length),
      R (Turing.MultiTapeTM.frame base++
        lowBits (polyBound a b (Turing.MultiTapeTM.unframe base).length) i.val) <
          ofBits (Turing.MultiTapeTM.dropFrame base)) :
    residueProductValue R a b base =
      if 2^(polyBound a b (Turing.MultiTapeTM.unframe base).length+
          (ofBits (Turing.MultiTapeTM.dropFrame base)).bits.length+1) ≤
          packedResidueSum R a b (pairWord base g.bits) then 0
      else modularPower g (packedResidueSum R a b (pairWord base g.bits))
        (ofBits (Turing.MultiTapeTM.dropFrame base)) := by
  have hp' : (ofBits (Turing.MultiTapeTM.dropFrame
      (Turing.MultiTapeTM.unframe (pairWord base g.bits)))).Prime := by
    simpa only [unframe_pairWord] using hp
  have hg' : GeneratorProperty
      (ofBits (Turing.MultiTapeTM.dropFrame (Turing.MultiTapeTM.unframe (pairWord base g.bits))))
      (ofBits (Turing.MultiTapeTM.dropFrame (pairWord base g.bits))) := by
    simpa only [unframe_pairWord,dropFrame_pairWord,ofBits,Nat.foldr_bit_bits] using hg
  have hr : packedIndexWidth a b (pairWord base g.bits)=
      polyBound a b (Turing.MultiTapeTM.unframe base).length := by
    simp only [packedIndexWidth,unframe_pairWord]
  have hR' : ∀ i : Fin (2^packedIndexWidth a b (pairWord base g.bits)),
      R (Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe (pairWord base g.bits))++
        lowBits (packedIndexWidth a b (pairWord base g.bits)) i.val) <
          ofBits (Turing.MultiTapeTM.dropFrame (Turing.MultiTapeTM.unframe (pairWord base g.bits))) := by
    intro i
    have hi : i.val < 2^polyBound a b (Turing.MultiTapeTM.unframe base).length := by
      simpa only [hr] using i.isLt
    simpa only [hr,unframe_pairWord] using hR ⟨i.val,hi⟩
  have hh := packedResidueSum_product_spec R a b (pairWord base g.bits) hp' hg' hR'
  change residueProductFiniteValue R (Turing.MultiTapeTM.unframe (pairWord base g.bits))
    (packedIndexWidth a b (pairWord base g.bits))=_ at hh
  rw [unframe_pairWord,hr] at hh
  simpa only [residueProductValue,unframe_pairWord,dropFrame_pairWord,
    ofBits,Nat.foldr_bit_bits] using hh

end APSCounting893.Main
end Component_54

section Component_55
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Cslib.BitString
attribute [local irreducible] packedResidueSum modularPower generatorVerifier

lemma residueProductCertificate_prime_correct (R : Word → ℕ) (a b : ℕ) (root : Word)
    (hp : (ofBits (Turing.MultiTapeTM.dropFrame (Turing.MultiTapeTM.unframe root))).Prime)
    (hR : ∀ i : Fin (2^polyBound a b (Turing.MultiTapeTM.unframe (Turing.MultiTapeTM.unframe root)).length),
      R (Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe root)++
        lowBits (polyBound a b (Turing.MultiTapeTM.unframe (Turing.MultiTapeTM.unframe root)).length) i.val) <
          ofBits (Turing.MultiTapeTM.dropFrame (Turing.MultiTapeTM.unframe root))) :
    residueProductCertificateLanguage R a b root ↔
      residueProductValue R a b (Turing.MultiTapeTM.unframe root)=
        ofBits (Turing.MultiTapeTM.dropFrame root) := by
  classical
  let base := Turing.MultiTapeTM.unframe root
  let p := ofBits (Turing.MultiTapeTM.dropFrame base)
  let W := residueProductWidth a b root
  constructor
  · rintro ⟨outer,hlen,hinner⟩
    obtain ⟨hguard,hs,hg⟩ := (residueProductInnerCertificate_spec R a b root outer).mp hinner
    let g := readNatField W 0 outer
    have hv := residueProductValue_from_sum R a b base g hp hg hR
    rw [hs] at hv
    dsimp only [residueProductGuard] at hguard
    exact hv.trans hguard.2.2
  · intro hvalue
    obtain ⟨g,hg⟩ := generatorProperty_exists p hp
    let S := packedResidueSum R a b (pairWord base g.bits)
    have hgfit : g < 2^W :=
      hg.2.1.trans (residueProduct_prime_lt_width a b root root (Nat.le_refl _))
    have hSfit : S < 2^W := by
      apply Nat.size_le.mp
      simpa only [Nat.size_eq_bits_len] using residueProductSum_bits_bound R a b root g hg.2.1
    let outer := encodeFixedNatFields W [g,S]
    have houter : outer.length=2*W := by
      simpa only [outer,encodeFixedNatFields_length,List.length_cons,List.length_nil] using
        (encodeFixedNatFields_length W [g,S])
    have hgread : readNatField W 0 outer=g := by
      have hh := readNatField_encode W [g,S] [] 0 (by simp) hgfit
      change readNatField W 0 (outer++[])=g at hh
      simpa only [List.append_nil] using hh
    have hSread : readNatField W 1 outer=S := by
      have hh := readNatField_encode W [g,S] [] 1 (by simp) hSfit
      change readNatField W 1 (outer++[])=S at hh
      simpa only [List.append_nil] using hh
    refine ⟨outer,houter,?_⟩
    apply (residueProductInnerCertificate_spec R a b root outer).mpr
    change residueProductGuard a b root (readNatField W 0 outer) (readNatField W 1 outer) ∧
      packedResidueSum R a b (pairWord base (readNatField W 0 outer).bits)=
        readNatField W 1 outer ∧ GeneratorProperty p (readNatField W 0 outer)
    rw [hgread,hSread]
    refine ⟨?_,rfl,hg⟩
    have hv := residueProductValue_from_sum R a b base g hp hg hR
    exact ⟨hg.1,hg.2.1,hv.symm.trans hvalue⟩

end APSCounting893.Main
end Component_55

section Component_56
set_option autoImplicit false
namespace APSCounting893.Main
lemma AtCHLevel.indexed_residue_graph {F : Word → ℕ} {j : ℕ}
    (hbits : AtCHLevel j (NaturalBitLanguage F)) (c d : ℕ)
    (hF : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length) :
    AtCHLevel (j+16) (NaturalGraphLanguage (indexedResidue F)) :=
  (implicit_binary_to_residue_graph F j c d hF hbits).1
end APSCounting893.Main
end Component_56

section Component_57
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Cslib.BitString
attribute [local irreducible] packedResidueSum modularPower generatorVerifier



lemma indexedResidue_frame (F : Word → ℕ) (base i : Word) :
    indexedResidue F (Turing.MultiTapeTM.frame base++i)=
      F (Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe base)++i)%
        max 2 (ofBits (Turing.MultiTapeTM.dropFrame base)) := by
  simp only [indexedResidue,indexedResidueSource,indexedResiduePrime,
    unframe_frame_append,dropFrame_frame_append]

lemma implicitPrimeProductValue_eq_residueProduct (F : Word → ℕ) (a b : ℕ)
    (base : Word) (hp : 2 ≤ ofBits (Turing.MultiTapeTM.dropFrame base)) :
    residueProductValue (indexedResidue F) a b base=implicitPrimeProductValue F a b base := by
  unfold residueProductValue residueProductFiniteValue implicitPrimeProductValue
  apply (ZMod.natCast_eq_natCast_iff' _ _ (ofBits (Turing.MultiTapeTM.dropFrame base))).mp
  simp only [Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro i hi
  rw [indexedResidue_frame,max_eq_right hp]
  exact ZMod.natCast_mod _ _

lemma implicit_prime_products_in_ch_proof (F : Word → ℕ) (j a b c d : ℕ)
    (hF : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hbits : AtCHLevel j (NaturalBitLanguage F)) :
    ∃ L : Language,AtCHLevel (j+43) L ∧
      ∀ (base w : Word),(ofBits (Turing.MultiTapeTM.dropFrame base)).Prime →
        (L (Turing.MultiTapeTM.frame base++w) ↔
          implicitPrimeProductValue F a b base=ofBits w) := by
  let R := indexedResidue F
  refine ⟨residueProductCertificateLanguage R a b,?_,?_⟩
  · have hR := hbits.indexed_residue_graph c d hF
    simpa only [Nat.add_assoc] using hR.residue_product_certificate a b
  · intro base w hp
    have hprime : (ofBits (Turing.MultiTapeTM.dropFrame
        (Turing.MultiTapeTM.unframe (Turing.MultiTapeTM.frame base++w)))).Prime := by
      simpa only [unframe_frame_append] using hp
    have hbound : ∀ i : Fin (2^polyBound a b
          (Turing.MultiTapeTM.unframe (Turing.MultiTapeTM.unframe (Turing.MultiTapeTM.frame base++w))).length),
        R (Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe (Turing.MultiTapeTM.frame base++w))++
          lowBits (polyBound a b
            (Turing.MultiTapeTM.unframe (Turing.MultiTapeTM.unframe (Turing.MultiTapeTM.frame base++w))).length) i.val) <
            ofBits (Turing.MultiTapeTM.dropFrame (Turing.MultiTapeTM.unframe (Turing.MultiTapeTM.frame base++w))) := by
      intro i
      simp only [unframe_frame_append,R,indexedResidue_frame,max_eq_right hp.two_le]
      exact Nat.mod_lt _ hp.pos
    have hc := residueProductCertificate_prime_correct R a b
      (Turing.MultiTapeTM.frame base++w) hprime hbound
    simpa only [R,unframe_frame_append,dropFrame_frame_append,
      implicitPrimeProductValue_eq_residueProduct F a b base hp.two_le] using hc

end APSCounting893.Main
end Component_57

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution
    (F : Word → ℕ) (j a b c d : ℕ)
    (hF : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hbits : AtCHLevel j (NaturalBitLanguage F)) :
    ∃ L : Language,AtCHLevel (j+43) L ∧
      ∀ (base w : Word),(ofBits (Turing.MultiTapeTM.dropFrame base)).Prime →
        (L (Turing.MultiTapeTM.frame base++w) ↔
          implicitPrimeProductValue F a b base=ofBits w) := by
  exact implicit_prime_products_in_ch_proof F j a b c d hF hbits
