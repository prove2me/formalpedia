-- Prove2me | solution 1 for APSCounting893.Main.prime_basis_from_short_graph
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:06:33.628548+00:00
-- url     : https://prove2.me/submissions/03e382e7-0f8a-4e6a-a03a-0a5e0e38819d

import Definitions.hex_e3.hex_5f.Def_APSCounting893_Main_AuxiliaryPrimeBlocks
import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
import Definitions.hex_cd.hex_10.Def_APSCounting893_Main_CRTPrimeProducts
import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_18.hex_3f.Def_APSCounting893_Main_ImplicitCountingArithmetic
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_d3.hex_cf.Def_APSCounting893_Main_TaggedPrimeFactors
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Definitions.hex_3a.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Frame_Basic
import Definitions.hex_fe.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Length
import Definitions.hex_49.hex_b4.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Words
import Mathlib.Data.Nat.GCD.BigOperators
import Theorems.hex_63.hex_9f.Thm_APSCounting893_Main_bounded_majority_oracle_pp
import Theorems.hex_9e.hex_89.Thm_APSCounting893_Main_bounded_quantification_oracle_pp
import Theorems.hex_02.hex_a0.Thm_APSCounting893_Main_native_polynomial_oracle_preimage
import Theorems.hex_a6.hex_21.Thm_APSCounting893_Main_native_polynomial_simulation
import Theorems.hex_73.hex_0f.Thm_APSCounting893_Main_polynomial_odd_prime_supply
import Theorems.hex_8e.hex_b8.Thm_APSCounting893_Main_shared_prime_count_oracle
import Theorems.hex_91.hex_53.Thm_APSCounting893_Main_short_oracle_extension
import Theorems.hex_3e.hex_ff.Thm_APSCounting893_Main_stack_program_polynomial_simulation
import Theorems.hex_9f.hex_df.Thm_APSCounting893_Main_tagged_prime_product_oracle
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

def fastUnaryPrefix (w : Word) : Option (ℕ × Word):=
  let n:=w.idxOf false
  if n<w.length then some (n,w.drop (n+1)) else none

lemma fastUnaryPrefix_eq_readUnary (w : Word) : fastUnaryPrefix w=readUnary w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | false => simp [fastUnaryPrefix,readUnary]
    | true =>
      unfold fastUnaryPrefix at ih ⊢
      simp only [List.idxOf_cons_ne w (show (true:Bool)≠false by decide),List.length_cons]
      rw [readUnary,←ih]
      by_cases h : w.idxOf false<w.length
      · simp [h,List.drop_succ_cons]
      · simp [h,List.drop_succ_cons]

lemma native_fastUnaryPrefix :
    Turing.MultiTapeTM.ComputableTidilyInPolyTime fastUnaryPrefix Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encOption (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)) := by
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hlist := bitsToList
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hidx : ComputableTidilyInPolyTime (fun w : Word=>w.idxOf false) encBits encUnary :=
    (idxOf encBool).comp (hlist.prod (const false))
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hlen : ComputableTidilyInPolyTime (fun w : Word=>w.length) encBits encUnary:=length_bits
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hnext := unary_add.comp (hidx.prod (const 1))
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hrest := bitsDropWithInput (id' (encIn:=encBits)) hnext
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hguard := binary_lt' (unary_to_binary.comp hidx) (unary_to_binary.comp hlen)
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hsome := (optionSome (encPair encUnary encBits)).comp (hidx.prod hrest)
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  exact hguard.ite_decide hsome (const none)

end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma apsCanonicalBits_append_singleton (w : Word) (b : Bool) : canonicalBits (w++[b])=b := by
  induction w with
  | nil => rfl
  | cons a w ih => cases w with
    | nil => rfl
    | cons c w => exact ih

lemma apsCanonicalBits_reverse_getD (w : Word) : canonicalBits w=w.reverse.getD 0 true := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih => simp [apsCanonicalBits_append_singleton]

lemma native_apsCanonicalBits : ComputableTidilyInPolyTime canonicalBits encBits encBool := by
  have hh:=bitsGetDWithInput bitsReverse (const 0) true
  apply hh.of_enc_eq
  intro w
  rw [apsCanonicalBits_reverse_getD]


def fastBinaryPayload (p : ℕ × Word) : Option (ℕ × Word):=
  if p.1≤p.2.length then
    if canonicalBits (p.2.take p.1) then some (ofBits (p.2.take p.1),p.2.drop p.1) else none
  else none

lemma native_fastBinaryPayload : ComputableTidilyInPolyTime fastBinaryPayload
    (encPair encUnary encBits) (encOption (encPair encNat encBits)) := by
  have hn:=fst encUnary encBits
  have hw:=snd encUnary encBits
  have hlength:=length_bits.comp hw
  have hguard:=binary_le' (unary_to_binary.comp hn) (unary_to_binary.comp hlength)
  have htake:=bitsTakeWithInput hw hn
  have hdrop:=bitsDropWithInput hw hn
  have hvalue:=bitsToNat.comp htake
  have hcanon:=native_apsCanonicalBits.comp htake
  have hsome:=(optionSome (encPair encNat encBits)).comp (hvalue.prod hdrop)
  have hinner:=hcanon.cond hsome (const none)
  exact hguard.ite_decide hinner (const none)

lemma fastBinaryPayload_eq (p : ℕ × Word) : fastBinaryPayload p=
    if p.1≤p.2.length then
      if canonicalBits (p.2.take p.1) then some (bitsValue (p.2.take p.1),p.2.drop p.1) else none
    else none := rfl

end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decodeNat : ComputableTidilyInPolyTime decodeNat encBits
    (encOption (encPair encNat encBits)) := by
  have hbody:=native_fastBinaryPayload.comp (snd encBits (encPair encUnary encBits))
  have hh:=optionElimWithInput (body:=fun (_ : Word) (p : ℕ × Word)=>fastBinaryPayload p)
    native_fastUnaryPrefix (const (none : Option (ℕ × Word))) hbody
  apply hh.of_enc_eq
  intro w
  rw [fastUnaryPrefix_eq_readUnary]
  unfold decodeNat
  cases hp : readUnary w with
  | none => rfl
  | some p =>
    simp only [Option.elim_some,fastBinaryPayload_eq]
    rfl

end APSCounting893.Main
end Component_2

section Component_3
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
end Component_3

section Component_4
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
end Component_4

section Component_5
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
end Component_5

section Component_6
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def parseNaturalBitQuery (z : Word) : Option (Word × ℕ) :=
  (decodeNat (Turing.MultiTapeTM.dropFrame z)).bind fun qr =>
    if qr.2=[] ∧ z=Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe z)++Turing.MultiTapeTM.dropFrame z
      then some (Turing.MultiTapeTM.unframe z,qr.1) else none

lemma native_parseNaturalBitQuery : ComputableTidilyInPolyTime parseNaturalBitQuery encBits
    (encOption (encPair encBits encNat)) := by
  have hdecode := native_decodeNat.comp ComputableTidilyInPolyTime.dropFrame
  have hs := fst encBits (encPair encNat encBits)
  have hqr := snd encBits (encPair encNat encBits)
  have htail := decide_eq' hqr.snd' (const [])
  have hcode := bitsAppend ((bitsFrame encBits).comp (ComputableTidilyInPolyTime.unframe.comp hs))
    (ComputableTidilyInPolyTime.dropFrame.comp hs)
  have hguard := decide_and htail (decide_eq' hs hcode)
  have hresult := (optionSome (encPair encBits encNat)).comp
    ((ComputableTidilyInPolyTime.unframe.comp hs).prod hqr.fst')
  have hbody := ite_decide hguard hresult (const (none : Option (Word × ℕ)))
  have hh := optionElimWithInput
    (body:=fun (z : Word) (qr : ℕ × Word) =>
      if qr.2=[] ∧ z=Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe z)++Turing.MultiTapeTM.dropFrame z
        then some (Turing.MultiTapeTM.unframe z,qr.1) else none)
    hdecode (const (none : Option (Word × ℕ))) hbody
  apply hh.of_enc_eq
  intro z
  unfold parseNaturalBitQuery
  dsimp only [Function.comp_apply]
  cases decodeNat (Turing.MultiTapeTM.dropFrame z) <;> rfl

lemma parseNaturalBitQuery_code (x : Word) (q : ℕ) :
    parseNaturalBitQuery (naturalBitQuery x q)=some (x,q) := by
  simp only [parseNaturalBitQuery,naturalBitQuery,unframe_frame_append,dropFrame_frame_append]
  have hd : decodeNat (encodeNat q)=some (q,[]) := by simpa only [List.append_nil] using decodeNat_code q []
  rw [hd]
  simp

lemma parseNaturalBitQuery_inverse (z x : Word) (q : ℕ)
    (hp : parseNaturalBitQuery z=some (x,q)) : z=naturalBitQuery x q := by
  unfold parseNaturalBitQuery at hp
  cases hd : decodeNat (Turing.MultiTapeTM.dropFrame z) with
  | none => simp only [hd,Option.bind_none] at hp;cases hp
  | some qr =>
    simp only [hd,Option.bind_some] at hp
    by_cases h : qr.2=[] ∧ z=Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe z)++Turing.MultiTapeTM.dropFrame z
    · rw [if_pos h] at hp
      have heq : (Turing.MultiTapeTM.unframe z,qr.1)=(x,q) := Option.some.inj hp
      have hx : Turing.MultiTapeTM.unframe z=x := congrArg Prod.fst heq
      have hq : qr.1=q := congrArg Prod.snd heq
      have ht := decodeNat_inverse _ _ _ hd
      rw [h.1,List.append_nil] at ht
      unfold naturalBitQuery
      calc
        z=Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe z)++Turing.MultiTapeTM.dropFrame z := h.2
        _=Turing.MultiTapeTM.frame x++encodeNat q := by rw [hx,ht,hq]
    · rw [if_neg h] at hp
      cases hp


end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_binary_bit_read : ComputableTidilyInPolyTime
    (fun x : ℕ × ℕ => x.1.testBit x.2) (encPair encNat encNat) encBool := by
  have hs := Turing.MultiTapeTM.ComputableInPolyTime.binary_shiftRight.tidy
  have hm := binary_mod' hs (const 2)
  have hh := decide_eq' hm (const 1)
  apply hh.of_enc_eq
  intro x
  simp only [Nat.testBit_eq_decide_div_mod_eq,Nat.shiftRight_eq_div_pow,Function.comp_apply]

end APSCounting893.Main
end Component_7

section Component_8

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
end Component_8

section Component_9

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
end Component_9

section Component_10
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
end Component_10

section Component_11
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
end Component_11

section Component_12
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
end Component_12

section Component_13
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_graph_encodeNat : ComputableTidilyInPolyTime encodeNat encNat encBits := by
  have hbits := natBits
  have hprefix := (bitsReplicate true).comp (length_bits.comp hbits)
  have hh := bitsAppend hprefix (bitsAppend (const [false]) hbits)
  apply hh.of_enc_eq
  intro n
  simp [encodeNat,Function.comp_def,List.append_assoc]

def naturalGraphQuery (z : Word) : Word :=
  let whole := Turing.MultiTapeTM.unframe z
  let x := Turing.MultiTapeTM.unframe whole
  let v := ofBits (Turing.MultiTapeTM.dropFrame whole)
  let q := ofBits (Turing.MultiTapeTM.dropFrame z)
  [false,!(v.testBit q)]++naturalBitQuery x q

lemma native_naturalGraphQuery : ComputableTidilyInPolyTime naturalGraphQuery encBits encBits := by
  have hwhole := ComputableTidilyInPolyTime.unframe
  have hx := ComputableTidilyInPolyTime.unframe.comp hwhole
  have hv := bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp hwhole)
  have hq := bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
  have hb := native_binary_bit_read.comp (hv.prod hq)
  have hmode := bool_not.comp hb
  have hquery := bitsAppend ((bitsFrame encBits).comp hx) (native_graph_encodeNat.comp hq)
  have hh := bitsCons (const false) (bitsCons hmode hquery)
  exact hh.of_enc_eq (fun z => rfl)

lemma naturalGraphQuery_semantics (F : Word → ℕ) (z w : Word) :
    taggedOracle (NaturalBitLanguage F) (naturalGraphQuery (pairWord z w)) ↔
      (F (Turing.MultiTapeTM.unframe z)).testBit (ofBits w)=
        (ofBits (Turing.MultiTapeTM.dropFrame z)).testBit (ofBits w) := by
  have he : pairWord z w=Turing.MultiTapeTM.frame z++w := rfl
  rw [he]
  simp only [naturalGraphQuery,unframe_frame_append,dropFrame_frame_append]
  cases hf : (F (Turing.MultiTapeTM.unframe z)).testBit (ofBits w) <;>
    cases hv : (ofBits (Turing.MultiTapeTM.dropFrame z)).testBit (ofBits w) <;>
    simp [taggedOracle,naturalBitQuery_correct,hf,hv]

end APSCounting893.Main
end Component_13

section Component_14
set_option autoImplicit false
namespace APSCounting893.Main
lemma unframe_pairWord (x y : Word) : Turing.MultiTapeTM.unframe (pairWord x y)=x :=
  Turing.MultiTapeTM.unframe_frame_append x y
lemma dropFrame_pairWord (x y : Word) : Turing.MultiTapeTM.dropFrame (pairWord x y)=y :=
  Turing.MultiTapeTM.dropFrame_frame_append x y
end APSCounting893.Main
end Component_14

section Component_15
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
end Component_15

section Component_16
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime Cslib.BitString

def shortGraphBitBody (z : Word × (Word × ℕ)) : Word :=
  let v := ofBits z.1
  if v.testBit z.2.2 then [false,false]++Turing.MultiTapeTM.frame z.2.1++v.bits
  else [true,false]

def shortGraphBitQuery (z : Word) : Word :=
  (parseNaturalBitQuery (Turing.MultiTapeTM.unframe z)).elim [true,false] fun u =>
    shortGraphBitBody (Turing.MultiTapeTM.dropFrame z,u)

attribute [local irreducible] shortGraphBitBody shortGraphBitQuery

lemma native_shortGraphBitBody : ComputableTidilyInPolyTime shortGraphBitBody
    (encPair encBits (encPair encBits encNat)) encBits := by
  have hi := id' (encIn:=encPair encBits (encPair encBits encNat))
  have hv := bitsToNat.comp hi.fst'
  have hk := hi.snd'.snd'
  have hx := hi.snd'.fst'
  have hq := bitsAppend (const [false,false])
    (bitsAppend ((bitsFrame encBits).comp hx) (natBits.comp hv))
  exact ((native_binary_bit_read.comp (hv.prod hk)).cond hq (const [true,false])).of_enc_eq
    (fun z => by unfold shortGraphBitBody;rfl)

lemma native_shortGraphBitQuery : ComputableTidilyInPolyTime shortGraphBitQuery encBits encBits := by
  have hp := native_parseNaturalBitQuery.comp ComputableTidilyInPolyTime.unframe
  let encU := encPair encBits encNat
  have hi := id' (encIn:=encPair encBits encU)
  have hw := ComputableTidilyInPolyTime.dropFrame.comp hi.fst'
  have hb := native_shortGraphBitBody.comp (hw.prod hi.snd')
  exact (optionElimWithInput
    (body:=fun (z : Word) (u : Word × ℕ) => shortGraphBitBody (Turing.MultiTapeTM.dropFrame z,u))
    hp (const [true,false]) hb).of_enc_eq (fun z => by unfold shortGraphBitQuery;rfl)

lemma shortGraphBitQuery_code (F : Word → ℕ) (root w : Word) :
    taggedOracle (NaturalGraphLanguage F) (shortGraphBitQuery (pairWord root w)) ↔
      ∃ x k,parseNaturalBitQuery root=some (x,k) ∧
        (ofBits w).testBit k=true ∧ F x=ofBits w := by
  unfold shortGraphBitQuery
  simp only [unframe_pairWord,dropFrame_pairWord]
  cases hp : parseNaturalBitQuery root with
  | none =>
    simp only [Option.elim_none,taggedOracle,Bool.false_eq_true,false_iff]
    rintro ⟨x,k,hx,hb,hv⟩
    cases hx
  | some u =>
    simp only [Option.elim_some]
    unfold shortGraphBitBody
    dsimp only
    by_cases hb : (ofBits w).testBit u.2=true
    · rw [if_pos hb]
      simp only [List.append_assoc,List.cons_append,List.nil_append,taggedOracle,
        NaturalGraphLanguage,unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
      constructor
      · intro he
        exact ⟨u.1,u.2,rfl,hb,he⟩
      · rintro ⟨x,k,he,hb,hv⟩
        cases he
        exact hv
    · rw [if_neg hb]
      simp only [taggedOracle,Bool.false_eq_true,false_iff]
      rintro ⟨x,k,he,hbit,hv⟩
      cases he
      exact hb hbit

lemma AtCHLevel.short_graph_bits {F : Word → ℕ} {j : ℕ}
    (hG : AtCHLevel j (NaturalGraphLanguage F)) (c d : ℕ)
    (hF : ∀ x,(F x).bits.length ≤ polyBound c d x.length) :
    AtCHLevel (j+3) (NaturalBitLanguage F) := by
  have hh := hG.native_tagged_exists shortGraphBitQuery native_shortGraphBitQuery.computableInPolyTime
    (c+1) (d+1) (by omega)
  convert hh using 1
  funext root
  apply propext
  simp only [shortGraphBitQuery_code]
  constructor
  · rintro ⟨x,k,he,hbit⟩
    have hp := parseNaturalBitQuery_code x k
    rw [←he] at hp
    have hb := (hF x)
    have hlen : x.length ≤ root.length := by
      rw [he]
      simp only [naturalBitQuery,List.length_append,length_frame]
      omega
    have hclock : (F x).bits.length ≤ polyBound (c+1) (d+1) root.length := by
      apply hb.trans
      exact Nat.mul_le_mul (Nat.le_succ _) ((Nat.pow_le_pow_left (by omega) d).trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ d)))
    have hv : F x < 2^polyBound (c+1) (d+1) root.length :=
      Nat.size_le.mp (by simpa only [Nat.size_eq_bits_len] using hclock)
    refine ⟨lowBits _ (F x),length_lowBits _ _,x,k,hp,?_,?_⟩
    · simpa only [ofBits_eq_lsbValue,lsbValue_lowBits hv] using hbit
    · simp only [ofBits_eq_lsbValue,lsbValue_lowBits hv]
  · rintro ⟨w,hw,x,k,hp,hbit,hv⟩
    refine ⟨x,k,parseNaturalBitQuery_inverse root x k hp,?_⟩
    simpa only [hv] using hbit

end APSCounting893.Main
end Component_16

section Component_17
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
end Component_17

section Component_18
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
end Component_18

section Component_19
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime Cslib.BitString

def primeWordVerifier (q : Word) : Bool :=
  let p := ofBits (Turing.MultiTapeTM.unframe q)
  let d := ofBits (Turing.MultiTapeTM.dropFrame q)
  decide (2 ≤ p) && ((decide (d < 2) || decide (p ≤ d)) || decide (p%d≠0))

def primeWordLanguage (q : Word) : Prop := (ofBits q).Prime
attribute [local irreducible] primeWordVerifier

lemma native_primeWordVerifier : ComputableTidilyInPolyTime primeWordVerifier encBits encBool := by
  have hp := bitsToNat.comp ComputableTidilyInPolyTime.unframe
  have hd := bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
  have hmod := binary_mod' hp hd
  have hnonzero := bool_not.comp (decide_eq' hmod (const 0))
  have hout := bool_or.comp ((binary_lt' hd (const 2)).prod (binary_le' hp hd))
  have hh := bool_and' (binary_le' (const 2) hp) (bool_or.comp (hout.prod hnonzero))
  apply hh.of_enc_eq
  intro q
  unfold primeWordVerifier
  simp only [decide_not]
  rfl

lemma primeWordVerifier_code (x d : Word) :
    primeWordVerifier (pairWord x d)=true ↔
      2 ≤ ofBits x ∧ ((ofBits d < 2 ∨ ofBits x ≤ ofBits d) ∨ ofBits x%ofBits d≠0) := by
  simp only [primeWordVerifier,unframe_pairWord,dropFrame_pairWord,
    Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]

lemma primeWordLanguage_quantified (x : Word) :
    primeWordLanguage x ↔
      ∀ d : Word,d.length=x.length+1 → primeWordVerifier (pairWord x d)=true := by
  constructor
  · intro hp d hd
    have hp' : (ofBits x).Prime := hp
    apply (primeWordVerifier_code x d).mpr
    refine ⟨hp'.two_le,?_⟩
    by_cases hout : ofBits d < 2 ∨ ofBits x ≤ ofBits d
    · exact Or.inl hout
    · right
      intro hz
      have hdvd : ofBits d ∣ ofBits x := Nat.dvd_of_mod_eq_zero hz
      exact (Nat.prime_def_lt'.mp hp').2 _ (by omega) (by omega) hdvd
  · intro h
    let z := List.replicate (x.length+1) false
    have hz := (primeWordVerifier_code x z).mp (h z (by simp [z]))
    apply Nat.prime_def_lt'.mpr
    refine ⟨hz.1,?_⟩
    intro d hd2 hdp hdvd
    have hB : d < 2^(x.length+1) := by
      have hp := Nat.foldr_bit_lt x
      exact hdp.trans (hp.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))
    let dw := lowBits (x.length+1) d
    have hv : ofBits dw=d := by
      simpa only [ofBits_eq_lsbValue] using lsbValue_lowBits hB
    have hs := (primeWordVerifier_code x dw).mp (h dw (length_lowBits _ _))
    rw [hv] at hs
    rcases hs.2 with hbad | hgood
    · rcases hbad with hlt | hle <;> omega
    · exact hgood (Nat.mod_eq_zero_of_dvd hdvd)

lemma primeWordLanguage_in_ch : AtCHLevel 1 primeWordLanguage := by
  have h0 : AtCHLevel 0 (fun q => primeWordVerifier q=true) :=
    native_polynomial_simulation.2 primeWordVerifier native_primeWordVerifier.computableInPolyTime
      (fun _ => False)
  have h1 : AtCHLevel 1 (fun x => ∀ d : Word,d.length=polyBound 1 1 x.length →
      primeWordVerifier (pairWord x d)=true) :=
    ⟨_,h0,(bounded_quantification_oracle_pp _ 1 1 (by decide)).2⟩
  convert h1 using 1
  funext x
  apply propext
  simpa only [polyBound,pow_one,one_mul] using primeWordLanguage_quantified x


lemma primeWordVerifier_all (x : Word) (hp : (ofBits x).Prime) (d : Word) :
    primeWordVerifier (pairWord x d)=true := by
  apply (primeWordVerifier_code x d).mpr
  refine ⟨hp.two_le,?_⟩
  by_cases hout : ofBits d < 2 ∨ ofBits x ≤ ofBits d
  · exact Or.inl hout
  · right
    intro hz
    exact (Nat.prime_def_lt'.mp hp).2 _ (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hz)

lemma primeWordLanguage_at_width (x : Word) (u : ℕ) (hU : ofBits x < 2^u) :
    primeWordLanguage x ↔
      ∀ d : Word,d.length=u → primeWordVerifier (pairWord x d)=true := by
  constructor
  · intro hp d hd
    exact primeWordVerifier_all x hp d
  · intro h
    let z := List.replicate u false
    have hz := (primeWordVerifier_code x z).mp (h z (by simp [z]))
    apply Nat.prime_def_lt'.mpr
    refine ⟨hz.1,?_⟩
    intro d hd2 hdp hdvd
    let dw := lowBits u d
    have hv : ofBits dw=d := by
      simpa only [ofBits_eq_lsbValue] using lsbValue_lowBits (hdp.trans hU)
    have hs := (primeWordVerifier_code x dw).mp (h dw (length_lowBits _ _))
    rw [hv] at hs
    rcases hs.2 with hbad | hgood
    · rcases hbad with hlt | hle <;> omega
    · exact hgood (Nat.mod_eq_zero_of_dvd hdvd)

end APSCounting893.Main
end Component_19

section Component_20
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Cslib.BitString

lemma taggedFactorFamily_original (F : Word → ℕ) (x i : Word) :
    taggedFactorFamily F (Turing.MultiTapeTM.frame (false::x)++i)=
      F (Turing.MultiTapeTM.frame x++i) := by
  classical
  simp only [taggedFactorFamily,taggedFactorOriginalSource,unframe_frame_append,
    dropFrame_frame_append,List.headD_cons,Bool.false_eq_true,ite_false,List.tail_cons]

open Classical in
lemma taggedFactorFamily_carry_bit (F : Word → ℕ) (q i : Word) :
    taggedFactorFamily F (Turing.MultiTapeTM.frame (true::true::q)++i)=
      if ofBits i=0 then if NaturalBitLanguage F q then 1 else 0 else 1 := by
  classical
  simp only [taggedFactorFamily,taggedFactorPayload,unframe_frame_append,
    dropFrame_frame_append,List.headD_cons,ite_true,List.tail_cons]

lemma taggedFactorFamily_prime_factors (F : Word → ℕ) (B E : ℕ) (i : Word) :
    taggedFactorFamily F (Turing.MultiTapeTM.frame (true::false::pairWord B.bits E.bits)++i)=
      if (ofBits i).Prime ∧ ofBits i≠2 ∧ ofBits i ≤ B ∧ ofBits i≠E then ofBits i else 1 := by
  classical
  simp only [taggedFactorFamily,taggedFactorPayload,taggedFactorPrimeAllowed,
    unframe_frame_append,dropFrame_frame_append,List.headD_cons,ite_true,Bool.false_eq_true,
    ite_false,List.tail_cons,unframe_pairWord,dropFrame_pairWord,ofBits,Nat.foldr_bit_bits]

lemma taggedFactorOriginalSource_length (z : Word) :
    (taggedFactorOriginalSource z).length ≤ 3*z.length+1 := by
  have hh := length_unframe_add_dropFrame_le z
  have ht : (Turing.MultiTapeTM.unframe z).tail.length ≤ (Turing.MultiTapeTM.unframe z).length := by
    simp only [List.length_tail]
    omega
  simp only [taggedFactorOriginalSource,List.length_append,length_frame]
  omega

lemma taggedFactorFamily_pointwise_bits (F : Word → ℕ) (z : Word) :
    (taggedFactorFamily F z).bits.length ≤
      max (F (taggedFactorOriginalSource z)).bits.length (z.length+1) := by
  classical
  have hp : (ofBits (Turing.MultiTapeTM.dropFrame z)).bits.length ≤ z.length := by
    have hh := length_unframe_add_dropFrame_le z
    have hb : (ofBits (Turing.MultiTapeTM.dropFrame z)).bits.length ≤
        (Turing.MultiTapeTM.dropFrame z).length := by
      rw [Nat.size_eq_bits_len]
      exact Nat.size_le.mpr (Nat.foldr_bit_lt _)
    omega
  unfold taggedFactorFamily
  dsimp only
  split_ifs <;> first
    | exact Nat.le_max_left _ _
    | exact hp.trans ((Nat.le_succ _).trans (Nat.le_max_right _ _))
    | exact (show (1 : ℕ).bits.length ≤ z.length+1 by
        change 1 ≤ z.length+1;omega).trans (Nat.le_max_right _ _)
    | exact (show (0 : ℕ).bits.length ≤ z.length+1 by
        change 0 ≤ z.length+1;omega).trans (Nat.le_max_right _ _)

end APSCounting893.Main
end Component_20

section Component_21
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def constantOracleBit (b : Bool) : Word := [true,b]

abbrev FactorBitFields := Word × (ℕ × (Word × Word))

def taggedFactorBitBody (t : FactorBitFields) : Word :=
  let z := t.1
  let k := t.2.1
  let ew := t.2.2.1
  let dw := t.2.2.2
  let ctx := Turing.MultiTapeTM.unframe z
  let p := ofBits (Turing.MultiTapeTM.dropFrame z)
  let payload := taggedFactorPayload z
  if ctx.headD false then
    if ctx.tail.headD false then
      if k=0 then if p=0 then [false,false]++payload else [true,true] else [true,false]
    else
      let allowed := decide (p≠2) &&
        (decide (p ≤ ofBits (Turing.MultiTapeTM.unframe payload)) &&
          decide (p≠ofBits (Turing.MultiTapeTM.dropFrame payload)))
      let bp := p.testBit k
      let b1 := (1 : ℕ).testBit k
      if bp=b1 then constantOracleBit bp
      else if bp then constantOracleBit
        (allowed && primeWordVerifier (pairWord p.bits dw))
      else constantOracleBit
        ((!allowed) || !(primeWordVerifier (pairWord p.bits ew)))
  else [false,false]++naturalBitQuery (taggedFactorOriginalSource z) k

attribute [local irreducible] taggedFactorBitBody taggedFactorOriginalSource
  taggedFactorPayload primeWordVerifier

lemma native_constantOracleBit : ComputableTidilyInPolyTime constantOracleBit encBool encBits := by
  have hi := id' (encIn:=encBool)
  have hh := hi.cond (const (encMid:=encBits) [true,true]) (const [true,false])
  exact hh.of_enc_eq (fun b => by cases b <;> rfl)

lemma native_taggedFactorOriginalSource : ComputableTidilyInPolyTime
    taggedFactorOriginalSource encBits encBits :=
  (bitsAppend ((bitsFrame encBits).comp
    (bitsTail.comp ComputableTidilyInPolyTime.unframe)) ComputableTidilyInPolyTime.dropFrame).of_enc_eq
      (fun z => by unfold taggedFactorOriginalSource;rfl)

lemma native_taggedFactorPayload : ComputableTidilyInPolyTime taggedFactorPayload encBits encBits :=
  (bitsTail.comp (bitsTail.comp ComputableTidilyInPolyTime.unframe)).of_enc_eq
    (fun z => by unfold taggedFactorPayload;rfl)

lemma native_taggedFactorBitBody : ComputableTidilyInPolyTime taggedFactorBitBody
    (encPair encBits (encPair encNat (encPair encBits encBits))) encBits := by
  let encI := encPair encBits (encPair encNat (encPair encBits encBits))
  have hi := id' (encIn:=encI)
  have hz := hi.fst'
  have hk := hi.snd'.fst'
  have hew := hi.snd'.snd'.fst'
  have hdw := hi.snd'.snd'.snd'
  have hctx := ComputableTidilyInPolyTime.unframe.comp hz
  have hhead := (headD (encA:=encBool) (encL:=encBits) false).comp hctx
  have hcarry := (headD (encA:=encBool) (encL:=encBits) false).comp (bitsTail.comp hctx)
  have hp := bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp hz)
  have hpay := native_taggedFactorPayload.comp hz
  have hB := bitsToNat.comp (ComputableTidilyInPolyTime.unframe.comp hpay)
  have hE := bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp hpay)
  have hallowed := bool_and' (bool_not.comp (decide_eq' hp (const 2)))
    (bool_and' (binary_le' hp hB) (bool_not.comp (decide_eq' hp hE)))
  have hbp := native_binary_bit_read.comp (hp.prod hk)
  have hb1 := native_binary_bit_read.comp ((const 1).prod hk)
  have hDinput := bitsAppend ((bitsFrame encBits).comp (natBits.comp hp)) hdw
  have hEinput := bitsAppend ((bitsFrame encBits).comp (natBits.comp hp)) hew
  have hDcheck := native_primeWordVerifier.comp hDinput
  have hEcheck := native_primeWordVerifier.comp hEinput
  have hpos := native_constantOracleBit.comp (bool_and' hallowed hDcheck)
  have hneg := native_constantOracleBit.comp
    (bool_or.comp ((bool_not.comp hallowed).prod (bool_not.comp hEcheck)))
  have hprime := ite_decide (decide_eq' hbp hb1) (native_constantOracleBit.comp hbp)
    (hbp.cond hpos hneg)
  have hcopyQuery := bitsAppend (const [false,false]) hpay
  have hcopy := ite_decide (decide_eq' hk (const 0))
    (ite_decide (decide_eq' hp (const 0)) hcopyQuery (const [true,true])) (const [true,false])
  have hFquery := bitsAppend (const [false,false])
    (bitsAppend ((bitsFrame encBits).comp (native_taggedFactorOriginalSource.comp hz))
      (native_graph_encodeNat.comp hk))
  have hh := hhead.cond (hcarry.cond hcopy hprime) hFquery
  apply hh.of_enc_eq
  intro t
  unfold taggedFactorBitBody
  simp only [decide_not]
  rfl

end APSCounting893.Main
end Component_21

section Component_22
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def taggedFactorBitRoot (q : Word) : Word :=
  Turing.MultiTapeTM.unframe (Turing.MultiTapeTM.unframe q)
def taggedFactorBitEW (q : Word) : Word :=
  Turing.MultiTapeTM.dropFrame (Turing.MultiTapeTM.unframe q)
def taggedFactorBitDW (q : Word) : Word := Turing.MultiTapeTM.dropFrame q

def taggedFactorBitQuery (q : Word) : Word :=
  (parseNaturalBitQuery (taggedFactorBitRoot q)).elim [true,false] fun u =>
    taggedFactorBitBody (u.1,(u.2,(taggedFactorBitEW q,taggedFactorBitDW q)))

attribute [local irreducible] taggedFactorBitRoot taggedFactorBitEW taggedFactorBitDW
  taggedFactorBitQuery taggedFactorBitBody parseNaturalBitQuery

lemma native_taggedFactorBitRoot : ComputableTidilyInPolyTime taggedFactorBitRoot encBits encBits :=
  (ComputableTidilyInPolyTime.unframe.comp ComputableTidilyInPolyTime.unframe).of_enc_eq
    (fun q => by unfold taggedFactorBitRoot;rfl)
lemma native_taggedFactorBitEW : ComputableTidilyInPolyTime taggedFactorBitEW encBits encBits :=
  (ComputableTidilyInPolyTime.dropFrame.comp ComputableTidilyInPolyTime.unframe).of_enc_eq
    (fun q => by unfold taggedFactorBitEW;rfl)
lemma native_taggedFactorBitDW : ComputableTidilyInPolyTime taggedFactorBitDW encBits encBits :=
  ComputableTidilyInPolyTime.dropFrame.of_enc_eq (fun q => by unfold taggedFactorBitDW;rfl)

lemma native_taggedFactorBitQuery : ComputableTidilyInPolyTime taggedFactorBitQuery encBits encBits := by
  have hp := native_parseNaturalBitQuery.comp native_taggedFactorBitRoot
  let encI := encPair encBits encNat
  have hi := id' (encIn:=encPair encBits encI)
  have hfields := hi.snd'.fst'.prod
    (hi.snd'.snd'.prod ((native_taggedFactorBitEW.comp hi.fst').prod
      (native_taggedFactorBitDW.comp hi.fst')))
  have hbody := native_taggedFactorBitBody.comp hfields
  have hh := optionElimWithInput
    (body:=fun (q : Word) (u : Word × ℕ) =>
      taggedFactorBitBody (u.1,(u.2,(taggedFactorBitEW q,taggedFactorBitDW q))))
    hp (const [true,false]) hbody
  exact hh.of_enc_eq (fun q => by unfold taggedFactorBitQuery;rfl)

lemma taggedFactorBitQuery_code (root e d : Word) :
    taggedFactorBitQuery (pairWord (pairWord root e) d)=
      (parseNaturalBitQuery root).elim [true,false]
        (fun u => taggedFactorBitBody (u.1,(u.2,(e,d)))) := by
  simp only [taggedFactorBitQuery,taggedFactorBitRoot,taggedFactorBitEW,taggedFactorBitDW,
    unframe_pairWord,dropFrame_pairWord]

end APSCounting893.Main
end Component_22

section Component_23
set_option autoImplicit false
set_option maxHeartbeats 200000
namespace APSCounting893.Main

lemma exists_forall_word_constant (u : ℕ) (v : Word → ℕ) (P : Prop) :
    (∃ e : Word,e.length=u ∧ ∀ d : Word,d.length=v e → P) ↔ P := by
  constructor
  · rintro ⟨e,he,hd⟩
    exact hd (List.replicate (v e) false) (by simp)
  · intro h
    exact ⟨List.replicate u false,by simp,fun _ _ => h⟩

def primeChoiceCondition (A : Prop) (bp b1 : Bool) (C : Word → Prop) (e d : Word) : Prop :=
  if bp=b1 then bp=true else if bp then A ∧ C d else ¬A ∨ ¬C e

open Classical in
lemma primeChoiceCondition_prefix (P A : Prop) (bp b1 : Bool) (C : Word → Prop)
    (u : ℕ) (v : Word → ℕ)
    (hU : P ↔ ∀ e : Word,e.length=u → C e)
    (hV : ∀ e : Word,P ↔ ∀ d : Word,d.length=v e → C d) :
    (∃ e : Word,e.length=u ∧ ∀ d : Word,d.length=v e →
      primeChoiceCondition A bp b1 C e d) ↔
      (if P ∧ A then bp else b1)=true := by
  classical
  cases bp <;> cases b1
  · simpa [primeChoiceCondition] using exists_forall_word_constant u v False
  · change (∃ e : Word,e.length=u ∧ ∀ d : Word,d.length=v e → (¬A ∨ ¬C e)) ↔
      (if P ∧ A then false else true)=true
    have hr : ((if P ∧ A then false else true)=true) ↔ ¬(P ∧ A) := by
      by_cases h : P ∧ A <;> simp [h]
    rw [hr]
    constructor
    · rintro ⟨e,he,hd⟩ ⟨hP,hA⟩
      rcases hd (List.replicate (v e) false) (by simp) with hnA | hnC
      · exact hnA hA
      · exact hnC (hU.mp hP e he)
    · intro hn
      by_cases hA : A
      · have hnP : ¬P := fun hP => hn ⟨hP,hA⟩
        have hnAll : ¬∀ e : Word,e.length=u → C e := by
          intro hh;exact hnP (hU.mpr hh)
        push_neg at hnAll
        obtain ⟨e,he,hC⟩ := hnAll
        exact ⟨e,he,fun _ _ => Or.inr hC⟩
      · exact (exists_forall_word_constant u v (¬A ∨ ¬C (List.replicate u false))).mpr
          (Or.inl hA) |>.imp (fun e he => ⟨he.1,fun _ _ => Or.inl hA⟩)
  · change (∃ e : Word,e.length=u ∧ ∀ d : Word,d.length=v e → (A ∧ C d)) ↔
      (if P ∧ A then true else false)=true
    have hr : ((if P ∧ A then true else false)=true) ↔ P ∧ A := by
      by_cases h : P ∧ A <;> simp [h]
    rw [hr]
    constructor
    · rintro ⟨e,he,hd⟩
      have hA := (hd (List.replicate (v e) false) (by simp)).1
      have hP := (hV e).mpr (fun d hdlen => (hd d hdlen).2)
      exact ⟨hP,hA⟩
    · rintro ⟨hP,hA⟩
      let e := List.replicate u false
      exact ⟨e,by simp [e],fun d hd => ⟨hA,(hV e).mp hP d hd⟩⟩
  · simpa [primeChoiceCondition] using exists_forall_word_constant u v True

end APSCounting893.Main
end Component_23

section Component_24
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM
attribute [local irreducible] primeWordVerifier

def taggedPrimeBounds (z : Word) : Prop :=
  let p := ofBits (Turing.MultiTapeTM.dropFrame z)
  let payload := taggedFactorPayload z
  p≠2 ∧ p ≤ ofBits (Turing.MultiTapeTM.unframe payload) ∧
    p≠ofBits (Turing.MultiTapeTM.dropFrame payload)

lemma taggedFactorBitBody_original (F : Word → ℕ) (z : Word) (k : ℕ) (e d : Word)
    (h : (Turing.MultiTapeTM.unframe z).headD false=false) :
    taggedOracle (NaturalBitLanguage F) (taggedFactorBitBody (z,(k,(e,d)))) ↔
      (taggedFactorFamily F z).testBit k=true := by
  classical
  unfold taggedFactorBitBody taggedFactorFamily
  dsimp only
  simp only [h,Bool.false_eq_true,ite_false,List.cons_append,List.nil_append,
    taggedOracle,naturalBitQuery_correct]

lemma taggedFactorBitBody_carry (F : Word → ℕ) (z : Word) (k : ℕ) (e d : Word)
    (h : (Turing.MultiTapeTM.unframe z).headD false=true)
    (hc : (Turing.MultiTapeTM.unframe z).tail.headD false=true) :
    taggedOracle (NaturalBitLanguage F) (taggedFactorBitBody (z,(k,(e,d)))) ↔
      (taggedFactorFamily F z).testBit k=true := by
  classical
  unfold taggedFactorBitBody taggedFactorFamily
  dsimp only
  simp only [h,hc,ite_true]
  by_cases hk : k=0 <;>
    by_cases hp : ofBits (Turing.MultiTapeTM.dropFrame z)=0 <;>
    by_cases hb : NaturalBitLanguage F (taggedFactorPayload z) <;>
    simp [hk,hp,hb,taggedOracle,
      Nat.testBit_one_eq_true_iff_self_eq_zero]

lemma taggedFactorBitBody_prime (F : Word → ℕ) (z : Word) (k : ℕ) (e d : Word)
    (h : (Turing.MultiTapeTM.unframe z).headD false=true)
    (hc : (Turing.MultiTapeTM.unframe z).tail.headD false=false) :
    taggedOracle (NaturalBitLanguage F) (taggedFactorBitBody (z,(k,(e,d)))) ↔
      primeChoiceCondition (taggedPrimeBounds z)
        ((ofBits (Turing.MultiTapeTM.dropFrame z)).testBit k) ((1 : ℕ).testBit k)
        (fun w => primeWordVerifier (pairWord (ofBits (Turing.MultiTapeTM.dropFrame z)).bits w)=true) e d := by
  unfold taggedFactorBitBody
  dsimp only
  simp only [h,hc,ite_true,Bool.false_eq_true,ite_false]
  unfold primeChoiceCondition
  split_ifs <;>
    simp only [constantOracleBit,taggedOracle,taggedPrimeBounds,
      Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,decide_eq_true_eq,ne_eq]

open Classical in
lemma taggedFactorFamily_prime_bit (F : Word → ℕ) (z : Word) (k : ℕ)
    (h : (Turing.MultiTapeTM.unframe z).headD false=true)
    (hc : (Turing.MultiTapeTM.unframe z).tail.headD false=false) :
    (taggedFactorFamily F z).testBit k =
      if (ofBits (Turing.MultiTapeTM.dropFrame z)).Prime ∧ taggedPrimeBounds z
      then (ofBits (Turing.MultiTapeTM.dropFrame z)).testBit k else (1 : ℕ).testBit k := by
  classical
  unfold taggedFactorFamily
  dsimp only
  simp only [h,hc,ite_true,Bool.false_eq_true,ite_false]
  have hh : taggedFactorPrimeAllowed z ↔
      (ofBits (Turing.MultiTapeTM.dropFrame z)).Prime ∧ taggedPrimeBounds z := Iff.rfl
  by_cases hp : taggedFactorPrimeAllowed z
  · rw [if_pos hp,if_pos (hh.mp hp)]
  · rw [if_neg hp,if_neg (fun ht => hp (hh.mpr ht))]

end APSCounting893.Main
end Component_24

section Component_25
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM
attribute [local irreducible] primeWordVerifier taggedFactorBitBody

lemma word_exists_forall_congr (u : ℕ) (v : Word → ℕ) (P Q : Word → Word → Prop)
    (h : ∀ e d,P e d ↔ Q e d) :
    (∃ e : Word,e.length=u ∧ ∀ d : Word,d.length=v e → P e d) ↔
      (∃ e : Word,e.length=u ∧ ∀ d : Word,d.length=v e → Q e d) := by
  constructor
  · rintro ⟨e,he,hd⟩
    exact ⟨e,he,fun d hh => (h e d).mp (hd d hh)⟩
  · rintro ⟨e,he,hd⟩
    exact ⟨e,he,fun d hh => (h e d).mpr (hd d hh)⟩

lemma taggedFactorBitBody_prefix (F : Word → ℕ) (z : Word) (k u : ℕ)
    (v : Word → ℕ) (hU : ofBits (Turing.MultiTapeTM.dropFrame z) < 2^u)
    (hV : ∀ e,ofBits (Turing.MultiTapeTM.dropFrame z) < 2^v e) :
    (∃ e : Word,e.length=u ∧ ∀ d : Word,d.length=v e →
      taggedOracle (NaturalBitLanguage F) (taggedFactorBitBody (z,(k,(e,d))))) ↔
        (taggedFactorFamily F z).testBit k=true := by
  cases ht : (Turing.MultiTapeTM.unframe z).headD false with
  | false =>
    have he := word_exists_forall_congr u v _ _ (fun e d =>
      taggedFactorBitBody_original F z k e d ht)
    exact he.trans (exists_forall_word_constant u v _)
  | true =>
    cases hc : (Turing.MultiTapeTM.unframe z).tail.headD false with
    | true =>
      have he := word_exists_forall_congr u v _ _ (fun e d =>
        taggedFactorBitBody_carry F z k e d ht hc)
      exact he.trans (exists_forall_word_constant u v _)
    | false =>
      let p := ofBits (Turing.MultiTapeTM.dropFrame z)
      let C (w : Word) := primeWordVerifier (pairWord p.bits w)=true
      have hPrimeU : p.Prime ↔ ∀ e : Word,e.length=u → C e := by
        have hb : ofBits p.bits < 2^u := by
          change List.foldr Nat.bit 0 p.bits < 2^u
          rw [Nat.foldr_bit_bits]
          exact hU
        simpa only [C,primeWordLanguage,ofBits,Nat.foldr_bit_bits] using
          primeWordLanguage_at_width p.bits u hb
      have hPrimeV : ∀ e : Word,p.Prime ↔ ∀ d : Word,d.length=v e → C d := by
        intro e
        have hb : ofBits p.bits < 2^v e := by
          change List.foldr Nat.bit 0 p.bits < 2^v e
          rw [Nat.foldr_bit_bits]
          exact hV e
        simpa only [C,primeWordLanguage,ofBits,Nat.foldr_bit_bits] using
          primeWordLanguage_at_width p.bits (v e) hb
      have he := word_exists_forall_congr u v _ _ (fun e d =>
        taggedFactorBitBody_prime F z k e d ht hc)
      have hpref := primeChoiceCondition_prefix p.Prime (taggedPrimeBounds z)
        (p.testBit k) ((1 : ℕ).testBit k) C u v hPrimeU hPrimeV
      have hh := he.trans hpref
      rw [taggedFactorFamily_prime_bit F z k ht hc]
      by_cases hb : p.Prime ∧ taggedPrimeBounds z
      · rw [if_pos hb] at hh ⊢
        exact hh
      · rw [if_neg hb] at hh ⊢
        exact hh

end APSCounting893.Main
end Component_25

section Component_26
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM
attribute [local irreducible] taggedFactorBitQuery taggedFactorBitBody primeWordVerifier

def taggedFactorBitPrefix (F : Word → ℕ) (root : Word) : Prop :=
  ∃ e : Word,e.length=root.length+1 ∧ ∀ d : Word,d.length=(pairWord root e).length+1 →
    taggedOracle (NaturalBitLanguage F) (taggedFactorBitQuery (pairWord (pairWord root e) d))

lemma taggedFactorBitPrefix_iff (F : Word → ℕ) (root : Word) :
    taggedFactorBitPrefix F root ↔ NaturalBitLanguage (taggedFactorFamily F) root := by
  classical
  cases hp : parseNaturalBitQuery root with
  | none =>
    have hq (e d : Word) :
        taggedOracle (NaturalBitLanguage F)
          (taggedFactorBitQuery (pairWord (pairWord root e) d)) ↔ False := by
      rw [taggedFactorBitQuery_code,hp]
      simp [taggedOracle]
    have he := word_exists_forall_congr (root.length+1)
      (fun e => (pairWord root e).length+1) _ _ hq
    have hf : taggedFactorBitPrefix F root ↔ False :=
      he.trans (exists_forall_word_constant _ _ False)
    have hn : ¬NaturalBitLanguage (taggedFactorFamily F) root := by
      rintro ⟨x,k,hroot,hbit⟩
      rw [hroot,parseNaturalBitQuery_code] at hp
      cases hp
    simpa only [hn] using hf
  | some u =>
    obtain ⟨z,k⟩ := u
    have hi := parseNaturalBitQuery_inverse root z k hp
    have hfr : Turing.MultiTapeTM.unframe root=z := by
      rw [hi]
      simp only [naturalBitQuery,unframe_frame_append]
    have hr := length_unframe_add_dropFrame_le root
    rw [hfr] at hr
    have hz := length_unframe_add_dropFrame_le z
    have hp0 := Nat.foldr_bit_lt (Turing.MultiTapeTM.dropFrame z)
    have hU : ofBits (Turing.MultiTapeTM.dropFrame z) < 2^(root.length+1) :=
      hp0.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hV : ∀ e : Word,ofBits (Turing.MultiTapeTM.dropFrame z) <
        2^((pairWord root e).length+1) := by
      intro e
      have hl := length_unframe_add_dropFrame_le (pairWord root e)
      simp only [unframe_pairWord] at hl
      exact hp0.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hq (e d : Word) :
        taggedOracle (NaturalBitLanguage F)
          (taggedFactorBitQuery (pairWord (pairWord root e) d)) ↔
        taggedOracle (NaturalBitLanguage F) (taggedFactorBitBody (z,(k,(e,d)))) := by
      rw [taggedFactorBitQuery_code,hp]
      rfl
    have he := word_exists_forall_congr (root.length+1)
      (fun e => (pairWord root e).length+1) _ _ hq
    have hb := taggedFactorBitBody_prefix F z k (root.length+1)
      (fun e => (pairWord root e).length+1) hU hV
    have hbit : NaturalBitLanguage (taggedFactorFamily F) root ↔
        (taggedFactorFamily F z).testBit k=true := by
      rw [hi,naturalBitQuery_correct]
    exact (he.trans hb).trans hbit.symm

lemma AtCHLevel.tagged_factor_family_bits {F : Word → ℕ} {j : ℕ}
    (hF : AtCHLevel j (NaturalBitLanguage F)) :
    AtCHLevel (j+4) (NaturalBitLanguage (taggedFactorFamily F)) := by
  let A : Language := fun q => taggedOracle (NaturalBitLanguage F) (taggedFactorBitQuery q)
  have hp : AtCHLevel (j+2) A :=
    hF.native_tagged_preimage taggedFactorBitQuery native_taggedFactorBitQuery.computableInPolyTime
  have hd : AtCHLevel (j+3) (fun q => ∀ d : Word,d.length=polyBound 1 1 q.length →
      A (pairWord q d)) :=
    ⟨_,hp,(bounded_quantification_oracle_pp _ 1 1 (by decide)).2⟩
  have he : AtCHLevel (j+4) (fun root => ∃ e : Word,e.length=polyBound 1 1 root.length ∧
      ∀ d : Word,d.length=polyBound 1 1 (pairWord root e).length →
        A (pairWord (pairWord root e) d)) :=
    ⟨_,hd,(bounded_quantification_oracle_pp _ 1 1 (by decide)).1⟩
  have heq : (fun root => ∃ e : Word,e.length=polyBound 1 1 root.length ∧
      ∀ d : Word,d.length=polyBound 1 1 (pairWord root e).length →
        A (pairWord (pairWord root e) d))=
        NaturalBitLanguage (taggedFactorFamily F) := by
    funext root
    apply propext
    simpa only [A,polyBound,pow_one,one_mul,taggedFactorBitPrefix] using taggedFactorBitPrefix_iff F root
  rw [heq] at he
  exact he

end APSCounting893.Main
end Component_26

section Component_27
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Cslib.BitString
lemma taggedFactorFamily_exponential_height (F : Word → ℕ) (c d : ℕ)
    (hF : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length) (z : Word) :
    (taggedFactorFamily F z).bits.length ≤
      2^polyBound (c*3^d+2) (d+1) z.length := by
  have hlen := taggedFactorOriginalSource_length z
  have hb : (taggedFactorOriginalSource z).length+1 ≤ 3*(z.length+1) := by omega
  have hpoly : polyBound c d (taggedFactorOriginalSource z).length ≤
      polyBound (c*3^d+2) (d+1) z.length := by
    apply (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hb d)).trans
    simp only [polyBound,mul_pow]
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (Nat.le_succ d))
  have hleft := (hF (taggedFactorOriginalSource z)).trans
    (Nat.pow_le_pow_right (by decide) hpoly)
  have hlow : z.length+1 ≤ polyBound (c*3^d+2) (d+1) z.length := by
    have hpow : z.length+1 ≤ (z.length+1)^(d+1) := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ z.length+1)
        (by omega : 1 ≤ d+1)
    exact hpow.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hright : z.length+1 ≤ 2^polyBound (c*3^d+2) (d+1) z.length :=
    (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_right (by decide) hlow)
  exact (taggedFactorFamily_pointwise_bits F z).trans (max_le hleft hright)


end APSCounting893.Main
end Component_27

section Component_28
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma highest_binary_bit (p : ℕ) (hp : 0 < p) :
    p.testBit (p.bits.length-1)=true := by
  have hs : 0 < p.bits.length := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_pos.mpr hp
  apply Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt
  · apply Nat.lt_size.mp
    rw [←Nat.size_eq_bits_len]
    omega
  · have hh := Nat.foldr_bit_lt p.bits
    simpa only [Nat.foldr_bit_bits, Nat.sub_add_cancel hs] using hh

lemma one_high_binary_bit (p : ℕ) (hp : 2 ≤ p) :
    (1 : ℕ).testBit (p.bits.length-1)=false := by
  have hs : 1 < p.bits.length := by
    rw [Nat.size_eq_bits_len]
    exact Nat.lt_size.mpr (by simpa using hp)
  apply Bool.eq_false_iff.mpr
  intro h
  have hh := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
  omega

def boundedOddPrimeBitQuery (B p : ℕ) : Word :=
  if 2 ≤ p then naturalBitQuery
    (Turing.MultiTapeTM.frame (true::false::pairWord B.bits (0 : ℕ).bits)++p.bits)
    (p.bits.length-1)
  else naturalBitQuery
    (Turing.MultiTapeTM.frame (true::true::[])++(1 : ℕ).bits) 1

attribute [local irreducible] boundedOddPrimeBitQuery taggedFactorFamily

lemma native_boundedOddPrimeBitQuery : ComputableTidilyInPolyTime
    (fun t : ℕ × ℕ => boundedOddPrimeBitQuery t.1 t.2)
    (encPair encNat encNat) encBits := by
  have hi := id' (encIn:=encPair encNat encNat)
  have hB := natBits.comp hi.fst'
  have hp := natBits.comp hi.snd'
  have hpay := bitsAppend ((bitsFrame encBits).comp hB) (const (0 : ℕ).bits)
  have hctx := bitsCons (const true) (bitsCons (const false) hpay)
  have hz := bitsAppend ((bitsFrame encBits).comp hctx) hp
  have hk := binary_sub' (unary_to_binary.comp (length_bits.comp hp)) (const 1)
  have hq := bitsAppend ((bitsFrame encBits).comp hz) (native_graph_encodeNat.comp hk)
  have hconst := const (encIn:=encPair encNat encNat) (encMid:=encBits)
    (naturalBitQuery (Turing.MultiTapeTM.frame (true::true::[])++(1 : ℕ).bits) 1)
  have hh := (binary_le' (const 2) hi.snd').cond hq hconst
  apply hh.of_enc_eq
  intro t
  unfold boundedOddPrimeBitQuery
  simp only [decide_eq_true_eq]
  rfl

lemma boundedOddPrimeBitQuery_correct (F : Word → ℕ) (B p : ℕ) :
    NaturalBitLanguage (taggedFactorFamily F) (boundedOddPrimeBitQuery B p) ↔
      p.Prime ∧ p≠2 ∧ p ≤ B := by
  classical
  unfold boundedOddPrimeBitQuery
  by_cases hp : 2 ≤ p
  · rw [if_pos hp,naturalBitQuery_correct,taggedFactorFamily_prime_factors]
    simp only [ofBits,Nat.foldr_bit_bits]
    have hpos : p≠0 := by omega
    by_cases h : p.Prime ∧ p≠2 ∧ p ≤ B
    · rw [if_pos ⟨h.1,h.2.1,h.2.2,hpos⟩]
      exact iff_of_true (highest_binary_bit p (by omega)) h
    · rw [if_neg (by tauto),one_high_binary_bit p hp]
      simp only [Bool.false_eq_true,false_iff]
      exact h
  · rw [if_neg hp,naturalBitQuery_correct,taggedFactorFamily_carry_bit]
    simp only [ofBits,Nat.foldr_bit_bits]
    simp only [show (1 : ℕ)≠0 by decide,ite_false]
    have hn : ¬p.Prime := fun h => hp h.two_le
    simp only [hn,false_and,iff_false]
    decide

end APSCounting893.Main
end Component_28

section Component_29
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def originalBitCarrierDomain (q : Word) : Word :=
  true::carriedFactorBitDomain (naturalBitQuery
    (Turing.MultiTapeTM.frame (true::true::q)++(0 : ℕ).bits) 0)

lemma native_originalBitCarrierDomain :
    ComputableTidilyInPolyTime originalBitCarrierDomain encBits encBits := by
  have hi := id' (encIn:=encBits)
  have hctx := bitsCons (const true) (bitsCons (const true) hi)
  have hslot := bitsAppend ((bitsFrame encBits).comp hctx) (const (0 : ℕ).bits)
  have hquery := bitsAppend ((bitsFrame encBits).comp hslot) (const (encodeNat 0))
  have houter := bitsCons (const true) (bitsCons (const true) hquery)
  have hdomain := bitsAppend ((bitsFrame encBits).comp houter) (const (2 : ℕ).bits)
  exact (bitsCons (const true) hdomain).of_enc_eq
    (fun q => by unfold originalBitCarrierDomain carriedFactorBitDomain naturalBitQuery;rfl)

lemma originalBitCarrier_query (F : Word → ℕ) (q : Word) :
    NaturalBitLanguage (taggedFactorFamily F) (naturalBitQuery
      (Turing.MultiTapeTM.frame (true::true::q)++(0 : ℕ).bits) 0) ↔ NaturalBitLanguage F q := by
  classical
  rw [naturalBitQuery_correct]
  have hbits (k : ℕ) : ofBits k.bits=k := Nat.foldr_bit_bits k
  have hv : taggedFactorFamily F
      (Turing.MultiTapeTM.frame (true::true::q)++(0 : ℕ).bits)=
      if NaturalBitLanguage F q then 1 else 0 := by
    simp only [taggedFactorFamily,taggedFactorPayload,unframe_frame_append,dropFrame_frame_append,
      List.headD_cons,List.tail_cons,ite_true,hbits]
  rw [hv]
  by_cases h : NaturalBitLanguage F q
  · rw [if_pos h]
    exact iff_of_true (by decide) h
  · rw [if_neg h]
    exact iff_of_false (by decide) h

lemma originalBitCarrier_correct (F C R : Word → ℕ)
    (hC : ∀ x,C (true::x)=R x)
    (hR : ∀ q : Word,
      (NaturalBitLanguage (taggedFactorFamily F) q → R (carriedFactorBitDomain q)=1) ∧
      (¬NaturalBitLanguage (taggedFactorFamily F) q → R (carriedFactorBitDomain q)=0))
    (x : Word) (k : ℕ) :
    C (originalBitCarrierDomain (naturalBitQuery x k))=
      if (F x).testBit k then 1 else 0 := by
  unfold originalBitCarrierDomain
  rw [hC]
  have he := (originalBitCarrier_query F (naturalBitQuery x k)).trans (naturalBitQuery_correct F x k)
  by_cases h : (F x).testBit k=true
  · rw [if_pos h]
    exact (hR _).1 (he.mpr h)
  · rw [if_neg h]
    exact (hR _).2 (fun hh => h (he.mp hh))

end APSCounting893.Main
end Component_29

section Component_30
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Cslib.BitString

def pointValueFactor (F : Word → ℕ) (z : Word) : ℕ :=
  if ofBits (Turing.MultiTapeTM.dropFrame z)=0 then
    F (Turing.MultiTapeTM.unframe z) else 1

lemma pointValueFactor_code (F : Word → ℕ) (x i : Word) :
    pointValueFactor F (Turing.MultiTapeTM.frame x++i)=
      if ofBits i=0 then F x else 1 := by
  simp only [pointValueFactor,unframe_frame_append,dropFrame_frame_append]

lemma pointValueFactor_zero (F : Word → ℕ) (x : Word) :
    pointValueFactor F (Turing.MultiTapeTM.frame x++(0 : ℕ).bits)=F x := by
  rw [pointValueFactor_code]
  have he : ofBits (0 : ℕ).bits=0 := Nat.foldr_bit_bits 0
  rw [he,if_pos rfl]

lemma pointValueFactor_product (F : Word → ℕ) (x : Word) (r : ℕ) :
    (∏ i : Fin (2^r),pointValueFactor F (Turing.MultiTapeTM.frame x++lowBits r i.val))=F x := by
  classical
  let i0 : Fin (2^r) := ⟨0,by positivity⟩
  have hf (i : Fin (2^r)) : pointValueFactor F
      (Turing.MultiTapeTM.frame x++lowBits r i.val)=if i.val=0 then F x else 1 := by
    rw [pointValueFactor_code]
    simp only [ofBits_eq_lsbValue,lsbValue_lowBits i.isLt]
  rw [Finset.prod_eq_single_of_mem i0 (Finset.mem_univ i0)]
  · rw [hf]
    simp only [i0,ite_true]
  · intro i hi hne
    rw [hf,if_neg]
    intro he
    apply hne
    apply Fin.ext
    change i.val=0
    exact he

lemma pointValueFactor_exponential_height (F : Word → ℕ) (c d : ℕ)
    (hF : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length) (z : Word) :
    (pointValueFactor F z).bits.length ≤ 2^polyBound c d z.length := by
  unfold pointValueFactor
  split_ifs
  · have hlen := length_unframe_add_dropFrame_le z
    exact (hF _).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)))
  · change 1 ≤ 2^polyBound c d z.length
    exact Nat.one_le_pow _ _ (by decide)

end APSCounting893.Main
end Component_30

section Component_31
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
open Turing.MultiTapeTM Cslib.BitString

def primeBlockContext (offset width i : ℕ) : Word :=
  false::pairWord offset.bits (pairWord width.bits i.bits)

def primeBlockFactorSource (z : Word) : Word :=
  let ctx := Turing.MultiTapeTM.unframe z
  let header := ctx.tail
  let offset := ofBits (Turing.MultiTapeTM.unframe header)
  let rest := Turing.MultiTapeTM.dropFrame header
  let width := ofBits (Turing.MultiTapeTM.unframe rest)
  let i := ofBits (Turing.MultiTapeTM.dropFrame rest)
  let n := ofBits (Turing.MultiTapeTM.dropFrame z)
  if ctx.headD false then ctx.tail
  else false::(offset+i*width+n+1).bits

def primeBlockFactorActive (z : Word) : Bool :=
  let ctx := Turing.MultiTapeTM.unframe z
  let n := ofBits (Turing.MultiTapeTM.dropFrame z)
  if ctx.headD false then decide (n=0)
  else decide (n < ofBits (Turing.MultiTapeTM.unframe
    (Turing.MultiTapeTM.dropFrame ctx.tail)))

def primeBlockFactorFamily (E : Word → ℕ) (z : Word) : ℕ :=
  if primeBlockFactorActive z then E (primeBlockFactorSource z) else 1

lemma primeBlockFactorFamily_carry (E : Word → ℕ) (x : Word) :
    primeBlockFactorFamily E (Turing.MultiTapeTM.frame (true::x)++(0 : ℕ).bits)=E x := by
  simp only [primeBlockFactorFamily,primeBlockFactorActive,primeBlockFactorSource,
    unframe_frame_append,dropFrame_frame_append,List.headD_cons,List.tail_cons,
    ite_true,ofBits,Nat.foldr_bit_bits,decide_true]

lemma primeBlockFactorFamily_compute (E : Word → ℕ) (offset width i : ℕ) (n : Word) :
    primeBlockFactorFamily E (Turing.MultiTapeTM.frame (primeBlockContext offset width i)++n)=
      if ofBits n < width then E (false::(offset+i*width+ofBits n+1).bits) else 1 := by
  have hbits (k : ℕ) : ofBits k.bits=k := Nat.foldr_bit_bits k
  unfold primeBlockFactorFamily primeBlockFactorActive primeBlockFactorSource
  simp only [unframe_frame_append,dropFrame_frame_append,primeBlockContext,
    List.headD_cons,List.tail_cons,Bool.false_eq_true,ite_false,
    unframe_pairWord,dropFrame_pairWord,hbits,decide_eq_true_eq]

lemma finite_product_unit_padding (G : ℕ → ℕ) (w N : ℕ) (hw : w ≤ N) :
    (∏ i : Fin N,if i.val < w then G i.val else 1)=∏ i : Fin w,G i.val := by
  classical
  change (∏ i : Fin N,(fun k : ℕ => if k < w then G k else 1) i.val)=_
  rw [Fin.prod_univ_eq_prod_range (fun k : ℕ => if k < w then G k else 1) N,
    Fin.prod_univ_eq_prod_range G w]
  symm
  have hh : (∏ i ∈ Finset.range w,if i < w then G i else 1)=
      ∏ i ∈ Finset.range N,if i < w then G i else 1 := by
    apply Finset.prod_subset (Finset.range_mono hw)
    intro i hi hn
    simp only [Finset.mem_range] at hn
    rw [if_neg (by omega)]
  rw [←hh]
  apply Finset.prod_congr rfl
  intro i hi
  rw [if_pos (Finset.mem_range.mp hi)]

lemma primeBlockFactorFamily_product (E : Word → ℕ) (offset width i r : ℕ)
    (hw : width ≤ 2^r) :
    (∏ n : Fin (2^r),primeBlockFactorFamily E
      (Turing.MultiTapeTM.frame (primeBlockContext offset width i)++lowBits r n.val))=
      auxiliaryPrimeBlock (fun k => E (false::k.bits)) offset width i := by
  have hf (n : Fin (2^r)) :
      primeBlockFactorFamily E
        (Turing.MultiTapeTM.frame (primeBlockContext offset width i)++lowBits r n.val)=
      if n.val < width then E (false::(offset+i*width+n.val+1).bits) else 1 := by
    rw [primeBlockFactorFamily_compute]
    simp only [ofBits_eq_lsbValue,lsbValue_lowBits n.isLt]
  simp only [hf]
  exact finite_product_unit_padding (fun n => E (false::(offset+i*width+n+1).bits)) width (2^r) hw

end APSCounting893.Main
end Component_31

section Component_32
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
open Turing.MultiTapeTM Cslib.BitString

def primeBlockProductAtWidth (F : Word → ℕ) (x : Word) (r p : ℕ) : ℕ :=
  (∏ i : Fin (2^r),F (Turing.MultiTapeTM.frame x++lowBits r i.val))%p

lemma primeBlockImplicitValue_at_width (F : Word → ℕ) (a b : ℕ) (base : Word) :
    implicitPrimeProductValue F a b base=primeBlockProductAtWidth F (Turing.MultiTapeTM.unframe base)
      (polyBound a b (Turing.MultiTapeTM.unframe base).length)
      (ofBits (Turing.MultiTapeTM.dropFrame base)) := rfl

lemma primeBlockTagged_original (F : Word → ℕ) (x i : Word) :
    taggedFactorFamily F (Turing.MultiTapeTM.frame (false::x)++i)=
      F (Turing.MultiTapeTM.frame x++i) := by
  classical
  simp only [taggedFactorFamily,taggedFactorOriginalSource,unframe_frame_append,
    dropFrame_frame_append,List.headD_cons,Bool.false_eq_true,ite_false,List.tail_cons]

lemma primeBlockContext_width_length (offset width i : ℕ) :
    width.bits.length ≤ (primeBlockContext offset width i).length := by
  have h1 := length_unframe_add_dropFrame_le (pairWord width.bits i.bits)
  rw [unframe_pairWord,dropFrame_pairWord] at h1
  have h2 := length_unframe_add_dropFrame_le
    (pairWord offset.bits (pairWord width.bits i.bits))
  rw [unframe_pairWord,dropFrame_pairWord] at h2
  simp only [primeBlockContext,List.length_cons]
  omega

lemma primeBlockContext_width_bound (offset width i : ℕ) :
    width ≤ 2^polyBound 2 1 (false::primeBlockContext offset width i).length := by
  have hlen := primeBlockContext_width_length offset width i
  have hw : width < 2^width.bits.length := by
    simpa only [Nat.foldr_bit_bits] using Nat.foldr_bit_lt width.bits
  apply hw.le.trans
  apply Nat.pow_le_pow_right (by decide)
  simp only [polyBound,pow_one,List.length_cons]
  omega

lemma primeBlock_residue_spec (E R : Word → ℕ)
    (hR : ∀ base : Word,(ofBits (Turing.MultiTapeTM.dropFrame base)).Prime →
      R base=implicitPrimeProductValue (taggedFactorFamily (primeBlockFactorFamily E)) 2 1 base)
    (offset width i p : ℕ) (hp : p.Prime) :
    R (pairWord (false::primeBlockContext offset width i) p.bits)=
      auxiliaryPrimeBlock (fun k => E (false::k.bits)) offset width i%p := by
  have hPrime : (ofBits (Turing.MultiTapeTM.dropFrame
      (pairWord (false::primeBlockContext offset width i) p.bits))).Prime := by
    simpa only [dropFrame_pairWord,ofBits,Nat.foldr_bit_bits] using hp
  rw [hR _ hPrime,primeBlockImplicitValue_at_width]
  simp only [unframe_pairWord,dropFrame_pairWord,ofBits,Nat.foldr_bit_bits]
  let ctx := primeBlockContext offset width i
  let r := polyBound 2 1 (false::ctx).length
  change primeBlockProductAtWidth (taggedFactorFamily (primeBlockFactorFamily E))
    (false::ctx) r p=_
  have hprod :
      (∏ n : Fin (2^r),taggedFactorFamily (primeBlockFactorFamily E)
        (Turing.MultiTapeTM.frame (false::ctx)++lowBits r n.val))=
      auxiliaryPrimeBlock (fun k => E (false::k.bits)) offset width i := by
    calc
      _ = ∏ n : Fin (2^r),primeBlockFactorFamily E
          (Turing.MultiTapeTM.frame ctx++lowBits r n.val) := by
        apply Finset.prod_congr rfl
        intro n hn
        exact primeBlockTagged_original _ ctx _
      _ = _ := primeBlockFactorFamily_product E offset width i r
        (primeBlockContext_width_bound offset width i)
  unfold primeBlockProductAtWidth
  exact congrArg (fun v : ℕ => v%p) hprod

end APSCounting893.Main
end Component_32

section Component_33
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main

lemma crtOddPrimeModuli_mem {B p : ℕ} :
    p ∈ crtOddPrimeModuli B ↔ p ≤ B ∧ p.Prime ∧ p≠2 := by
  simp only [crtOddPrimeModuli,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]

lemma crtOddPrimeCofactor_zero (B : ℕ) : crtOddPrimeCofactor B 0=crtOddPrimeProduct B := by
  unfold crtOddPrimeCofactor crtOddPrimeProduct
  rw [Finset.erase_eq_of_notMem]
  intro h
  exact (show ¬Nat.Prime 0 by decide) (crtOddPrimeModuli_mem.mp h).2.1

lemma crtOddPrimeCofactor_identity {B p : ℕ} (hp : p ∈ crtOddPrimeModuli B) :
    p*crtOddPrimeCofactor B p=crtOddPrimeProduct B :=
  Finset.mul_prod_erase (crtOddPrimeModuli B) (fun q => q) hp

lemma crtOddPrimeCofactor_coprime (B p : ℕ) (hp : p.Prime) :
    p.Coprime (crtOddPrimeCofactor B p) := by
  unfold crtOddPrimeCofactor
  apply Nat.Coprime.prod_right
  intro q hq
  obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hq
  have hqp := (crtOddPrimeModuli_mem.mp hmem).2.1
  apply hp.coprime_iff_not_dvd.mpr
  intro hdvd
  have he : p=q := (hqp.eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one
  exact hne he.symm

lemma crtOddPrimeProduct_large (H : ℕ) :
    2^H ≤ crtOddPrimeProduct (crtPrimeGrid H) := by
  have hc : H ≤ (crtOddPrimeModuli (crtPrimeGrid H)).card := by
    simpa only [crtOddPrimeModuli,crtPrimeGrid,oddPrimeCount] using polynomial_odd_prime_supply H
  apply (Nat.pow_le_pow_right (by decide) hc).trans
  unfold crtOddPrimeProduct
  have hh := Finset.prod_le_prod' (s:=crtOddPrimeModuli (crtPrimeGrid H))
    (f:=fun _ => (2 : ℕ)) (g:=fun p => p)
    (fun p hp => (crtOddPrimeModuli_mem.mp hp).2.1.two_le)
  simpa only [Finset.prod_const] using hh

end APSCounting893.Main
end Component_33

section Component_34
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
open Turing.MultiTapeTM Cslib.BitString

lemma finite_prime_cofactor_product (B e N : ℕ) (hB : B < N) :
    (∏ i : Fin N,if i.val.Prime ∧ i.val≠2 ∧ i.val ≤ B ∧ i.val≠e then i.val else 1)=
      crtOddPrimeCofactor B e := by
  classical
  change (∏ i : Fin N,(fun q : ℕ => if q.Prime ∧ q≠2 ∧ q ≤ B ∧ q≠e then q else 1) i.val)=_
  rw [Fin.prod_univ_eq_prod_range
    (fun q : ℕ => if q.Prime ∧ q≠2 ∧ q ≤ B ∧ q≠e then q else 1) N]
  rw [←Finset.prod_filter]
  have hs : (Finset.range N).filter (fun q => q.Prime ∧ q≠2 ∧ q ≤ B ∧ q≠e)=
      (crtOddPrimeModuli B).erase e := by
    ext q
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_erase,crtOddPrimeModuli,
      Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]
    constructor
    · rintro ⟨hN,hp,h2,hqB,hqe⟩
      exact ⟨hqe,hqB,hp,h2⟩
    · rintro ⟨hqe,hqB,hp,h2⟩
      exact ⟨by omega,hp,h2,hqB,hqe⟩
  rw [hs]
  rfl

lemma tagged_prime_factor_spec (F : Word → ℕ) (B e : ℕ) (i : Word) :
    taggedFactorFamily F (Turing.MultiTapeTM.frame (true::false::pairWord B.bits e.bits)++i)=
      if (ofBits i).Prime ∧ ofBits i≠2 ∧ ofBits i ≤ B ∧ ofBits i≠e then ofBits i else 1 := by
  classical
  have hbits (k : ℕ) : ofBits k.bits=k := Nat.foldr_bit_bits k
  simp only [taggedFactorFamily,taggedFactorPayload,taggedFactorPrimeAllowed,
    unframe_frame_append,dropFrame_frame_append,List.headD_cons,ite_true,Bool.false_eq_true,
    ite_false,List.tail_cons,unframe_pairWord,dropFrame_pairWord,hbits]

lemma primeFactorContext_width_bound (B e : ℕ) :
    B < 2^polyBound 2 1 (true::false::pairWord B.bits e.bits).length := by
  have hlen := length_unframe_add_dropFrame_le (pairWord B.bits e.bits)
  rw [unframe_pairWord,dropFrame_pairWord] at hlen
  have hB : B < 2^B.bits.length := by
    simpa only [Nat.foldr_bit_bits] using Nat.foldr_bit_lt B.bits
  apply hB.trans_le
  apply Nat.pow_le_pow_right (by decide)
  simp only [polyBound,pow_one,List.length_cons]
  omega

end APSCounting893.Main
end Component_34

section Component_35
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
open Turing.MultiTapeTM Cslib.BitString

lemma primeCofactor_residue_spec (F R : Word → ℕ)
    (hR : ∀ base : Word,(ofBits (Turing.MultiTapeTM.dropFrame base)).Prime →
      R base=implicitPrimeProductValue (taggedFactorFamily F) 2 1 base)
    (B e p : ℕ) (hp : p.Prime) :
    R (pairWord (true::false::pairWord B.bits e.bits) p.bits)=crtOddPrimeCofactor B e%p := by
  have hPrime : (ofBits (Turing.MultiTapeTM.dropFrame
      (pairWord (true::false::pairWord B.bits e.bits) p.bits))).Prime := by
    simpa only [dropFrame_pairWord,ofBits,Nat.foldr_bit_bits] using hp
  rw [hR _ hPrime,primeBlockImplicitValue_at_width]
  simp only [unframe_pairWord,dropFrame_pairWord,ofBits,Nat.foldr_bit_bits]
  let ctx := true::false::pairWord B.bits e.bits
  let r := polyBound 2 1 ctx.length
  change primeBlockProductAtWidth (taggedFactorFamily F) ctx r p=_
  have hprod : (∏ n : Fin (2^r),taggedFactorFamily F
      (Turing.MultiTapeTM.frame ctx++lowBits r n.val))=crtOddPrimeCofactor B e := by
    calc
      _ = ∏ n : Fin (2^r),if n.val.Prime ∧ n.val≠2 ∧ n.val ≤ B ∧ n.val≠e
          then n.val else 1 := by
        apply Finset.prod_congr rfl
        intro n hn
        rw [tagged_prime_factor_spec]
        simp only [ofBits_eq_lsbValue,lsbValue_lowBits n.isLt]
      _ = _ := finite_prime_cofactor_product B e (2^r) (primeFactorContext_width_bound B e)
  unfold primeBlockProductAtWidth
  exact congrArg (fun v : ℕ => v%p) hprod

lemma pointValue_residue_spec (F R : Word → ℕ)
    (hR : ∀ base : Word,(ofBits (Turing.MultiTapeTM.dropFrame base)).Prime →
      R base=implicitPrimeProductValue (taggedFactorFamily (pointValueFactor F)) 2 1 base)
    (x : Word) (p : ℕ) (hp : p.Prime) :
    R (pairWord (false::x) p.bits)=F x%p := by
  have hPrime : (ofBits (Turing.MultiTapeTM.dropFrame (pairWord (false::x) p.bits))).Prime := by
    simpa only [dropFrame_pairWord,ofBits,Nat.foldr_bit_bits] using hp
  rw [hR _ hPrime,primeBlockImplicitValue_at_width]
  simp only [unframe_pairWord,dropFrame_pairWord,ofBits,Nat.foldr_bit_bits]
  let r := polyBound 2 1 (false::x).length
  change primeBlockProductAtWidth (taggedFactorFamily (pointValueFactor F)) (false::x) r p=_
  have hprod : (∏ n : Fin (2^r),taggedFactorFamily (pointValueFactor F)
      (Turing.MultiTapeTM.frame (false::x)++lowBits r n.val))=F x := by
    calc
      _ = ∏ n : Fin (2^r),pointValueFactor F (Turing.MultiTapeTM.frame x++lowBits r n.val) := by
        apply Finset.prod_congr rfl
        intro n hn
        exact primeBlockTagged_original _ x _
      _ = _ := pointValueFactor_product F x r
  unfold primeBlockProductAtWidth
  exact congrArg (fun v : ℕ => v%p) hprod

end APSCounting893.Main
end Component_35

section Component_36
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def crtPrimeIndicatorDomain (t : ℕ × ℕ) : Word :=
  true::carriedFactorBitDomain (boundedOddPrimeBitQuery t.1 t.2)

lemma native_crtPrimeIndicatorDomain : ComputableTidilyInPolyTime crtPrimeIndicatorDomain
    (encPair encNat encNat) encBits := by
  have hctx := bitsCons (const true) (bitsCons (const true) native_boundedOddPrimeBitQuery)
  have hcopy := bitsAppend ((bitsFrame encBits).comp hctx) (const (2 : ℕ).bits)
  exact (bitsCons (const true) hcopy).of_enc_eq
    (fun t => by unfold crtPrimeIndicatorDomain carriedFactorBitDomain;rfl)

lemma short_prime_basis_oracle_proof (C : Word → ℕ) (j a b : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage C))
    (hC : ∀ x,(C x).bits.length ≤ polyBound a b x.length) :
    ∃ (H : Word → ℕ) (deltaP : ℕ × ℕ → Word),
      AtCHLevel (j+65) (NaturalGraphLanguage H) ∧
      (∀ x,(H x).bits.length ≤ polyBound (1+a) (max 1 b) x.length) ∧
      (∀ x,H (false::x)=C x) ∧
      (∀ B e p : ℕ,p.Prime →
        H (true::pairWord (true::false::pairWord B.bits e.bits) p.bits)=
          crtOddPrimeCofactor B e%p) ∧
      ComputableTidilyInPolyTime deltaP (encPair encNat encNat) encBits ∧
      (∀ B p : ℕ,H (deltaP (B,p))=
        if p.Prime ∧ p≠2 ∧ p ≤ B then 1 else 0) := by
  classical
  have hCB := hG.short_graph_bits a b hC
  have hTB : AtCHLevel (j+7) (NaturalBitLanguage (taggedFactorFamily C)) := by
    simpa only [Nat.add_assoc] using hCB.tagged_factor_family_bits
  have hCH : ∀ x,(C x).bits.length ≤ 2^polyBound a b x.length :=
    fun x => (hC x).trans Nat.lt_two_pow_self.le
  have hTH := taggedFactorFamily_exponential_height C a b hCH
  obtain ⟨R,hRG,hR,hCorrect,hCopy⟩ := tagged_prime_product_oracle (taggedFactorFamily C)
    (j+7) 2 1 (a*3^b+2) (b+1) hTH hTB
  have hRG' : AtCHLevel (j+62) (NaturalGraphLanguage R) := by
    simpa only [Nat.add_assoc] using hRG
  have hRshort : ∀ x,(R x).bits.length ≤ polyBound 1 1 x.length := by
    simpa only [polyBound,pow_one,one_mul] using hR
  let deltaR : Word → Word := fun q => (originalBitCarrierDomain q).tail
  have hDR : ComputableTidilyInPolyTime deltaR encBits encBits :=
    bitsTail.comp native_originalBitCarrierDomain
  have hOld : ∀ x k,R (deltaR (naturalBitQuery x k))=
      if (C x).testBit k then 1 else 0 := by
    intro x k
    exact originalBitCarrier_correct C (fun q => R q.tail) R (fun _ => rfl) hCopy x k
  obtain ⟨H,hHG,hHS,hHR,hHC⟩ := short_oracle_extension R C (j+62) a b 1 1 hRG'
    hRshort hC deltaR hDR hOld
  refine ⟨H,crtPrimeIndicatorDomain,?_,hHS,hHC,?_,native_crtPrimeIndicatorDomain,?_⟩
  · simpa only [Nat.add_assoc] using hHG
  · intro B e p hp
    rw [hHR]
    exact primeCofactor_residue_spec (taggedFactorFamily C) R hCorrect B e p hp
  · intro B p
    unfold crtPrimeIndicatorDomain
    rw [hHR]
    have he := boundedOddPrimeBitQuery_correct C B p
    by_cases h : p.Prime ∧ p≠2 ∧ p ≤ B
    · rw [if_pos h]
      exact (hCopy _).1 (he.mpr h)
    · rw [if_neg h]
      exact (hCopy _).2 (fun hh => h (he.mp hh))

end APSCounting893.Main
end Component_36

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution (C : Word → ℕ) (j a b : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage C))
    (hC : ∀ x,(C x).bits.length ≤ polyBound a b x.length) :
    ∃ (H : Word → ℕ) (deltaP : ℕ × ℕ → Word),
      AtCHLevel (j+65) (NaturalGraphLanguage H) ∧
      (∀ x,(H x).bits.length ≤ polyBound (1+a) (max 1 b) x.length) ∧
      (∀ x,H (false::x)=C x) ∧
      (∀ B e p : ℕ,p.Prime →
        H (true::pairWord (true::false::pairWord B.bits e.bits) p.bits)=
          crtOddPrimeCofactor B e%p) ∧
      ComputableTidilyInPolyTime deltaP (encPair encNat encNat) encBits ∧
      (∀ B p : ℕ,H (deltaP (B,p))=
        if p.Prime ∧ p≠2 ∧ p ≤ B then 1 else 0) := by
  exact short_prime_basis_oracle_proof C j a b hG hC
