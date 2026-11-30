-- Prove2me | solution 1 for APSCounting893.Main.uniform_compact_number_field_aps_in_ch
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T17:06:21.748153+00:00
-- url     : https://prove2.me/submissions/d0c5a3ce-ed27-4752-a236-8d67c1469c5b

import Definitions.hex_de.hex_d2.Def_APSCounting893_Main_CircuitInputOutputs
import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_77.hex_04.Def_APSCounting893_Main_CoefficientLiftCircuitBuilder
import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_12.hex_08.Def_APSCounting893_Main_ModularJacobianComputation
import Definitions.hex_55.hex_cc.Def_APSCounting893_Main_NumberFieldReductionCircuit
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_f6.hex_ad.Def_APSCounting893_Main_RationalAffineSparse
import Definitions.hex_10.hex_46.Def_APSCounting893_Main_WeightedParameterCircuitBuilder
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_5b.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Iteration
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Theorems.hex_f6.hex_74.Thm_APSCounting893_Main_aps_rational_in_counting_hierarchy
import Theorems.hex_63.hex_9f.Thm_APSCounting893_Main_bounded_majority_oracle_pp
import Theorems.hex_6d.hex_51.Thm_APSCounting893_Main_counting_hierarchy_intersection
import Theorems.hex_02.hex_a0.Thm_APSCounting893_Main_native_polynomial_oracle_preimage
import Theorems.hex_50.hex_2a.Thm_APSCounting893_Main_number_field_rational_circuit_reduction
import Theorems.hex_3e.hex_ff.Thm_APSCounting893_Main_stack_program_polynomial_simulation
import Theorems.hex_14.hex_f2.Thm_APSCounting893_Main_uniform_circuit_composition_encoding
import Theorems.hex_62.hex_f7.Thm_APSCounting893_Main_uniform_coefficient_lift_circuit_encoding
import Theorems.hex_98.hex_79.Thm_APSCounting893_Main_uniform_sparse_circuit_encoding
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
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decodeSignedNat : ComputableTidilyInPolyTime decodeSignedNat encBits
    (encOption (encPair (encPair encBool encNat) encBits)) := by
  have htail:=bitsDropWithInput (id' (encIn:=encBits)) (const 1)
  have hvalue:=native_decodeNat.comp htail
  have hword:=fst encBits (encPair encNat encBits)
  have hparsed:=snd encBits (encPair encNat encBits)
  have hsign:=bitsGetDWithInput hword (const 0) false
  have hnumber:=(fst encNat encBits).comp hparsed
  have hrest:=(snd encNat encBits).comp hparsed
  have hbody:=(optionSome (encPair (encPair encBool encNat) encBits)).comp ((hsign.prod hnumber).prod hrest)
  have hh:=optionElimWithInput (body:=fun (w : Word) (p : ℕ × Word)=>some ((w.getD 0 false,p.1),p.2))
    hvalue (const (none : Option ((Bool × ℕ) × Word))) hbody
  apply hh.of_enc_eq
  intro w
  unfold decodeSignedNat
  dsimp only [Function.comp_apply]
  cases decodeNat (w.drop 1) <;> rfl

lemma decodeSignedNat_encodeInt (z : ℤ) (rest : Word) :
    decodeSignedNat (encodeInt z++rest)=some ((decide (z<0),z.natAbs),rest) := by
  simp [decodeSignedNat,encodeInt,decodeNat_code]

end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decoderBind {α β : Type} (encA : α ↪ Word) (encB : β ↪ Word)
    (da : Word → Option (α × Word)) (db : α → Word → Option (β × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits)))
    (hb : ComputableTidilyInPolyTime (fun p : α × Word=>db p.1 p.2)
      (encPair encA encBits) (encOption (encPair encB encBits))) :
    ComputableTidilyInPolyTime (decoderBind da db) encBits (encOption (encPair encB encBits)) := by
  have hbody:=hb.comp (snd encBits (encPair encA encBits))
  exact optionElimWithInput (body:=fun (_ : Word) (p : α × Word)=>db p.1 p.2)
    ha (const (none : Option (β × Word))) hbody


lemma native_decoderPair {α β : Type} (encA : α ↪ Word) (encB : β ↪ Word)
    (da : Word → Option (α × Word)) (db : Word → Option (β × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits)))
    (hb : ComputableTidilyInPolyTime db encBits (encOption (encPair encB encBits))) :
    ComputableTidilyInPolyTime (decoderPair da db) encBits (encOption (encPair (encPair encA encB) encBits)) := by
  have hvalue:=hb.comp (snd encA encBits)
  have hsaved:=fst (encPair encA encBits) (encPair encB encBits)
  have hparsed:=snd (encPair encA encBits) (encPair encB encBits)
  have hleft:=(fst encA encBits).comp hsaved
  have hright:=(fst encB encBits).comp hparsed
  have hrest:=(snd encB encBits).comp hparsed
  have hsome:=(optionSome (encPair (encPair encA encB) encBits)).comp ((hleft.prod hright).prod hrest)
  have hinner:=optionElimWithInput
    (body:=fun (saved : α × Word) (p : β × Word)=>some ((saved.1,p.1),p.2))
    hvalue (const (none : Option ((α × β) × Word))) hsome
  exact native_decoderBind encA (encPair encA encB) da _ ha hinner

lemma decoderPair_success {α β : Type} (da : Word → Option (α × Word))
    (db : Word → Option (β × Word)) (w rest rest' : Word) (a : α) (b : β)
    (ha : da w=some (a,rest)) (hb : db rest=some (b,rest')) :
    decoderPair da db w=some ((a,b),rest') := by
  simp [decoderPair,decoderBind,ha,hb]

end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decodeRawRational : ComputableTidilyInPolyTime decodeRawRational encBits
    (encOption (encPair (encPair (encPair encBool encNat) encNat) encBits)) :=
  native_decoderPair (encPair encBool encNat) encNat decodeSignedNat decodeNat native_decodeSignedNat native_decodeNat

lemma decodeRawRational_encodeRat (q : ℚ) (rest : Word) :
    decodeRawRational (encodeRat q++rest)=some (((decide (q.num<0),q.num.natAbs),q.den),rest) := by
  apply decoderPair_success decodeSignedNat decodeNat _ (encodeNat q.den++rest) rest _ _
  · simpa [encodeRat,List.append_assoc] using decodeSignedNat_encodeInt q.num (encodeNat q.den++rest)
  · exact decodeNat_code q.den rest

end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decoderManyStep {α : Type} (encA : α ↪ Word)
    (da : Word → Option (α × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits))) :
    ComputableTidilyInPolyTime
      (fun p : (ℕ × Word) × ManyState α => decoderManyStep da p.1 p.2)
      (encPair (encPair encNat encBits) (encOption (encPair (encList encA) encBits)))
      (encOption (encPair (encList encA) encBits)) := by
  let encI := encPair encNat encBits
  let encS := encPair (encList encA) encBits
  have hi := (fst (encPair encI (encOption encS)) encS).fst'
  have hs := snd (encPair encI (encOption encS)) encS
  have hacc := hs.fst'
  have hcursor := hs.snd'
  have hcount := hi.fst'
  have hlimit := length_bits.comp hi.snd'
  have hparse := ha.comp (bitsTakeWithInput hcursor hlimit)
  have hsaved := fst (encPair (encPair encI (encOption encS)) encS) (encPair encA encBits)
  have hparsed := snd (encPair (encPair encI (encOption encS)) encS) (encPair encA encBits)
  have hnewacc := cons' hparsed.fst' (hacc.comp hsaved)
  have hnew := (optionSome encS).comp (hnewacc.prod hparsed.snd')
  have hbody := optionElimWithInput
    (body := fun (saved : ((ℕ × Word) × ManyState α) × (List α × Word))
      (p : α × Word) => some (p.1 :: saved.2.1,p.2))
    hparse (const (none : ManyState α)) hnew
  have hguard := decide_eq' (unary_to_binary.comp ((length_list encA).comp hacc)) hcount
  have hkeep := (optionSome encS).comp hs
  have hinner := hguard.ite_decide hkeep hbody
  exact optionElimWithInput
    (body := fun (p : (ℕ × Word) × ManyState α) (s : List α × Word) =>
      if s.1.length = p.1.1 then some s
      else (da (s.2.take p.1.2.length)).elim none fun q => some (q.1 :: s.1,q.2))
    (snd encI (encOption encS)) (const (none : ManyState α)) hinner

end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma decoderManyStep_growth {α : Type} (encA : α ↪ Word)
    (da : Word → Option (α × Word)) (c d : ℕ)
    (hsize : ∀ w, (encOption (encPair encA encBits) (da w)).length ≤ c*(w.length+1)^d)
    (input : ℕ × Word) (state : ManyState α) :
    (encOption (encPair (encList encA) encBits) (decoderManyStep da input state)).length ≤
      (encOption (encPair (encList encA) encBits) state).length +
        2*c*(input.2.length+1)^d := by
  cases state with
  | none => simp [decoderManyStep]
  | some s =>
    unfold decoderManyStep
    simp only [Option.elim_some]
    split
    · omega
    · have h := hsize (s.2.take input.2.length)
      have hlen : (s.2.take input.2.length).length+1 ≤ input.2.length+1 := by
        simp only [List.length_take]; omega
      have hp : c*((s.2.take input.2.length).length+1)^d ≤ c*(input.2.length+1)^d :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlen d)
      cases hd : da (s.2.take input.2.length) with
      | none => simp
      | some p =>
        rw [hd] at h
        simp only [Option.elim_some,encOption_some,List.length_cons,length_encPair,
          encList_cons,List.length_append,length_frame,encBits_apply] at h ⊢
        simp only [Nat.mul_assoc] at *
        omega

lemma native_decoderManyLoop {α : Type} (encA : α ↪ Word)
    (da : Word → Option (α × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits))) :
    ComputableTidilyInPolyTime (decoderManyLoop da) (encPair encNat encBits)
      (encOption (encPair (encList encA) encBits)) := by
  obtain ⟨c,d,hsize⟩ := ha.polyBounded_length.exists_le
  let encI := encPair encNat encBits
  let encS := encPair (encList encA) encBits
  have hcount := length_bits.comp (snd encNat encBits)
  have hinit := (optionSome encS).comp ((const ([] : List α)).prod (snd encNat encBits))
  apply iterateWithInput_of_bounded_growth hcount hinit (native_decoderManyStep encA da ha)
  refine ⟨PolyBounded.of_forall_le (2*c) d ?_,decoderManyStep_growth encA da c d ?_⟩
  · intro input
    have hlen := length_le_encPair_right encNat encBits input
    simp only [encBits_apply] at hlen
    exact Nat.mul_le_mul_left (2*c) (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) d)
  · simpa only [encBits_apply] using hsize

end APSCounting893.Main
end Component_8

section Component_9
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decoderMany {α : Type} (encA : α ↪ Word)
    (da : Word → Option (α × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits))) :
    ComputableTidilyInPolyTime (decoderMany da) (encPair encNat encBits)
      (encOption (encPair (encList encA) encBits)) := by
  let encI := encPair encNat encBits
  let encS := encPair (encList encA) encBits
  have hi := fst encI encS
  have hs := snd encI encS
  have hguard := decide_eq' (unary_to_binary.comp ((length_list encA).comp hs.fst')) hi.fst'
  have hreverse := (listReverse encA).comp hs.fst'
  have hsome := (optionSome encS).comp (hreverse.prod hs.snd')
  have hbody := hguard.ite_decide hsome (const (none : ManyState α))
  exact optionElimWithInput
    (body := fun (p : ℕ × Word) (s : List α × Word) =>
      if s.1.length = p.1 then some (s.1.reverse,s.2) else none)
    (native_decoderManyLoop encA da ha) (const (none : ManyState α)) hbody

lemma native_decoderMap {α β : Type} (encA : α ↪ Word) (encB : β ↪ Word)
    (f : α → β) (da : Word → Option (α × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits)))
    (hf : ComputableTidilyInPolyTime f encA encB) :
    ComputableTidilyInPolyTime (decoderMap f da) encBits (encOption (encPair encB encBits)) := by
  have hp := snd encBits (encPair encA encBits)
  have hbody := (optionSome (encPair encB encBits)).comp ((hf.comp hp.fst').prod hp.snd')
  have hh := optionElimWithInput
    (body := fun (_ : Word) (p : α × Word) => some (f p.1,p.2))
    ha (const (none : Option (β × Word))) hbody
  apply hh.of_enc_eq
  intro w
  unfold decoderMap
  cases da w <;> rfl

end APSCounting893.Main
end Component_9

section Component_10
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decoderWith {α β γ : Type} (encA : α ↪ Word) (encB : β ↪ Word)
    (encC : γ ↪ Word) (da : Word → Option (β × Word)) (f : α → β → γ)
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encB encBits)))
    (hf : ComputableTidilyInPolyTime (fun p : α × β => f p.1 p.2) (encPair encA encB) encC) :
    ComputableTidilyInPolyTime (decoderWith da f) (encPair encA encBits)
      (encOption (encPair encC encBits)) := by
  have hparse := ha.comp (snd encA encBits)
  have hs := fst (encPair encA encBits) (encPair encB encBits)
  have hp := snd (encPair encA encBits) (encPair encB encBits)
  have hv := hf.comp (hs.fst'.prod hp.fst')
  have hsome := (optionSome (encPair encC encBits)).comp (hv.prod hp.snd')
  have hh := optionElimWithInput
    (body := fun (saved : α × Word) (q : β × Word) => some (f saved.1 q.1,q.2))
    hparse (const (none : Option (γ × Word))) hsome
  apply hh.of_enc_eq
  intro p
  unfold decoderWith
  dsimp only [Function.comp_apply]
  cases da p.2 <;> rfl

lemma native_decoderList {α : Type} (encA : α ↪ Word) (da : Word → Option (α × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits))) :
    ComputableTidilyInPolyTime (decoderList da) encBits
      (encOption (encPair (encList encA) encBits)) :=
  native_decoderBind encNat (encList encA) decodeNat _ native_decodeNat (native_decoderMany encA da ha)

end APSCounting893.Main
end Component_10

section Component_11
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM

end APSCounting893.Main
end Component_11

section Component_12
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_rawVariable : ComputableTidilyInPolyTime rawVariable encNat encRawGate := by
  exact (const 0).prod ((id' (encIn:=encNat)).prod ((const 0).prod (const false)))

lemma native_rawConstant : ComputableTidilyInPolyTime rawConstant
    (encPair (encPair encBool encNat) encNat) encRawGate := by
  have hi := id' (encIn:=encPair (encPair encBool encNat) encNat)
  exact (const 1).prod (hi.fst'.snd'.prod (hi.snd'.prod hi.fst'.fst'))

lemma native_rawOperation : ComputableTidilyInPolyTime
    (fun p : ℕ × (ℕ × ℕ) => rawOperation p.1 p.2)
    (encPair encNat (encPair encNat encNat)) encRawGate := by
  have hi := id' (encIn:=encPair encNat (encPair encNat encNat))
  exact hi.fst'.prod (hi.snd'.fst'.prod (hi.snd'.snd'.prod (const false)))

lemma native_decodeRawConstantBody : ComputableTidilyInPolyTime decodeRawConstantBody
    (encPair encNat encBits) (encOption (encPair encRawGate encBits)) := by
  have hn := fst encNat encBits
  have hw := snd encNat encBits
  have hzero := decide_eq' hn (const 0)
  have hone := decide_eq' hn (const 1)
  have hz := (optionSome (encPair encRawGate encBits)).comp
    ((const (rawConstant ((false,0),1))).prod hw)
  have hr := (native_decoderMap _ _ rawConstant decodeRawRational
    native_decodeRawRational native_rawConstant).comp hw
  exact hzero.ite_decide hz (hone.ite_decide hr (const none))

lemma native_decodeRawConstant : ComputableTidilyInPolyTime decodeRawConstant encBits
    (encOption (encPair encRawGate encBits)) :=
  native_decoderBind encNat encRawGate decodeNat _ native_decodeNat native_decodeRawConstantBody

lemma native_decodeRawGateBody : ComputableTidilyInPolyTime decodeRawGateBody
    (encPair encNat encBits) (encOption (encPair encRawGate encBits)) := by
  have hn := fst encNat encBits
  have hw := snd encNat encBits
  have hzero := decide_eq' hn (const 0)
  have hone := decide_eq' hn (const 1)
  have hsmall := binary_le' hn (const 5)
  have hv := (native_decoderMap encNat encRawGate rawVariable decodeNat
    native_decodeNat native_rawVariable).comp hw
  have hc := native_decodeRawConstant.comp hw
  have hop := native_decoderWith encNat (encPair encNat encNat) encRawGate
    (decoderPair decodeNat decodeNat) rawOperation
    (native_decoderPair encNat encNat decodeNat decodeNat native_decodeNat native_decodeNat)
    native_rawOperation
  exact hzero.ite_decide hv (hone.ite_decide hc (hsmall.ite_decide hop (const none)))

lemma native_decodeRawGate : ComputableTidilyInPolyTime decodeRawGate encBits
    (encOption (encPair encRawGate encBits)) :=
  native_decoderBind encNat encRawGate decodeNat _ native_decodeNat native_decodeRawGateBody

lemma native_decodeRawCircuit : ComputableTidilyInPolyTime decodeRawCircuit encBits
    (encOption (encPair encRawCircuit encBits)) :=
  native_decoderPair encNat (encPair (encList encRawGate) (encList encNat)) decodeNat _
    native_decodeNat
    (native_decoderPair (encList encRawGate) (encList encNat) _ _
      (native_decoderList encRawGate decodeRawGate native_decodeRawGate)
      (native_decoderList encNat decodeNat native_decodeNat))

end APSCounting893.Main
end Component_12

section Component_13
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace APSCounting893.Main

lemma decoderManyStep_idle {α : Type} (da : Word → Option (α × Word)) (input : ℕ × Word)
    (acc : List α) (rest : Word) (h : acc.length = input.1) :
    decoderManyStep da input (some (acc,rest)) = some (acc,rest) := by
  simp [decoderManyStep,h]

lemma decoderManyStep_steps {α : Type} (da : Word → Option (α × Word))
    (encode : α → Word)
    (hparse : ∀ a rest, da (encode a ++ rest) = some (a,rest))
    (hpos : ∀ a, 0 < (encode a).length)
    (xs acc : List α) (rest : Word) (limit : Word)
    (hlen : (xs.flatMap encode ++ rest).length ≤ limit.length) :
    (decoderManyStep da (acc.length+xs.length,limit))^[xs.length]
      (some (acc,xs.flatMap encode ++ rest)) = some (xs.reverse ++ acc,rest) := by
  induction xs generalizing acc with
  | nil => simp
  | cons a xs ih =>
    rw [List.length_cons,Function.iterate_succ_apply]
    have hne : acc.length ≠ acc.length+(a::xs).length := by simp
    have htake : ((a::xs).flatMap encode ++ rest).take limit.length =
        (a::xs).flatMap encode ++ rest := List.take_of_length_le hlen
    have hstep : decoderManyStep da (acc.length+(a::xs).length,limit)
        (some (acc,(a::xs).flatMap encode ++ rest)) =
        some (a::acc,xs.flatMap encode ++ rest) := by
      simp only [decoderManyStep,Option.elim_some,if_neg hne]
      rw [htake]
      simp [List.flatMap_cons,List.append_assoc,hparse]
    have hstep' := hstep
    simp only [List.length_cons] at hstep'
    rw [hstep']
    have hlen' : (xs.flatMap encode ++ rest).length ≤ limit.length := by
      simp only [List.flatMap_cons,List.length_append] at hlen ⊢
      omega
    have heq : acc.length+(xs.length+1)=(a::acc).length+xs.length := by simp; omega
    simp only [heq]
    rw [ih (a::acc) hlen']
    simp [List.reverse_cons,List.append_assoc]

lemma decoderMany_code {α : Type} (da : Word → Option (α × Word)) (encode : α → Word)
    (hparse : ∀ a rest, da (encode a ++ rest) = some (a,rest))
    (hpos : ∀ a, 0 < (encode a).length) (xs : List α) (rest : Word) :
    decoderMany da (xs.length,xs.flatMap encode ++ rest) = some (xs,rest) := by
  let w := xs.flatMap encode ++ rest
  have hxlen : xs.length ≤ w.length := by
    have hh : ∀ ys : List α, ys.length ≤ (ys.flatMap encode).length := by
      intro ys
      induction ys with
      | nil => simp
      | cons a ys ih =>
        have := hpos a
        simp only [List.length_cons,List.flatMap_cons,List.length_append]
        omega
    have := hh xs
    simp only [w,List.length_append]
    omega
  have hsteps := decoderManyStep_steps da encode hparse hpos xs [] rest w le_rfl
  simp only [List.length_nil,Nat.zero_add,List.append_nil] at hsteps
  have hidle := decoderManyStep_idle da (xs.length,w) xs.reverse rest (by simp)
  have hloop : decoderManyLoop da (xs.length,w)=some (xs.reverse,rest) := by
    unfold decoderManyLoop
    rw [show w.length=(w.length-xs.length)+xs.length by omega,Function.iterate_add_apply,hsteps]
    exact Function.iterate_fixed hidle _
  simp [decoderMany,w,hloop]

end APSCounting893.Main
end Component_13

section Component_14
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace APSCounting893.Main

lemma decodeRawConstant_empty (rest : Word) :
    decodeRawConstant (encodeList encodeRat [] ++ rest) =
      some (rawConstant ((false,0),1),rest) := by
  simp [decodeRawConstant,decoderBind,encodeList,decodeNat_code,decodeRawConstantBody]

lemma decodeRawConstant_singleton (q : ℚ) (rest : Word) :
    decodeRawConstant (encodeList encodeRat [q] ++ rest) =
      some (rawConstant ((decide (q.num<0),q.num.natAbs),q.den),rest) := by
  simp [decodeRawConstant,decoderBind,encodeList,List.append_assoc,decodeNat_code,
    decodeRawConstantBody,decoderMap,decodeRawRational_encodeRat]

lemma decodeRawGate_code {n : ℕ} (g : ArithmeticGate n)
    (hvalid : match g with | .constant cs => cs.length ≤ 1 | _ => True)
    (rest : Word) :
    decodeRawGate (g.encode ++ rest) = some (g.raw,rest) := by
  cases g with
  | «variable» i =>
    simp [ArithmeticGate.encode,ArithmeticGate.raw,decodeRawGate,decoderBind,
      List.append_assoc,decodeNat_code,decodeRawGateBody,decoderMap]
  | constant cs =>
    have hc : cs=[] ∨ ∃ q, cs=[q] := by
      cases cs with
      | nil => exact Or.inl rfl
      | cons q cs =>
        cases cs with
        | nil => exact Or.inr ⟨q,rfl⟩
        | cons q' cs => simp at hvalid
    rcases hc with rfl | ⟨q,rfl⟩
    · simp [ArithmeticGate.encode,ArithmeticGate.raw,decodeRawGate,decoderBind,
        List.append_assoc,decodeNat_code,decodeRawGateBody,decodeRawConstant_empty]
    · simp [ArithmeticGate.encode,ArithmeticGate.raw,decodeRawGate,decoderBind,
        List.append_assoc,decodeNat_code,decodeRawGateBody,decodeRawConstant_singleton]
  | add a b | sub a b | mul a b | div a b =>
    simp [ArithmeticGate.encode,ArithmeticGate.raw,decodeRawGate,decoderBind,
      List.append_assoc,decodeNat_code,decodeRawGateBody,decoderWith,decoderPair]

lemma arithmeticGate_encode_pos {n : ℕ} (g : ArithmeticGate n) : 0 < g.encode.length := by
  have h (k : ℕ) : 0 < (encodeNat k).length := by
    simp [encodeNat]
  cases g <;> simp only [ArithmeticGate.encode,List.length_append] <;> have := h 0 <;>
    simp only [encodeNat,List.length_append,List.length_replicate,List.length_cons,List.length_nil] <;> omega

end APSCounting893.Main
end Component_14

section Component_15
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace APSCounting893.Main

lemma decoderManyStep_mapped_steps {α β : Type} (da : Word → Option (α × Word))
    (encode : β → Word) (value : β → α)
    (xs : List β)
    (hparse : ∀ a ∈ xs, ∀ rest, da (encode a ++ rest) = some (value a,rest))
    (hpos : ∀ a ∈ xs, 0 < (encode a).length) (acc : List α) (rest : Word) (limit : Word)
    (hlen : (xs.flatMap encode ++ rest).length ≤ limit.length) :
    (decoderManyStep da (acc.length+xs.length,limit))^[xs.length]
      (some (acc,xs.flatMap encode ++ rest)) = some (xs.reverse.map value ++ acc,rest) := by
  induction xs generalizing acc with
  | nil => simp
  | cons a xs ih =>
    rw [List.length_cons,Function.iterate_succ_apply]
    have hne : acc.length ≠ acc.length+(a::xs).length := by simp
    have htake : ((a::xs).flatMap encode ++ rest).take limit.length =
        (a::xs).flatMap encode ++ rest := List.take_of_length_le hlen
    have hstep : decoderManyStep da (acc.length+(a::xs).length,limit)
        (some (acc,(a::xs).flatMap encode ++ rest)) =
        some (value a::acc,xs.flatMap encode ++ rest) := by
      simp only [decoderManyStep,Option.elim_some,if_neg hne]
      rw [htake]
      simp [List.flatMap_cons,List.append_assoc,hparse a (by simp)]
    have hstep' := hstep
    simp only [List.length_cons] at hstep'
    rw [hstep']
    have hlen' : (xs.flatMap encode ++ rest).length ≤ limit.length := by
      simp only [List.flatMap_cons,List.length_append] at hlen ⊢
      omega
    have heq : acc.length+(xs.length+1)=(value a::acc).length+xs.length := by simp; omega
    simp only [heq]
    rw [ih (fun b hb => hparse b (by simp [hb])) (fun b hb => hpos b (by simp [hb])) (value a::acc) hlen']
    simp [List.reverse_cons,List.append_assoc]


lemma decoderMany_mapped_code {α β : Type} (da : Word → Option (α × Word))
    (encode : β → Word) (value : β → α) (xs : List β)
    (hparse : ∀ a ∈ xs, ∀ rest, da (encode a ++ rest) = some (value a,rest))
    (hpos : ∀ a ∈ xs, 0 < (encode a).length) (rest : Word) :
    decoderMany da (xs.length,xs.flatMap encode ++ rest) = some (xs.map value,rest) := by
  let w := xs.flatMap encode ++ rest
  have hh : ∀ (ys : List β), (∀ a ∈ ys, 0 < (encode a).length) →
      ys.length ≤ (ys.flatMap encode).length := by
    intro ys hy
    induction ys with
    | nil => simp
    | cons a ys ih =>
      have ha := hy a (by simp)
      have hi := ih (fun b hb => hy b (by simp [hb]))
      simp only [List.length_cons,List.flatMap_cons,List.length_append]
      omega
  have hxlen : xs.length ≤ w.length := by
    have := hh xs hpos
    simp only [w,List.length_append]
    omega
  have hsteps := decoderManyStep_mapped_steps da encode value xs hparse hpos [] rest w le_rfl
  simp only [List.length_nil,Nat.zero_add,List.append_nil] at hsteps
  have hidle := decoderManyStep_idle da (xs.length,w) (xs.reverse.map value) rest (by simp)
  have hloop : decoderManyLoop da (xs.length,w)=some (xs.reverse.map value,rest) := by
    unfold decoderManyLoop
    rw [show w.length=(w.length-xs.length)+xs.length by omega,Function.iterate_add_apply,hsteps]
    exact Function.iterate_fixed hidle _
  simp [decoderMany,w,hloop,List.map_reverse]

lemma decoderList_mapped_code {α β : Type} (da : Word → Option (α × Word))
    (encode : β → Word) (value : β → α) (xs : List β)
    (hparse : ∀ a ∈ xs, ∀ rest, da (encode a ++ rest) = some (value a,rest))
    (hpos : ∀ a ∈ xs, 0 < (encode a).length) (rest : Word) :
    decoderList da (encodeList encode xs ++ rest) = some (xs.map value,rest) := by
  simp only [decoderList,decoderBind,encodeList,List.append_assoc,decodeNat_code,Option.elim_some]
  exact decoderMany_mapped_code da encode value xs hparse hpos rest

end APSCounting893.Main
end Component_15

section Component_16
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace APSCounting893.Main

lemma decodeRawCircuit_code {n : ℕ} (C : ArithmeticCircuit n)
    (hvalid : ValidCircuit .rational C) (rest : Word) :
    decodeRawCircuit (C.encode ++ rest) = some (C.raw,rest) := by
  have hgate : ∀ g ∈ C.gates, ∀ rest, decodeRawGate (g.encode++rest)=some (g.raw,rest) := by
    intro g hg rest
    apply decodeRawGate_code
    have hh := hvalid.1 g hg
    cases g with
    | constant cs => exact hh.1
    | «variable» i | add a b | sub a b | mul a b | div a b => trivial
  have hgs : ∀ rest, decoderList decodeRawGate (encodeList ArithmeticGate.encode C.gates++rest)=
      some (C.gates.map ArithmeticGate.raw,rest) := by
    intro rest
    exact decoderList_mapped_code decodeRawGate ArithmeticGate.encode ArithmeticGate.raw C.gates
      hgate (fun g _ => arithmeticGate_encode_pos g) rest
  have hos : ∀ rest, decoderList decodeNat (encodeList encodeNat C.outputs++rest)=
      some (C.outputs,rest) := by
    intro rest
    simpa using decoderList_mapped_code decodeNat encodeNat id C.outputs
      (fun a _ rest => decodeNat_code a rest)
      (fun a _ => by simp [encodeNat]) rest
  unfold decodeRawCircuit ArithmeticCircuit.encode ArithmeticCircuit.raw
  apply decoderPair_success decodeNat _ _
    (encodeList ArithmeticGate.encode C.gates ++ encodeList encodeNat C.outputs ++ rest) rest n (C.gates.map ArithmeticGate.raw,C.outputs)
  · simp [List.append_assoc,decodeNat_code]
  · apply decoderPair_success (decoderList decodeRawGate) (decoderList decodeNat) _
      (encodeList encodeNat C.outputs++rest) rest
      (C.gates.map ArithmeticGate.raw) C.outputs
    · simpa [List.append_assoc] using hgs (encodeList encodeNat C.outputs++rest)
    · exact hos rest

end APSCounting893.Main
end Component_16

section Component_17
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_encodeNat : ComputableTidilyInPolyTime encodeNat encNat encBits := by
  have hbits := natBits
  have hprefix := (bitsReplicate true).comp (length_bits.comp hbits)
  have hh := bitsAppend hprefix (bitsAppend (const [false]) hbits)
  apply hh.of_enc_eq
  intro n
  simp [encodeNat,Function.comp_def,List.append_assoc]

lemma native_encodeList {α : Type} (encA : α ↪ Word) (f : α → Word)
    (hf : ComputableTidilyInPolyTime f encA encBits) :
    ComputableTidilyInPolyTime (encodeList f) (encList encA) encBits := by
  have hcount := native_encodeNat.comp (unary_to_binary.comp (length_list encA))
  have hwords := map hf
  have hflat := bitsFlatten hwords
  have hh := bitsAppend hcount hflat
  apply hh.of_enc_eq
  intro xs
  simp only [encodeList,Function.comp_def,List.flatMap_def]

def encodeRawSigned (z : Bool × ℕ) : Word := z.1::encodeNat z.2

lemma native_encodeRawSigned : ComputableTidilyInPolyTime encodeRawSigned
    (encPair encBool encNat) encBits := by
  have hi := id' (encIn:=encPair encBool encNat)
  exact bitsCons hi.fst' (native_encodeNat.comp hi.snd')

def encodeRawAssignment (a : RawAssignment) : Word :=
  encodeList (fun e => encodeNat e.1++encodeRawSigned e.2) a

lemma native_encodeRawAssignment : ComputableTidilyInPolyTime encodeRawAssignment
    encRawAssignment encBits := by
  have hi := id' (encIn:=encPair encNat (encPair encBool encNat))
  exact native_encodeList _ _ (bitsAppend (native_encodeNat.comp hi.fst')
    (native_encodeRawSigned.comp hi.snd'))

lemma decodeSignedNat_raw_code (z : Bool × ℕ) (rest : Word) :
    decodeSignedNat (encodeRawSigned z++rest)=some (z,rest) := by
  rcases z with ⟨b,a⟩
  simp [decodeSignedNat,encodeRawSigned,decodeNat_code]

end APSCounting893.Main
end Component_17

section Component_18
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
def rawSignedInteger (r : Bool × ℕ) : ℤ:=if r.1 then -(r.2 : ℤ) else (r.2 : ℤ)
def rawSignedCanonical (r : Bool × ℕ) : Prop:=r.1=true → r.2≠0
def rawRationalCanonical (r : RawRational) : Prop:=
  0<r.2 ∧ Nat.Coprime r.1.2 r.2 ∧ rawSignedCanonical r.1
lemma raw_signed_integer_natAbs (r : Bool × ℕ) : (rawSignedInteger r).natAbs=r.2:=by
  rcases r with ⟨b,a⟩
  cases b <;> simp [rawSignedInteger]
lemma raw_signed_integer_sign (r : Bool × ℕ) (h : rawSignedCanonical r) :
    decide (rawSignedInteger r<0)=r.1 := by
  rcases r with ⟨b,a⟩
  cases b
  · simp [rawSignedInteger]
  · have ha : a≠0:=h rfl
    change decide (-(a : ℤ)<0)=true
    exact decide_eq_true (neg_neg_of_pos (by exact_mod_cast Nat.pos_of_ne_zero ha))
lemma raw_signed_integer_encode (r : Bool × ℕ) (h : rawSignedCanonical r) :
    encodeInt (rawSignedInteger r)=encodeRawSigned r := by
  simp only [encodeInt,encodeRawSigned,raw_signed_integer_natAbs,raw_signed_integer_sign r h]
lemma raw_signed_data_canonical (z : ℤ) : rawSignedCanonical (decide (z<0),z.natAbs) := by
  intro hz
  have hNeg : z<0:=of_decide_eq_true hz
  exact Int.natAbs_ne_zero.mpr hNeg.ne
lemma raw_rational_data_canonical (q : ℚ) :
    rawRationalCanonical ((decide (q.num<0),q.num.natAbs),q.den):=
  ⟨q.den_pos,q.reduced,raw_signed_data_canonical q.num⟩
def canonicalRawRationalValue (r : RawRational) (h : rawRationalCanonical r) : ℚ:=
  Rat.mk' (rawSignedInteger r.1) r.2 h.1.ne' (by rw [raw_signed_integer_natAbs];exact h.2.1)
lemma canonical_raw_rational_value_code (r : RawRational) (h : rawRationalCanonical r) :
    encodeRat (canonicalRawRationalValue r h)=encodeRawSigned r.1++encodeNat r.2 := by
  change encodeInt (rawSignedInteger r.1)++encodeNat r.2=_
  rw [raw_signed_integer_encode r.1 h.2.2]
end APSCounting893.Main
end Component_18

section Component_19
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
abbrev FullRawGate:=ℕ × (ℕ × (ℕ × List RawRational))
def encFullRawRational : RawRational ↪ Word:=encPair (encPair encBool encNat) encNat
def encFullRawGate : FullRawGate ↪ Word:=
  encPair encNat (encPair encNat (encPair encNat (encList encFullRawRational)))
def fullRawVariable (i : ℕ) : FullRawGate:=(0,(i,(0,[])))
def fullRawConstant (cs : List RawRational) : FullRawGate:=(1,(0,(0,cs)))
def fullRawOperation (tag : ℕ) (ab : ℕ × ℕ) : FullRawGate:=(tag,(ab.1,(ab.2,[])))
def fullRawRationalWord (r : RawRational) : Word:=encodeRawSigned r.1++encodeNat r.2
def fullRawGateWord (g : FullRawGate) : Word:=
  encodeNat g.1++if g.1=0 then encodeNat g.2.1 else
    if g.1=1 then encodeList fullRawRationalWord g.2.2.2 else encodeNat g.2.1++encodeNat g.2.2.1
abbrev FullRawCircuit:=ℕ × (List FullRawGate × List ℕ)
def encFullRawCircuit : FullRawCircuit ↪ Word:=
  encPair encNat (encPair (encList encFullRawGate) (encList encNat))
def fullRawCircuitWord (C : FullRawCircuit) : Word:=
  encodeNat C.1++encodeList fullRawGateWord C.2.1++encodeList encodeNat C.2.2
abbrev FullRawSample:=FullRawCircuit × List (Bool × ℕ)
def encFullRawSample : FullRawSample ↪ Word:=encPair encFullRawCircuit (encList (encPair encBool encNat))
def fullRawSampleWord (s : FullRawSample) : Word:=
  fullRawCircuitWord s.1++encodeList encodeRawSigned s.2

def decodeFullRawGateBody (p : ℕ × Word) : Option (FullRawGate × Word):=
  if p.1=0 then decoderMap fullRawVariable decodeNat p.2 else
    if p.1=1 then decoderMap fullRawConstant (decoderList decodeRawRational) p.2 else
      if p.1≤4 then decoderWith (decoderPair decodeNat decodeNat) fullRawOperation p else none
def decodeFullRawGate : Word → Option (FullRawGate × Word):=
  decoderBind decodeNat (fun tag w=>decodeFullRawGateBody (tag,w))
def decodeFullRawCircuit : Word → Option (FullRawCircuit × Word):=
  decoderPair decodeNat (decoderPair (decoderList decodeFullRawGate) (decoderList decodeNat))
def decodeFullRawSample : Word → Option (FullRawSample × Word):=
  decoderPair decodeFullRawCircuit (decoderList decodeSignedNat)
def fullRawSampleData (w : Word) : FullRawSample:=
  ((decodeFullRawSample w).getD (((0,([],[])),[]),[])).1
end APSCounting893.Main
end Component_19

section Component_20
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_full_raw_rational_word :
    ComputableTidilyInPolyTime fullRawRationalWord encFullRawRational encBits:=by
  have hi:=id' (encIn:=encFullRawRational)
  exact bitsAppend (native_encodeRawSigned.comp hi.fst') (native_encodeNat.comp hi.snd')
lemma native_full_raw_gate_word :
    ComputableTidilyInPolyTime fullRawGateWord encFullRawGate encBits:=by
  have hi:=id' (encIn:=encFullRawGate)
  have hTag:=hi.fst'
  have hA:=native_encodeNat.comp hi.snd'.fst'
  have hB:=native_encodeNat.comp hi.snd'.snd'.fst'
  have hCS:=(native_encodeList encFullRawRational fullRawRationalWord native_full_raw_rational_word).comp hi.snd'.snd'.snd'
  exact bitsAppend (native_encodeNat.comp hTag)
    (ite_decide (decide_eq' hTag (const 0)) hA
      (ite_decide (decide_eq' hTag (const 1)) hCS (bitsAppend hA hB)))
lemma native_full_raw_circuit_word :
    ComputableTidilyInPolyTime fullRawCircuitWord encFullRawCircuit encBits:=by
  have hi:=id' (encIn:=encFullRawCircuit)
  exact bitsAppend (bitsAppend (native_encodeNat.comp hi.fst')
    ((native_encodeList encFullRawGate fullRawGateWord native_full_raw_gate_word).comp hi.snd'.fst'))
    ((native_encodeList encNat encodeNat native_encodeNat).comp hi.snd'.snd')
lemma native_full_raw_sample_word :
    ComputableTidilyInPolyTime fullRawSampleWord encFullRawSample encBits:=by
  have hi:=id' (encIn:=encFullRawSample)
  exact bitsAppend (native_full_raw_circuit_word.comp hi.fst')
    ((native_encodeList (encPair encBool encNat) encodeRawSigned native_encodeRawSigned).comp hi.snd')
lemma native_full_raw_variable :
    ComputableTidilyInPolyTime fullRawVariable encNat encFullRawGate:=
  (const 0).prod ((id' (encIn:=encNat)).prod ((const 0).prod (const ([] : List RawRational))))
lemma native_full_raw_constant :
    ComputableTidilyInPolyTime fullRawConstant (encList encFullRawRational) encFullRawGate:=
  (const 1).prod ((const 0).prod ((const 0).prod (id' (encIn:=encList encFullRawRational))))
lemma native_full_raw_operation :
    ComputableTidilyInPolyTime (fun p : ℕ × (ℕ × ℕ)=>fullRawOperation p.1 p.2)
      (encPair encNat (encPair encNat encNat)) encFullRawGate:=by
  have hi:=id' (encIn:=encPair encNat (encPair encNat encNat))
  exact hi.fst'.prod (hi.snd'.fst'.prod (hi.snd'.snd'.prod (const ([] : List RawRational))))
lemma native_decode_full_raw_gate_body :
    ComputableTidilyInPolyTime decodeFullRawGateBody (encPair encNat encBits)
      (encOption (encPair encFullRawGate encBits)):=by
  have hTag:=fst encNat encBits
  have hw:=snd encNat encBits
  have hVariable:=(native_decoderMap encNat encFullRawGate fullRawVariable decodeNat
    native_decodeNat native_full_raw_variable).comp hw
  have hConstant:=(native_decoderMap (encList encFullRawRational) encFullRawGate fullRawConstant
    (decoderList decodeRawRational)
    (native_decoderList encFullRawRational decodeRawRational native_decodeRawRational)
    native_full_raw_constant).comp hw
  have hOperation:=native_decoderWith encNat (encPair encNat encNat) encFullRawGate
    (decoderPair decodeNat decodeNat) fullRawOperation
    (native_decoderPair encNat encNat decodeNat decodeNat native_decodeNat native_decodeNat)
    native_full_raw_operation
  exact ite_decide (decide_eq' hTag (const 0)) hVariable
    (ite_decide (decide_eq' hTag (const 1)) hConstant
      (ite_decide (binary_le' hTag (const 4)) hOperation (const none)))
lemma native_decode_full_raw_gate :
    ComputableTidilyInPolyTime decodeFullRawGate encBits (encOption (encPair encFullRawGate encBits)):=
  native_decoderBind encNat encFullRawGate decodeNat _ native_decodeNat native_decode_full_raw_gate_body
lemma native_decode_full_raw_circuit :
    ComputableTidilyInPolyTime decodeFullRawCircuit encBits (encOption (encPair encFullRawCircuit encBits)):=
  native_decoderPair encNat _ decodeNat _ native_decodeNat
    (native_decoderPair (encList encFullRawGate) (encList encNat) _ _
      (native_decoderList encFullRawGate decodeFullRawGate native_decode_full_raw_gate)
      (native_decoderList encNat decodeNat native_decodeNat))
lemma native_decode_full_raw_sample :
    ComputableTidilyInPolyTime decodeFullRawSample encBits (encOption (encPair encFullRawSample encBits)):=
  native_decoderPair encFullRawCircuit (encList (encPair encBool encNat)) _ _ native_decode_full_raw_circuit
    (native_decoderList (encPair encBool encNat) decodeSignedNat native_decodeSignedNat)
lemma native_full_raw_sample_data : ComputableTidilyInPolyTime fullRawSampleData encBits encFullRawSample:=
  (optionGetDWithInput native_decode_full_raw_sample (const (((0,([],[])),[]),[]))).fst'
end APSCounting893.Main
end Component_20

section Component_21
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def coefficientPresentationRest (w : Word) : Word :=
  if w.headD false then
    let characteristic := (decodeNat (w.drop 1)).getD (0,[])
    ((decoderList decodeNat characteristic.2).getD ([],[])).2
  else if (w.drop 1).headD false then
    ((decoderList decodeRawRational (w.drop 2)).getD ([],[])).2
  else w.drop 2
lemma native_coefficient_presentation_rest :
    ComputableTidilyInPolyTime coefficientPresentationRest encBits encBits := by
  have hi := id' (encIn:=encBits)
  have hDrop1 := bitsDropWithInput hi (const (1 : ℕ))
  have hDrop2 := bitsDropWithInput hi (const (2 : ℕ))
  have hHead := headD (encA:=encBool) (encL:=encBits) false
  have hCharacteristic := optionGetDWithInput (native_decodeNat.comp hDrop1) (const (0,[]))
  have hNatList := native_decoderList encNat decodeNat native_decodeNat
  have hFinite := (optionGetDWithInput (hNatList.comp hCharacteristic.snd') (const ([],[]))).snd'
  have hRatList := native_decoderList encFullRawRational decodeRawRational native_decodeRawRational
  have hNumber := (optionGetDWithInput (hRatList.comp hDrop2) (const ([],[]))).snd'
  have h := hHead.cond hFinite ((hHead.comp hDrop1).cond hNumber hDrop2)
  exact h
end APSCounting893.Main
end Component_21

section Component_22
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
abbrev RawSparseTerm := List RawRational × List ℕ
abbrev RawSparseSystem := List (List RawSparseTerm)
def encRawSparseTerm : RawSparseTerm ↪ Word :=
  encPair (encList encFullRawRational) (encList encNat)
def encRawSparseSystem : RawSparseSystem ↪ Word := encList (encList encRawSparseTerm)
def decodeRawSparseTerm : Word → Option (RawSparseTerm × Word) :=
  decoderPair (decoderList decodeRawRational) (decoderList decodeNat)
def decodeRawSparseSystem : Word → Option ((ℕ × RawSparseSystem) × Word) :=
  decoderPair decodeNat (decoderList (decoderList decodeRawSparseTerm))
lemma native_decode_raw_sparse_term :
    ComputableTidilyInPolyTime decodeRawSparseTerm encBits
      (encOption (encPair encRawSparseTerm encBits)) :=
  native_decoderPair (encList encFullRawRational) (encList encNat) _ _
    (native_decoderList encFullRawRational decodeRawRational native_decodeRawRational)
    (native_decoderList encNat decodeNat native_decodeNat)
lemma native_decode_raw_sparse_system :
    ComputableTidilyInPolyTime decodeRawSparseSystem encBits
      (encOption (encPair (encPair encNat encRawSparseSystem) encBits)) :=
  native_decoderPair encNat encRawSparseSystem _ _ native_decodeNat
    (native_decoderList (encList encRawSparseTerm) _
      (native_decoderList encRawSparseTerm decodeRawSparseTerm native_decode_raw_sparse_term))
end APSCounting893.Main
end Component_22

section Component_23
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def rawAffineBasis (r i : ℕ) : List ℕ :=
  (List.range r).map (fun j => if j=i then 1 else 0)
def rawAffineLinearTerm (r : ℕ) (p : RawRational × ℕ) : RawSparseTerm :=
  ([p.1],rawAffineBasis r p.2)
def rawAffineRow (r : ℕ) (cs : List RawRational) : List RawSparseTerm :=
  ([cs.headD ((false,0),1)],List.replicate r 0)::
    cs.tail.zipIdx.map (rawAffineLinearTerm r)
def rawAffineSparseSystem (x : ℕ × List (List RawRational)) : RawSparseSystem :=
  x.2.map (rawAffineRow x.1)
def encRawAffineSparseInput : (ℕ × List (List RawRational)) ↪ Word :=
  encPair encUnary (encList (encList encFullRawRational))
def rawSparseTermWord (t : RawSparseTerm) : Word :=
  encodeList fullRawRationalWord t.1++encodeList encodeNat t.2
def rawAffineSparseWord (x : ℕ × List (List RawRational)) : Word :=
  encodeNat x.1++encodeList (encodeList rawSparseTermWord) (rawAffineSparseSystem x)
lemma native_raw_affine_basis :
    ComputableTidilyInPolyTime (fun x : ℕ × ℕ => rawAffineBasis x.1 x.2)
      (encPair encUnary encUnary) (encList encNat) := by
  have hi := id' (encIn := encPair encUnary encUnary)
  have hTest : ComputableTidilyInPolyTime (fun p : ℕ × ℕ => if p.2=p.1 then 1 else 0)
      (encPair encUnary encUnary) encNat :=
    ite_decide (decide_eq' (snd encUnary encUnary) (fst encUnary encUnary)) (const 1) (const 0)
  exact mapWith hTest hi.snd' (range.comp hi.fst')
lemma native_raw_affine_linear_term :
    ComputableTidilyInPolyTime (fun x : ℕ × (RawRational × ℕ) => rawAffineLinearTerm x.1 x.2)
      (encPair encUnary (encPair encFullRawRational encUnary)) encRawSparseTerm := by
  have hi := id' (encIn := encPair encUnary (encPair encFullRawRational encUnary))
  exact (cons' hi.snd'.fst' (const [])).prod
    (native_raw_affine_basis.comp (hi.fst'.prod hi.snd'.snd'))
lemma native_raw_affine_row :
    ComputableTidilyInPolyTime (fun x : ℕ × List RawRational => rawAffineRow x.1 x.2)
      (encPair encUnary (encList encFullRawRational)) (encList encRawSparseTerm) := by
  have hi := id' (encIn := encPair encUnary (encList encFullRawRational))
  have hHead := (headD (encA := encFullRawRational) (encL := encList encFullRawRational)
    (((false,0),1) : RawRational)).comp hi.snd'
  have hTail := (tail (encA := encFullRawRational) (encL := encList encFullRawRational)).comp hi.snd'
  have hZip := (zipIdx encFullRawRational).comp hTail
  have hTerms := mapWith native_raw_affine_linear_term hi.fst' hZip
  have hZeros := replicate hi.fst' (const (encMid := encNat) (0 : ℕ))
  exact cons' ((cons' hHead (const [])).prod hZeros) hTerms
lemma native_raw_affine_sparse_system :
    ComputableTidilyInPolyTime rawAffineSparseSystem encRawAffineSparseInput encRawSparseSystem := by
  have hi := id' (encIn := encRawAffineSparseInput)
  exact mapWith native_raw_affine_row hi.fst' hi.snd'
lemma native_raw_sparse_term_word :
    ComputableTidilyInPolyTime rawSparseTermWord encRawSparseTerm encBits := by
  have hi := id' (encIn := encRawSparseTerm)
  exact bitsAppend
    ((native_encodeList encFullRawRational fullRawRationalWord native_full_raw_rational_word).comp hi.fst')
    ((native_encodeList encNat encodeNat native_encodeNat).comp hi.snd')
lemma native_raw_affine_sparse_word :
    ComputableTidilyInPolyTime rawAffineSparseWord encRawAffineSparseInput encBits := by
  have hArity := unary_to_binary.comp (fst encUnary (encList (encList encFullRawRational)))
  have hRows := native_encodeList encRawSparseTerm rawSparseTermWord native_raw_sparse_term_word
  have hSystem := native_encodeList (encList encRawSparseTerm) (encodeList rawSparseTermWord) hRows
  exact bitsAppend (native_encodeNat.comp hArity) (hSystem.comp native_raw_affine_sparse_system)
end APSCounting893.Main
end Component_23

section Component_24
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
abbrev RawTwoBasisData := (ℕ × ℕ) × (ℕ × ℕ)
def encRawTwoBasisData : RawTwoBasisData ↪ Word := encPair (encPair encNat encNat) (encPair encNat encNat)
def rawTwoBasisExponents (x : ℕ × RawTwoBasisData) : List ℕ :=
  (List.range x.1).map (fun v => (if v=x.2.1.1 then x.2.1.2 else 0)+
    (if v=x.2.2.1 then x.2.2.2 else 0))
lemma native_raw_two_basis_exponents :
    ComputableTidilyInPolyTime rawTwoBasisExponents
      (encPair encUnary encRawTwoBasisData) (encList encNat) := by
  have hi := id' (encIn:=encPair encRawTwoBasisData encUnary)
  have hV := unary_to_binary.comp hi.snd'
  have hFirst := ite_decide (decide_eq' hV hi.fst'.fst'.fst') hi.fst'.fst'.snd' (const 0)
  have hSecond := ite_decide (decide_eq' hV hi.fst'.snd'.fst') hi.fst'.snd'.snd' (const 0)
  have hTest := binary_add' hFirst hSecond
  have hj := id' (encIn:=encPair encUnary encRawTwoBasisData)
  exact mapWith hTest hj.snd' (range.comp hj.fst')
abbrev RawWeightedTermEnv := ℕ × ((ℕ × ℕ) × ℕ)
def encRawWeightedTermEnv : RawWeightedTermEnv ↪ Word :=
  encPair encUnary (encPair (encPair encNat encNat) encNat)
def rawWeightedBasisTerm (env : RawWeightedTermEnv) (p : RawRational × ℕ) : RawSparseTerm :=
  ([p.1],rawTwoBasisExponents (env.1,((env.2.1.1,p.2),(env.2.1.2,env.2.2))))
def rawWeightedBasisSparse (env : RawWeightedTermEnv) (cs : List RawRational) : List RawSparseTerm :=
  cs.zipIdx.map (rawWeightedBasisTerm env)
lemma native_raw_weighted_basis_term :
    ComputableTidilyInPolyTime
      (fun p : RawWeightedTermEnv × (RawRational × ℕ) => rawWeightedBasisTerm p.1 p.2)
      (encPair encRawWeightedTermEnv (encPair encFullRawRational encUnary)) encRawSparseTerm := by
  have hi := id' (encIn:=encPair encRawWeightedTermEnv (encPair encFullRawRational encUnary))
  have hData := hi.fst'.fst'.prod
    ((hi.fst'.snd'.fst'.fst'.prod (unary_to_binary.comp hi.snd'.snd')).prod
      (hi.fst'.snd'.fst'.snd'.prod hi.fst'.snd'.snd'))
  exact (cons' hi.snd'.fst' (const [])).prod (native_raw_two_basis_exponents.comp hData)
lemma native_raw_weighted_basis_sparse :
    ComputableTidilyInPolyTime
      (fun p : RawWeightedTermEnv × List RawRational => rawWeightedBasisSparse p.1 p.2)
      (encPair encRawWeightedTermEnv (encList encFullRawRational)) (encList encRawSparseTerm) := by
  have hi := id' (encIn:=encPair encRawWeightedTermEnv (encList encFullRawRational))
  exact mapWith native_raw_weighted_basis_term hi.fst' ((zipIdx encFullRawRational).comp hi.snd')
end APSCounting893.Main
end Component_24

section Component_25
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
abbrev RawWeightedSparseInput := (ℕ × ℕ) × (List RawRational × (ℕ × ℕ))
def encRawWeightedSparseInput : RawWeightedSparseInput ↪ Word :=
  encPair (encPair encUnary encUnary) (encPair (encList encFullRawRational) (encPair encNat encNat))
def rawWeightedOutputSparse (x : RawWeightedSparseInput) : RawSparseSystem :=
  let m := x.1.1
  let r := x.1.2
  let cs := x.2.1
  let j := m+x.2.2.1
  let E := x.2.2.2
  (List.range m).map (fun k => [rawAffineLinearTerm (m+r) (((false,1),1),k)])++
    rawWeightedBasisSparse (m+r,((j,j),0)) cs::
      (List.range r).map (fun i => rawWeightedBasisSparse (m+r,((j,m+i),E)) cs)
lemma native_raw_weighted_output_row :
    ComputableTidilyInPolyTime
      (fun p : RawWeightedSparseInput × ℕ =>
        rawWeightedBasisSparse
          (p.1.1.1+p.1.1.2,((p.1.1.1+p.1.2.2.1,p.1.1.1+p.2),p.1.2.2.2)) p.1.2.1)
      (encPair encRawWeightedSparseInput encUnary) (encList encRawSparseTerm) := by
  have hi := id' (encIn:=encPair encRawWeightedSparseInput encUnary)
  have hM := hi.fst'.fst'.fst'
  have hR := hi.fst'.fst'.snd'
  have hN := unary_add.comp (hM.prod hR)
  have hMB := unary_to_binary.comp hM
  have hJ := binary_add' hMB hi.fst'.snd'.snd'.fst'
  have hI := binary_add' hMB (unary_to_binary.comp hi.snd')
  have hEnv := hN.prod ((hJ.prod hI).prod hi.fst'.snd'.snd'.snd')
  exact native_raw_weighted_basis_sparse.comp (hEnv.prod hi.fst'.snd'.fst')
lemma native_raw_weighted_output_sparse :
    ComputableTidilyInPolyTime rawWeightedOutputSparse encRawWeightedSparseInput encRawSparseSystem := by
  have hi := id' (encIn:=encRawWeightedSparseInput)
  have hM := hi.fst'.fst'
  have hR := hi.fst'.snd'
  have hN := unary_add.comp (hM.prod hR)
  have hMB := unary_to_binary.comp hM
  have hJ := binary_add' hMB hi.snd'.snd'.fst'
  have hOld : ComputableTidilyInPolyTime
      (fun p : ℕ × ℕ => [rawAffineLinearTerm p.1 (((false,1),1),p.2)])
      (encPair encUnary encUnary) (encList encRawSparseTerm) := by
    have hj := id' (encIn:=encPair encUnary encUnary)
    have hOne : ComputableTidilyInPolyTime (fun _ : ℕ × ℕ => (((false,1),1) : RawRational))
        (encPair encUnary encUnary) encFullRawRational := const _
    have hTerm := native_raw_affine_linear_term.comp (hj.fst'.prod (hOne.prod hj.snd'))
    exact cons' hTerm (const [])
  have hOriginal := mapWith hOld hN (range.comp hM)
  have hGEnv := hN.prod ((hJ.prod hJ).prod (const (encMid:=encNat) (0 : ℕ)))
  have hG := native_raw_weighted_basis_sparse.comp (hGEnv.prod hi.snd'.fst')
  have hWeights := mapWith native_raw_weighted_output_row hi (range.comp hR)
  exact listAppend' hOriginal (cons' hG hWeights)
def rawWeightedOutputSparseWord (x : RawWeightedSparseInput) : Word :=
  encodeNat (x.1.1+x.1.2)++encodeList (encodeList rawSparseTermWord) (rawWeightedOutputSparse x)
lemma native_raw_weighted_output_sparse_word :
    ComputableTidilyInPolyTime rawWeightedOutputSparseWord encRawWeightedSparseInput encBits := by
  have hi := id' (encIn:=encRawWeightedSparseInput)
  have hN := unary_to_binary.comp (unary_add.comp (hi.fst'.fst'.prod hi.fst'.snd'))
  have hRows := native_encodeList encRawSparseTerm rawSparseTermWord native_raw_sparse_term_word
  have hSystem := native_encodeList (encList encRawSparseTerm) (encodeList rawSparseTermWord) hRows
  exact bitsAppend (native_encodeNat.comp hN) (hSystem.comp native_raw_weighted_output_sparse)
end APSCounting893.Main
end Component_25

section Component_26
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def rawPowerBasisExponents (n k : ℕ) : List ℕ :=
  (List.range (n+1)).map (fun i => if i=n then k else 0)
def rawPowerBasisTerm (n : ℕ) (p : RawRational × ℕ) : RawSparseTerm :=
  ([p.1],rawPowerBasisExponents n p.2)
def rawPowerBasisSparse (n : ℕ) (cs : List RawRational) : List RawSparseTerm :=
  cs.zipIdx.map (rawPowerBasisTerm n)
def rawCoefficientParameterSparse (x : ℕ × List (List RawRational)) : RawSparseSystem :=
  (List.range x.1).map (fun i =>
    [rawAffineLinearTerm (x.1+1) (((false,1),1),i)])++
    (x.2++[[]]).map (rawPowerBasisSparse x.1)
def encRawCoefficientParameters : (ℕ × List (List RawRational)) ↪ Word :=
  encPair encUnary (encList (encList encFullRawRational))
lemma native_raw_power_basis_exponents :
    ComputableTidilyInPolyTime (fun p : ℕ × ℕ => rawPowerBasisExponents p.1 p.2)
      (encPair encUnary encUnary) (encList encNat) := by
  have hi := id' (encIn := encPair encUnary encUnary)
  have hTest : ComputableTidilyInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => if p.2=p.1.1 then p.1.2 else 0)
      (encPair (encPair encUnary encUnary) encUnary) encNat :=
    ite_decide
      (decide_eq' (snd (encPair encUnary encUnary) encUnary)
        (fst encUnary encUnary |>.comp (fst (encPair encUnary encUnary) encUnary)))
      (unary_to_binary.comp (snd encUnary encUnary |>.comp (fst (encPair encUnary encUnary) encUnary)))
      (const 0)
  have hRange := range.comp (unary_add.comp (hi.fst'.prod (const (1 : ℕ))))
  exact mapWith hTest hi hRange
lemma native_raw_power_basis_term :
    ComputableTidilyInPolyTime
      (fun p : ℕ × (RawRational × ℕ) => rawPowerBasisTerm p.1 p.2)
      (encPair encUnary (encPair encFullRawRational encUnary)) encRawSparseTerm := by
  have hi := id' (encIn := encPair encUnary (encPair encFullRawRational encUnary))
  exact (cons' hi.snd'.fst' (const [])).prod
    (native_raw_power_basis_exponents.comp (hi.fst'.prod hi.snd'.snd'))
lemma native_raw_power_basis_sparse :
    ComputableTidilyInPolyTime (fun p : ℕ × List RawRational => rawPowerBasisSparse p.1 p.2)
      (encPair encUnary (encList encFullRawRational)) (encList encRawSparseTerm) := by
  have hi := id' (encIn := encPair encUnary (encList encFullRawRational))
  exact mapWith native_raw_power_basis_term hi.fst'
    ((zipIdx encFullRawRational).comp hi.snd')
lemma native_raw_coefficient_parameter_sparse :
    ComputableTidilyInPolyTime rawCoefficientParameterSparse encRawCoefficientParameters encRawSparseSystem := by
  have hi := id' (encIn := encRawCoefficientParameters)
  have hN := hi.fst'
  have hSucc := unary_add.comp (hN.prod (const (1 : ℕ)))
  have hOld : ComputableTidilyInPolyTime
      (fun p : ℕ × ℕ => [rawAffineLinearTerm p.1 (((false,1),1),p.2)])
      (encPair encUnary encUnary) (encList encRawSparseTerm) := by
    have hj := id' (encIn := encPair encUnary encUnary)
    have hOne : ComputableTidilyInPolyTime (fun _ : ℕ × ℕ => (((false,1),1) : RawRational))
        (encPair encUnary encUnary) encFullRawRational := const _
    have hTerm := native_raw_affine_linear_term.comp (hj.fst'.prod (hOne.prod hj.snd'))
    exact cons' hTerm (const [])
  have hInputs := mapWith hOld hSucc (range.comp hN)
  have hLabels := listAppend' hi.snd' (const [[]])
  have hParameters := mapWith native_raw_power_basis_sparse hN hLabels
  exact listAppend' hInputs hParameters
end APSCounting893.Main
end Component_26

section Component_27
set_option autoImplicit false
namespace APSCounting893.Main
def circuitGateReferencesBelow {n : ℕ} (bound : ℕ) : ArithmeticGate n → Prop
  | .add a b | .sub a b | .mul a b | .div a b=>a < bound ∧ b < bound
  | _=>True
def circuitGateNoDivision {n : ℕ} : ArithmeticGate n → Prop
  | .div _ _=>False
  | _=>True
lemma division_free_gate_polynomial_value {n : ℕ} (P : CoefficientPresentation)
    (prior : List (CircuitFunctionField P n)) (g : ArithmeticGate n)
    (hBound : circuitGateReferencesBelow prior.length g) (hNoDiv : circuitGateNoDivision g)
    (hPrior : ∀ v∈prior,∃ p : MvPolynomial (Fin n) P.Field,
      algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n) p=v) :
    ∃ v,gateValue P prior g=some v ∧ ∃ p : MvPolynomial (Fin n) P.Field,
      algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n) p=v := by
  classical
  cases g with
  | «variable» i => exact ⟨_,rfl,MvPolynomial.X i,rfl⟩
  | constant cs => exact ⟨_,rfl,MvPolynomial.C (P.scalar cs),rfl⟩
  | add a b =>
    obtain ⟨ha,hb⟩:=hBound
    obtain ⟨pa,hpa⟩:=hPrior _ (List.getElem_mem ha)
    obtain ⟨pb,hpb⟩:=hPrior _ (List.getElem_mem hb)
    refine ⟨prior[a]+prior[b],?_,pa+pb,?_⟩
    · simp [gateValue,List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hb]
    · rw [map_add,hpa,hpb]
  | sub a b =>
    obtain ⟨ha,hb⟩:=hBound
    obtain ⟨pa,hpa⟩:=hPrior _ (List.getElem_mem ha)
    obtain ⟨pb,hpb⟩:=hPrior _ (List.getElem_mem hb)
    refine ⟨prior[a]-prior[b],?_,pa-pb,?_⟩
    · simp [gateValue,List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hb]
    · rw [map_sub,hpa,hpb]
  | mul a b =>
    obtain ⟨ha,hb⟩:=hBound
    obtain ⟨pa,hpa⟩:=hPrior _ (List.getElem_mem ha)
    obtain ⟨pb,hpb⟩:=hPrior _ (List.getElem_mem hb)
    refine ⟨prior[a]*prior[b],?_,pa*pb,?_⟩
    · simp [gateValue,List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hb]
    · rw [map_mul,hpa,hpb]
  | div a b => cases hNoDiv
end APSCounting893.Main
end Component_27

section Component_28
set_option autoImplicit false
namespace APSCounting893.Main
def rationalEncodingData (q : ℚ) : RawRational:=((decide (q.num < 0),q.num.natAbs),q.den)
def ArithmeticGate.fullRaw {n : ℕ} : ArithmeticGate n → FullRawGate
  | .variable i=>fullRawVariable i.val
  | .constant cs=>fullRawConstant (cs.map rationalEncodingData)
  | .add a b=>fullRawOperation 2 (a,b)
  | .sub a b=>fullRawOperation 3 (a,b)
  | .mul a b=>fullRawOperation 4 (a,b)
  | .div a b=>fullRawOperation 5 (a,b)
def ArithmeticCircuit.fullRaw {n : ℕ} (C : ArithmeticCircuit n) : FullRawCircuit:=
  (n,(C.gates.map ArithmeticGate.fullRaw,C.outputs))
lemma full_raw_gate_word_typed {n : ℕ} (g : ArithmeticGate n) :
    fullRawGateWord g.fullRaw=g.encode := by
  cases g <;> simp [ArithmeticGate.fullRaw,fullRawGateWord,fullRawVariable,fullRawConstant,
    fullRawOperation,ArithmeticGate.encode,encodeList,List.flatMap_map,Function.comp_def,
    fullRawRationalWord,rationalEncodingData,encodeRawSigned,encodeRat,encodeInt]
  rename_i cs
  apply congrArg (fun f : ℚ → Word=>cs.flatMap f)
  funext q
  simp [encodeRat,encodeInt]
lemma full_raw_circuit_word_typed {n : ℕ} (C : ArithmeticCircuit n) :
    fullRawCircuitWord C.fullRaw=C.encode := by
  have hFunction : (fun g : ArithmeticGate n=>fullRawGateWord g.fullRaw)=ArithmeticGate.encode:=
    funext full_raw_gate_word_typed
  simp only [fullRawCircuitWord,ArithmeticCircuit.fullRaw,ArithmeticCircuit.encode,encodeList,
    List.length_map,List.flatMap_map,hFunction]
lemma decode_full_raw_gate_code {n : ℕ} (g : ArithmeticGate n) (hNoDiv : circuitGateNoDivision g)
    (rest : Word) :
    decodeFullRawGate (g.encode++rest)=some (g.fullRaw,rest) := by
  cases g with
  | «variable» i =>
    simp [ArithmeticGate.encode,ArithmeticGate.fullRaw,decodeFullRawGate,decoderBind,
      List.append_assoc,decodeNat_code,decodeFullRawGateBody,decoderMap]
  | constant cs =>
    have hParsed : decoderList decodeRawRational (encodeList encodeRat cs++rest)=
        some (cs.map rationalEncodingData,rest) := by
      apply decoderList_mapped_code decodeRawRational encodeRat rationalEncodingData cs
      · intro q hq tail
        exact decodeRawRational_encodeRat q tail
      · intro q hq
        simp only [encodeRat,encodeInt,List.length_append,List.length_cons]
        omega
    simp [ArithmeticGate.encode,ArithmeticGate.fullRaw,decodeFullRawGate,decoderBind,
      List.append_assoc,decodeNat_code,decodeFullRawGateBody,decoderMap,hParsed]
  | add a b | sub a b | mul a b =>
    simp [ArithmeticGate.encode,ArithmeticGate.fullRaw,decodeFullRawGate,decoderBind,
      List.append_assoc,decodeNat_code,decodeFullRawGateBody,decoderWith,decoderPair]
  | div a b => cases hNoDiv
lemma decode_full_raw_circuit_code {n : ℕ} (C : ArithmeticCircuit n)
    (hNoDiv : ∀ g∈C.gates,circuitGateNoDivision g) (rest : Word) :
    decodeFullRawCircuit (C.encode++rest)=some (C.fullRaw,rest) := by
  have hGates : ∀ tail,decoderList decodeFullRawGate
      (encodeList ArithmeticGate.encode C.gates++tail)=some (C.gates.map ArithmeticGate.fullRaw,tail):=by
    intro tail
    exact decoderList_mapped_code decodeFullRawGate ArithmeticGate.encode ArithmeticGate.fullRaw C.gates
      (fun g hg tail=>decode_full_raw_gate_code g (hNoDiv g hg) tail)
      (fun g _=>arithmeticGate_encode_pos g) tail
  have hOutputs : ∀ tail,decoderList decodeNat (encodeList encodeNat C.outputs++tail)=some (C.outputs,tail):=by
    intro tail
    simpa using decoderList_mapped_code decodeNat encodeNat id C.outputs
      (fun a _ tail=>decodeNat_code a tail) (fun a _=>by simp [encodeNat]) tail
  unfold decodeFullRawCircuit ArithmeticCircuit.encode ArithmeticCircuit.fullRaw
  apply decoderPair_success decodeNat _ _
    (encodeList ArithmeticGate.encode C.gates++encodeList encodeNat C.outputs++rest) rest n
    (C.gates.map ArithmeticGate.fullRaw,C.outputs)
  · simp [List.append_assoc,decodeNat_code]
  · apply decoderPair_success (decoderList decodeFullRawGate) (decoderList decodeNat) _
      (encodeList encodeNat C.outputs++rest) rest
      (C.gates.map ArithmeticGate.fullRaw) C.outputs
    · simpa [List.append_assoc] using hGates (encodeList encodeNat C.outputs++rest)
    · exact hOutputs rest
end APSCounting893.Main
end Component_28

section Component_29
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma decode_nat_list_code (xs : List ℕ) (rest : Word) :
    decoderList decodeNat (encodeList encodeNat xs++rest)=some (xs,rest) := by
  have h := decoderList_mapped_code decodeNat encodeNat id xs
    (fun a _ tail => decodeNat_code a tail) (fun a _ => by simp [encodeNat]) rest
  simpa only [List.map_id] using h
lemma decode_full_rational_list_code (xs : List ℚ) (rest : Word) :
    decoderList decodeRawRational (encodeList encodeRat xs++rest)=
      some (xs.map rationalEncodingData,rest) := by
  apply decoderList_mapped_code decodeRawRational encodeRat rationalEncodingData xs
  · intro q _ tail
    exact decodeRawRational_encodeRat q tail
  · intro q _
    have hn : 0 < (encodeNat q.den).length := by simp [encodeNat]
    simp only [encodeRat,List.length_append]
    omega
lemma coefficient_presentation_rest_code (P : CoefficientPresentation) (rest : Word) :
    coefficientPresentationRest (P.encode++rest)=rest := by
  cases P with
  | rational =>
    simp [CoefficientPresentation.encode,coefficientPresentationRest]
  | number f hf =>
    simp only [CoefficientPresentation.encode,coefficientPresentationRest,List.cons_append,
      List.nil_append,List.headD_cons,Bool.false_eq_true,if_false,List.drop_succ_cons,
      List.drop_zero,if_true,List.append_assoc]
    rw [decode_full_rational_list_code]
    rfl
  | finite p hp f hf =>
    simp only [CoefficientPresentation.encode,coefficientPresentationRest,List.cons_append,
      List.nil_append,List.headD_cons,if_true,List.drop_succ_cons,List.drop_zero,List.append_assoc]
    rw [decodeNat_code,Option.getD_some,decode_nat_list_code]
    rfl
end APSCounting893.Main
end Component_29

section Component_30
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
def sparseTermWord {n : ℕ} (t : SparseTerm n) : Word :=
  encodeList encodeRat t.coefficient++encodeList encodeNat (List.ofFn t.exponent)
def rawSparseTermOfTyped {n : ℕ} (t : SparseTerm n) : RawSparseTerm :=
  (t.coefficient.map rationalEncodingData,List.ofFn t.exponent)
def rawSparseSystemOfTyped {n : ℕ} (S : SparseSystem n) : RawSparseSystem :=
  S.map (List.map rawSparseTermOfTyped)
lemma encode_list_length_pos {α : Type} (f : α → Word) (xs : List α) :
    0 < (encodeList f xs).length := by
  have h : 0 < (encodeNat xs.length).length := by simp [encodeNat]
  simp only [encodeList,List.length_append]
  omega
lemma decode_raw_sparse_term_code {n : ℕ} (t : SparseTerm n) (rest : Word) :
    decodeRawSparseTerm (sparseTermWord t++rest)=some (rawSparseTermOfTyped t,rest) := by
  simp only [decodeRawSparseTerm,sparseTermWord,decoderPair,decoderBind,List.append_assoc,
    decode_full_rational_list_code,Option.elim_some,decode_nat_list_code]
  rfl
lemma decode_raw_sparse_output_code {n : ℕ} (terms : List (SparseTerm n)) (rest : Word) :
    decoderList decodeRawSparseTerm (encodeList sparseTermWord terms++rest)=
      some (terms.map rawSparseTermOfTyped,rest) := by
  apply decoderList_mapped_code decodeRawSparseTerm sparseTermWord rawSparseTermOfTyped terms
  · intro t _ tail
    exact decode_raw_sparse_term_code t tail
  · intro t _
    have h := encode_list_length_pos encodeRat t.coefficient
    simp only [sparseTermWord,List.length_append]
    omega
lemma decode_raw_sparse_system_code {n : ℕ} (S : SparseSystem n) (rest : Word) :
    decodeRawSparseSystem (encodeSparse S++rest)=some ((n,rawSparseSystemOfTyped S),rest) := by
  have hAll : decoderList (decoderList decodeRawSparseTerm)
      (encodeList (encodeList sparseTermWord) S++rest)=some (rawSparseSystemOfTyped S,rest) := by
    apply decoderList_mapped_code _ (encodeList sparseTermWord) (List.map rawSparseTermOfTyped) S
    · intro terms _ tail
      exact decode_raw_sparse_output_code terms tail
    · intro terms _
      exact encode_list_length_pos _ _
  change decoderPair decodeNat (decoderList (decoderList decodeRawSparseTerm))
    ((encodeNat n++encodeList (encodeList sparseTermWord) S)++rest)=_
  simp only [decoderPair,decoderBind,List.append_assoc,decodeNat_code,Option.elim_some]
  rw [hAll]
  rfl
end APSCounting893.Main
end Component_30

section Component_31
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace APSCounting893.Main
lemma zip_idx_of_fn {α : Type} {n : ℕ} (f : Fin n → α) :
    (List.ofFn f).zipIdx=List.ofFn (fun i : Fin n => (f i,i.val)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp
lemma raw_affine_basis_typed {r : ℕ} (i : Fin r) :
    rawAffineBasis r i.val=List.ofFn (fun k : Fin r => if k=i then 1 else 0) := by
  apply List.ext_getElem
  · simp [rawAffineBasis]
  · intro k hk hk'
    simp [rawAffineBasis,Fin.ext_iff]
lemma raw_affine_linear_term_typed {r : ℕ} (a : ℚ) (i : Fin r) :
    rawAffineLinearTerm r (rationalEncodingData a,i.val)=
      rawSparseTermOfTyped
        ({coefficient := [a],exponent := fun k : Fin r => if k=i then 1 else 0} : SparseTerm r) := by
  simp only [rawAffineLinearTerm,rawSparseTermOfTyped,List.map_cons,List.map_nil,
    raw_affine_basis_typed]
lemma raw_affine_row_typed {r : ℕ} (a : Fin r → ℚ) (b : ℚ) :
    rawAffineRow r (rationalEncodingData b::List.ofFn (fun i => rationalEncodingData (a i)))=
      (({coefficient := [b],exponent := fun _ => 0} : SparseTerm r)::
        List.ofFn (fun i : Fin r =>
          ({coefficient := [a i],exponent := fun k => if k=i then 1 else 0} : SparseTerm r))).map
            rawSparseTermOfTyped := by
  simp only [rawAffineRow,List.headD_cons,List.tail_cons,zip_idx_of_fn,List.map_cons,
    List.map_ofFn,Function.comp_def,raw_affine_linear_term_typed,rawSparseTermOfTyped,
    List.map_nil,List.ofFn_const]
lemma raw_affine_sparse_system_typed {n m : ℕ} (a : Fin m × Fin n → ℚ) (b : Fin m → ℚ) :
    rawAffineSparseSystem (n,List.ofFn (fun j : Fin m =>
      rationalEncodingData (b j)::List.ofFn (fun i : Fin n => rationalEncodingData (a (j,i)))))=
      rawSparseSystemOfTyped (rationalAffineSparse a b) := by
  simp only [rawAffineSparseSystem,rawSparseSystemOfTyped,rationalAffineSparse,List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  exact raw_affine_row_typed (fun i => a (j,i)) (b j)
lemma full_raw_rational_word_typed (q : ℚ) :
    fullRawRationalWord (rationalEncodingData q)=encodeRat q := by
  simp [fullRawRationalWord,rationalEncodingData,encodeRawSigned,encodeRat,encodeInt]
lemma raw_sparse_term_word_typed {n : ℕ} (t : SparseTerm n) :
    rawSparseTermWord (rawSparseTermOfTyped t)=sparseTermWord t := by
  simp only [rawSparseTermWord,rawSparseTermOfTyped,sparseTermWord,encodeList,
    List.length_map,List.flatMap_map,Function.comp_def,full_raw_rational_word_typed]
lemma raw_affine_sparse_word_typed {n m : ℕ} (a : Fin m × Fin n → ℚ) (b : Fin m → ℚ) :
    rawAffineSparseWord (n,List.ofFn (fun j : Fin m =>
      rationalEncodingData (b j)::List.ofFn (fun i : Fin n => rationalEncodingData (a (j,i)))))=
      encodeSparse (rationalAffineSparse a b) := by
  unfold rawAffineSparseWord
  rw [raw_affine_sparse_system_typed]
  simp only [encodeSparse,rawSparseSystemOfTyped,encodeList,List.length_map,
    List.flatMap_map,Function.comp_def,raw_sparse_term_word_typed]
  rfl
end APSCounting893.Main
end Component_31

section Component_32
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma raw_power_basis_exponents_typed (n k : ℕ) :
    rawPowerBasisExponents n k=List.ofFn
      (fun i : Fin (n+1) => if i=Fin.last n then k else 0) := by
  apply List.ext_getElem
  · simp [rawPowerBasisExponents]
  · intro i hi hi'
    simp only [rawPowerBasisExponents,List.getElem_map,List.getElem_range,List.getElem_ofFn,
      Fin.ext_iff,Fin.val_last,Fin.val_mk]
lemma raw_power_basis_sparse_typed (n : ℕ) (cs : List ℚ) :
    rawPowerBasisSparse n (cs.map rationalEncodingData)=
      (powerBasisSparse cs (Fin.last n)).map rawSparseTermOfTyped := by
  have hCs : cs.map rationalEncodingData=List.ofFn
      (fun k : Fin cs.length => rationalEncodingData cs[k]) := by
    apply List.ext_getElem
    · simp only [List.length_map,List.length_ofFn]
    · intro i hi hi'
      simp only [List.getElem_map,List.getElem_ofFn,Fin.getElem_fin]
  rw [hCs]
  simp only [rawPowerBasisSparse,zip_idx_of_fn,List.map_ofFn,powerBasisSparse,Function.comp_def]
  apply congrArg List.ofFn
  funext k
  simp only [rawPowerBasisTerm,rawSparseTermOfTyped,List.map_cons,List.map_nil,
    raw_power_basis_exponents_typed]
lemma range_map_eq_ofFn {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f=List.ofFn (fun i : Fin n => f i.val) := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp
lemma labels_with_default_ofFn (labels : List (List ℚ)) :
    labels++[[]]=List.ofFn (fun k : Fin (labels.length+1) => (labels[k.val]?).getD []) := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp only [List.getElem_ofFn,Fin.val_mk]
    by_cases h : i<labels.length
    · simp [List.getElem_append_left h,List.getElem?_eq_getElem h]
    · have he : i=labels.length := by simpa using Nat.eq_of_lt_succ_of_not_lt (by simpa using hi') h
      subst i
      simp
lemma raw_coefficient_parameter_sparse_typed (n : ℕ) (labels : List (List ℚ)) :
    rawCoefficientParameterSparse (n,labels.map (List.map rationalEncodingData))=
      rawSparseSystemOfTyped (coefficientParameterSparse n labels) := by
  have hDefault : labels.map (List.map rationalEncodingData)++[[]]=
      (labels++[[]]).map (List.map rationalEncodingData) := by simp
  simp only [rawCoefficientParameterSparse,hDefault,List.map_map,Function.comp_def,
    raw_power_basis_sparse_typed]
  rw [range_map_eq_ofFn,labels_with_default_ofFn,List.map_ofFn]
  have hSplit {α : Type} {a b : ℕ} (f : Fin a → α) (g : Fin b → α) :
      List.ofFn (Fin.addCases f g)=List.ofFn f++List.ofFn g := by
    exact List.ofFn_fin_append f g
  simp only [rawSparseSystemOfTyped,coefficientParameterSparse,hSplit,List.map_append,List.map_ofFn]
  apply congrArg₂ List.append
  · apply congrArg List.ofFn
    funext i
    exact congrArg (fun t => [t]) (raw_affine_linear_term_typed (r:=n+1) (1 : ℚ) i.castSucc)
  · apply congrArg List.ofFn
    funext k
    rfl
end APSCounting893.Main
end Component_32

section Component_33
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma raw_two_basis_exponents_typed {r : ℕ} (j i : Fin r) (k E : ℕ) :
    rawTwoBasisExponents (r,((j.val,k),(i.val,E)))=
      List.ofFn (fun v : Fin r => (if v=j then k else 0)+(if v=i then E else 0)) := by
  apply List.ext_getElem
  · simp only [rawTwoBasisExponents,List.length_map,List.length_range,List.length_ofFn]
  · intro v hv hv'
    simp only [rawTwoBasisExponents,List.getElem_map,List.getElem_range,List.getElem_ofFn,Fin.ext_iff]
lemma raw_weighted_basis_sparse_typed {r : ℕ} (cs : List ℚ) (j i : Fin r) (E : ℕ) :
    rawWeightedBasisSparse (r,((j.val,i.val),E)) (cs.map rationalEncodingData)=
      (weightedPowerBasisSparse cs j i E).map rawSparseTermOfTyped := by
  have hCs : cs.map rationalEncodingData=List.ofFn (fun k : Fin cs.length => rationalEncodingData cs[k]) := by
    apply List.ext_getElem
    · simp only [List.length_map,List.length_ofFn]
    · intro k hk hk'
      simp only [List.getElem_map,List.getElem_ofFn,Fin.getElem_fin]
  rw [hCs]
  simp only [rawWeightedBasisSparse,zip_idx_of_fn,List.map_ofFn,weightedPowerBasisSparse,Function.comp_def]
  apply congrArg List.ofFn
  funext k
  simp only [rawWeightedBasisTerm,rawSparseTermOfTyped,List.map_cons,List.map_nil,
    raw_two_basis_exponents_typed]
lemma weighted_power_basis_zero {r : ℕ} (cs : List ℚ) (j i : Fin r) :
    weightedPowerBasisSparse cs j i 0=powerBasisSparse cs j := by
  unfold weightedPowerBasisSparse powerBasisSparse
  apply congrArg List.ofFn
  funext k
  congr 1
  funext v
  simp
lemma raw_weighted_output_sparse_typed (m r : ℕ) (cs : List ℚ) (j : Fin r) (E : ℕ) :
    rawWeightedOutputSparse ((m,r),(cs.map rationalEncodingData,(j.val,E)))=
      rawSparseSystemOfTyped (weightedOutputSparse m r cs j E) := by
  have hGrow :
      rawWeightedBasisSparse (m+r,((m+j.val,m+j.val),0)) (cs.map rationalEncodingData)=
        (powerBasisSparse cs (Fin.natAdd m j)).map rawSparseTermOfTyped := by
    simpa only [weighted_power_basis_zero,Fin.val_natAdd] using
      raw_weighted_basis_sparse_typed cs (Fin.natAdd m j) (Fin.natAdd m j) 0
  have hWeights (i : Fin r) :
      rawWeightedBasisSparse (m+r,((m+j.val,m+i.val),E)) (cs.map rationalEncodingData)=
        (weightedPowerBasisSparse cs (Fin.natAdd m j) (Fin.natAdd m i) E).map rawSparseTermOfTyped :=
    raw_weighted_basis_sparse_typed cs (Fin.natAdd m j) (Fin.natAdd m i) E
  simp only [rawWeightedOutputSparse,hGrow]
  rw [range_map_eq_ofFn,range_map_eq_ofFn]
  have hSplit {α : Type} {a b : ℕ} (f : Fin a → α) (g : Fin b → α) :
      List.ofFn (Fin.addCases f g)=List.ofFn f++List.ofFn g := List.ofFn_fin_append f g
  simp only [rawSparseSystemOfTyped,weightedOutputSparse,hSplit,List.map_append,List.map_ofFn,
    List.ofFn_succ,List.ofFn_zero,List.map_cons,List.map_nil,List.nil_append]
  apply congrArg₂ List.append
  · apply congrArg List.ofFn
    funext k
    exact congrArg (fun t => [t]) (raw_affine_linear_term_typed (r:=m+r) (1 : ℚ) (Fin.castAdd r k))
  · apply congrArg (fun rows => (powerBasisSparse cs (Fin.natAdd m j)).map rawSparseTermOfTyped::rows)
    apply congrArg List.ofFn
    funext i
    exact hWeights i
lemma raw_weighted_output_sparse_word_typed (m r : ℕ) (cs : List ℚ) (j : Fin r) (E : ℕ) :
    rawWeightedOutputSparseWord ((m,r),(cs.map rationalEncodingData,(j.val,E)))=
      encodeSparse (weightedOutputSparse m r cs j E) := by
  unfold rawWeightedOutputSparseWord
  rw [raw_weighted_output_sparse_typed]
  simp only [encodeSparse,rawSparseSystemOfTyped,encodeList,List.length_map,List.flatMap_map,
    Function.comp_def,raw_sparse_term_word_typed]
  rfl
end APSCounting893.Main
end Component_33

section Component_34
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def rawCircuitInputOutputs (C : FullRawCircuit) : FullRawCircuit :=
  let r := min C.1 (C.2.1.length+1)
  (C.1,(C.2.1++(List.range r).map fullRawVariable,
    C.2.2++(List.range r).map (fun i => C.2.1.length+i)))
lemma native_raw_circuit_input_outputs :
    ComputableTidilyInPolyTime rawCircuitInputOutputs encFullRawCircuit encFullRawCircuit := by
  have hi := id' (encIn:=encFullRawCircuit)
  have hLength := (length_list encFullRawGate).comp hi.snd'.fst'
  have hBound := unary_add.comp (hLength.prod (const (1 : ℕ)))
  have hBoundB := unary_to_binary.comp hBound
  have hMin0 := ite_decide (binary_le' hi.fst' hBoundB) hi.fst' hBoundB
  have hMin : ComputableTidilyInPolyTime
      (fun C : FullRawCircuit => min C.1 (C.2.1.length+1)) encFullRawCircuit encNat := by
    apply hMin0.of_enc_eq
    intro C
    split_ifs with h
    · exact congrArg encNat (min_eq_left h)
    · exact congrArg encNat (min_eq_right (Nat.le_of_not_ge h))
  have hUnary := binary_to_unary_bounded hMin hBound (fun _ => Nat.min_le_right _ _)
  have hRange := range.comp hUnary
  have hVariable := native_full_raw_variable.comp unary_to_binary
  have hVars := (map hVariable).comp hRange
  have hWire : ComputableTidilyInPolyTime (fun p : ℕ × ℕ => p.1+p.2)
      (encPair encUnary encUnary) encNat :=
    binary_add' (unary_to_binary.comp (fst encUnary encUnary))
      (unary_to_binary.comp (snd encUnary encUnary))
  have hWires := mapWith hWire hLength hRange
  exact hi.fst'.prod ((listAppend' hi.snd'.fst' hVars).prod
    (listAppend' hi.snd'.snd' hWires))
end APSCounting893.Main
end Component_34

section Component_35
set_option autoImplicit false
namespace APSCounting893.Main
def decodeAllRawGateBody (p : ℕ × Word) : Option (FullRawGate × Word):=
  if p.1=0 then decoderMap fullRawVariable decodeNat p.2 else
    if p.1=1 then decoderMap fullRawConstant (decoderList decodeRawRational) p.2 else
      if p.1≤5 then decoderWith (decoderPair decodeNat decodeNat) fullRawOperation p else none
def decodeAllRawGate : Word → Option (FullRawGate × Word):=
  decoderBind decodeNat (fun tag w=>decodeAllRawGateBody (tag,w))
def decodeAllRawCircuit : Word → Option (FullRawCircuit × Word):=
  decoderPair decodeNat (decoderPair (decoderList decodeAllRawGate) (decoderList decodeNat))
end APSCounting893.Main
end Component_35

section Component_36
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_decode_all_raw_gate_body :
    ComputableTidilyInPolyTime decodeAllRawGateBody (encPair encNat encBits)
      (encOption (encPair encFullRawGate encBits)):=by
  have hTag:=fst encNat encBits
  have hw:=snd encNat encBits
  have hVariable:=(native_decoderMap encNat encFullRawGate fullRawVariable decodeNat
    native_decodeNat native_full_raw_variable).comp hw
  have hConstant:=(native_decoderMap (encList encFullRawRational) encFullRawGate fullRawConstant
    (decoderList decodeRawRational)
    (native_decoderList encFullRawRational decodeRawRational native_decodeRawRational)
    native_full_raw_constant).comp hw
  have hOperation:=native_decoderWith encNat (encPair encNat encNat) encFullRawGate
    (decoderPair decodeNat decodeNat) fullRawOperation
    (native_decoderPair encNat encNat decodeNat decodeNat native_decodeNat native_decodeNat)
    native_full_raw_operation
  exact ite_decide (decide_eq' hTag (const 0)) hVariable
    (ite_decide (decide_eq' hTag (const 1)) hConstant
      (ite_decide (binary_le' hTag (const 5)) hOperation (const none)))
lemma native_decode_all_raw_gate :
    ComputableTidilyInPolyTime decodeAllRawGate encBits (encOption (encPair encFullRawGate encBits)):=
  native_decoderBind encNat encFullRawGate decodeNat _ native_decodeNat native_decode_all_raw_gate_body
lemma native_decode_all_raw_circuit :
    ComputableTidilyInPolyTime decodeAllRawCircuit encBits (encOption (encPair encFullRawCircuit encBits)):=
  native_decoderPair encNat _ decodeNat _ native_decodeNat
    (native_decoderPair (encList encFullRawGate) (encList encNat) _ _
      (native_decoderList encFullRawGate decodeAllRawGate native_decode_all_raw_gate)
      (native_decoderList encNat decodeNat native_decodeNat))
end APSCounting893.Main
end Component_36

section Component_37
set_option autoImplicit false
namespace APSCounting893.Main
lemma decode_all_raw_gate_code {n : ℕ} (g : ArithmeticGate n)
    (rest : Word) :
    decodeAllRawGate (g.encode++rest)=some (g.fullRaw,rest) := by
  cases g with
  | «variable» i =>
    simp [ArithmeticGate.encode,ArithmeticGate.fullRaw,decodeAllRawGate,decoderBind,
      List.append_assoc,decodeNat_code,decodeAllRawGateBody,decoderMap]
  | constant cs =>
    have hParsed : decoderList decodeRawRational (encodeList encodeRat cs++rest)=
        some (cs.map rationalEncodingData,rest) := by
      apply decoderList_mapped_code decodeRawRational encodeRat rationalEncodingData cs
      · intro q hq tail
        exact decodeRawRational_encodeRat q tail
      · intro q hq
        simp only [encodeRat,encodeInt,List.length_append,List.length_cons]
        omega
    simp [ArithmeticGate.encode,ArithmeticGate.fullRaw,decodeAllRawGate,decoderBind,
      List.append_assoc,decodeNat_code,decodeAllRawGateBody,decoderMap,hParsed]
  | add a b | sub a b | mul a b | div a b =>
    simp [ArithmeticGate.encode,ArithmeticGate.fullRaw,decodeAllRawGate,decoderBind,
      List.append_assoc,decodeNat_code,decodeAllRawGateBody,decoderWith,decoderPair]
lemma decode_all_raw_circuit_code {n : ℕ} (C : ArithmeticCircuit n)
    (rest : Word) :
    decodeAllRawCircuit (C.encode++rest)=some (C.fullRaw,rest) := by
  have hGates : ∀ tail,decoderList decodeAllRawGate
      (encodeList ArithmeticGate.encode C.gates++tail)=some (C.gates.map ArithmeticGate.fullRaw,tail):=by
    intro tail
    exact decoderList_mapped_code decodeAllRawGate ArithmeticGate.encode ArithmeticGate.fullRaw C.gates
      (fun g hg tail=>decode_all_raw_gate_code g tail)
      (fun g _=>arithmeticGate_encode_pos g) tail
  have hOutputs : ∀ tail,decoderList decodeNat (encodeList encodeNat C.outputs++tail)=some (C.outputs,tail):=by
    intro tail
    simpa using decoderList_mapped_code decodeNat encodeNat id C.outputs
      (fun a _ tail=>decodeNat_code a tail) (fun a _=>by simp [encodeNat]) tail
  unfold decodeAllRawCircuit ArithmeticCircuit.encode ArithmeticCircuit.fullRaw
  apply decoderPair_success decodeNat _ _
    (encodeList ArithmeticGate.encode C.gates++encodeList encodeNat C.outputs++rest) rest n
    (C.gates.map ArithmeticGate.fullRaw,C.outputs)
  · simp [List.append_assoc,decodeNat_code]
  · apply decoderPair_success (decoderList decodeAllRawGate) (decoderList decodeNat) _
      (encodeList encodeNat C.outputs++rest) rest
      (C.gates.map ArithmeticGate.fullRaw) C.outputs
    · simpa [List.append_assoc] using hGates (encodeList encodeNat C.outputs++rest)
    · exact hOutputs rest
end APSCounting893.Main
end Component_37

section Component_38
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma raw_circuit_input_outputs_typed {n : ℕ} (C : ArithmeticCircuit n)
    (hCompact : n≤C.gates.length+1) :
    rawCircuitInputOutputs C.fullRaw=(circuitWithInputOutputs C).fullRaw := by
  simp only [rawCircuitInputOutputs,ArithmeticCircuit.fullRaw,circuitWithInputOutputs,
    List.length_map,min_eq_left hCompact,List.map_append,List.map_ofFn]
  simp only [range_map_eq_ofFn]
  rfl
def circuitInputOutputWordConverter (x : Word) : Word :=
  fullRawCircuitWord (rawCircuitInputOutputs
    (((decodeAllRawCircuit x).getD ((0,([],[])),[])).1))
lemma native_circuit_input_output_word_converter :
    ComputableTidilyInPolyTime circuitInputOutputWordConverter encBits encBits := by
  have hC := (optionGetDWithInput native_decode_all_raw_circuit
    (const (((0,([],[])),[]) : FullRawCircuit × Word))).fst'
  exact native_full_raw_circuit_word.comp (native_raw_circuit_input_outputs.comp hC)
lemma circuit_input_output_word_converter_code {n : ℕ} (C : ArithmeticCircuit n)
    (hCompact : n≤C.gates.length+1) :
    circuitInputOutputWordConverter C.encode=(circuitWithInputOutputs C).encode := by
  have hDecode : decodeAllRawCircuit C.encode=some (C.fullRaw,[]) := by
    simpa only [List.append_nil] using decode_all_raw_circuit_code C []
  simp only [circuitInputOutputWordConverter,hDecode,Option.getD_some]
  rw [raw_circuit_input_outputs_typed C hCompact,full_raw_circuit_word_typed]
end APSCounting893.Main
end Component_38

section Component_39
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
abbrev WeightedCircuitQuery := Word × (List RawRational × (ℕ × ℕ))
def encWeightedCircuitQuery : WeightedCircuitQuery ↪ Word :=
  encPair encBits (encPair (encList encFullRawRational) (encPair encNat encNat))
def weightedCircuitRawData (x : WeightedCircuitQuery) : RawWeightedSparseInput :=
  let C := (((decodeAllRawCircuit x.1).getD ((0,([],[])),[])).1)
  let A := rawCircuitInputOutputs C
  ((C.2.2.length,A.2.1.length-C.2.1.length),x.2)
lemma native_weighted_circuit_raw_data :
    ComputableTidilyInPolyTime weightedCircuitRawData encWeightedCircuitQuery encRawWeightedSparseInput := by
  have hi := id' (encIn:=encWeightedCircuitQuery)
  have hC := (optionGetDWithInput (native_decode_all_raw_circuit.comp hi.fst')
    (const (((0,([],[])),[]) : FullRawCircuit × Word))).fst'
  have hA := native_raw_circuit_input_outputs.comp hC
  have hOld := (length_list encFullRawGate).comp hC.snd'.fst'
  have hNew := (length_list encFullRawGate).comp hA.snd'.fst'
  have hR := unary_sub.comp (hNew.prod hOld)
  have hM := (length_list encNat).comp hC.snd'.snd'
  exact (hM.prod hR).prod hi.snd'
lemma weighted_circuit_raw_data_typed {r : ℕ} (C : ArithmeticCircuit r)
    (hCompact : r≤C.gates.length+1) (cs : List ℚ) (j : Fin r) (E : ℕ) :
    weightedCircuitRawData (C.encode,(cs.map rationalEncodingData,(j.val,E)))=
      ((C.outputs.length,r),(cs.map rationalEncodingData,(j.val,E))) := by
  have hDecode : decodeAllRawCircuit C.encode=some (C.fullRaw,[]) := by
    simpa only [List.append_nil] using decode_all_raw_circuit_code C []
  simp only [weightedCircuitRawData,hDecode,Option.getD_some,rawCircuitInputOutputs,
    ArithmeticCircuit.fullRaw,List.length_map,List.length_append,List.length_range,
    min_eq_left hCompact,Nat.add_sub_cancel_left]
lemma native_weighted_parameter_circuit_queries :
    ∃ f : WeightedCircuitQuery → Word,
      ComputableTidilyInPolyTime f encWeightedCircuitQuery encBits ∧
      ∀ (r : ℕ) (C : ArithmeticCircuit r),r≤C.gates.length+1 →
        ∀ (cs : List ℚ) (j : Fin r) (E : ℕ),
          f (C.encode,(cs.map rationalEncodingData,(j.val,E)))=
            (weightedParameterCircuit C cs j E).encode := by
  obtain ⟨sparse,hSparse,hSparseCode⟩ := uniform_sparse_circuit_encoding
  obtain ⟨compose,hCompose,hComposeCode⟩ := uniform_circuit_composition_encoding
  let f : WeightedCircuitQuery → Word := fun x => (compose (pairWord
    (sparse ([true,false,false]++rawWeightedOutputSparseWord (weightedCircuitRawData x)))
    ([false,false,false]++circuitInputOutputWordConverter x.1))).drop 3
  have hi := id' (encIn:=encWeightedCircuitQuery)
  have hSparseWord := hSparse.comp (bitsAppend (const [true,false,false])
    (native_raw_weighted_output_sparse_word.comp native_weighted_circuit_raw_data))
  have hAug := bitsAppend (const [false,false,false])
    (native_circuit_input_output_word_converter.comp hi.fst')
  have hPair := bitsAppend ((bitsFrame encBits).comp hSparseWord) hAug
  have hF : ComputableTidilyInPolyTime f encWeightedCircuitQuery encBits :=
    bitsDropWithInput (hCompose.comp hPair) (const (3 : ℕ))
  refine ⟨f,hF,?_⟩
  intro r C hCompact cs j E
  dsimp only [f]
  rw [weighted_circuit_raw_data_typed C hCompact cs j E,raw_weighted_output_sparse_word_typed,
    circuit_input_output_word_converter_code C hCompact]
  have hSparseRat := hSparseCode .rational (C.outputs.length+r)
    (weightedOutputSparse C.outputs.length r cs j E)
  simp only [CoefficientPresentation.encode,List.cons_append,List.nil_append] at hSparseRat
  simp only [List.cons_append,List.nil_append]
  rw [hSparseRat]
  have hComposeRat := hComposeCode .rational (C.outputs.length+r) r
    (sparseToArithmeticCircuit (weightedOutputSparse C.outputs.length r cs j E))
    (circuitWithInputOutputs C)
  simp only [CoefficientPresentation.encode,List.cons_append,List.nil_append] at hComposeRat
  rw [hComposeRat]
  simp only [List.drop_succ_cons,List.drop_zero]
  rfl
end APSCounting893.Main
end Component_39

section Component_40
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def numberCircuitInputData (x : Word) : List RawRational × Word :=
  (decoderList decodeRawRational (x.drop 3)).getD ([],[])
lemma native_number_circuit_input_data :
    ComputableTidilyInPolyTime numberCircuitInputData encBits
      (encPair (encList encFullRawRational) encBits) := by
  have hDrop := bitsDropWithInput (id' (encIn:=encBits)) (const (3 : ℕ))
  have hList := native_decoderList encFullRawRational decodeRawRational native_decodeRawRational
  exact optionGetDWithInput (hList.comp hDrop) (const ([],[]))
lemma number_circuit_input_data_typed (f : Polynomial ℚ) (hf : Irreducible f)
    {n : ℕ} (C : ArithmeticCircuit n) :
    numberCircuitInputData ([false]++(CoefficientPresentation.number f hf).encode++C.encode)=
      ((polynomialCoordinateList f).map rationalEncodingData,C.encode) := by
  simp only [numberCircuitInputData,CoefficientPresentation.encode,List.cons_append,List.nil_append,
    List.drop_succ_cons,List.drop_zero]
  rw [decode_full_rational_list_code]
  rfl
lemma coefficient_lift_compact {n : ℕ} (C : ArithmeticCircuit n)
    (hCompact : n≤C.gates.length+1) :
    n+1≤(coefficientLiftCircuit C).gates.length+1 := by
  simp only [coefficientLiftCircuit,composeCircuit,circuitSubstituteInputs,List.length_append,
    List.length_map,List.length_cons,List.length_nil,constantParameterCircuit]
  omega
lemma native_number_field_circuit_reduction_proof :
    ∃ h : Word → Word,ComputableTidilyInPolyTime h encBits encBits ∧
      ∀ (f : Polynomial ℚ) (hf : Irreducible f) (n : ℕ) (C : ArithmeticCircuit n),
        n≤C.gates.length+1 →
        h ([false]++(CoefficientPresentation.number f hf).encode++C.encode)=
          [false]++CoefficientPresentation.rational.encode++(numberFieldAPSReductionCircuit f C).encode := by
  obtain ⟨lift,hLift,hLiftCode⟩ := uniform_coefficient_lift_circuit_encoding
  obtain ⟨weighted,hWeighted,hWeightedCode⟩ := native_weighted_parameter_circuit_queries
  let lifted : Word → Word := fun x => lift (numberCircuitInputData x).2
  let decoded : Word → FullRawCircuit := fun x =>
    (((decodeAllRawCircuit (lifted x)).getD ((0,([],[])),[])).1)
  let query : Word → WeightedCircuitQuery := fun x =>
    (lifted x,((numberCircuitInputData x).1,
      ((decoded x).1-1,((numberCircuitInputData x).1.length-1)*2^(decoded x).2.1.length)))
  let h : Word → Word := fun x => [false,false,false]++weighted (query x)
  have hLifted := hLift.comp native_number_circuit_input_data.snd'
  have hDecoded := (optionGetDWithInput (native_decode_all_raw_circuit.comp hLifted)
    (const (((0,([],[])),[]) : FullRawCircuit × Word))).fst'
  have hCoeffs := native_number_circuit_input_data.fst'
  have hLength := (length_list encFullRawRational).comp hCoeffs
  have hDegree := unary_to_binary.comp (unary_sub.comp (hLength.prod (const (1 : ℕ))))
  have hGates := (length_list encFullRawGate).comp hDecoded.snd'.fst'
  have hPower := binary_two_pow.comp hGates
  have hE := binary_mul' hDegree hPower
  have hJ := binary_sub' hDecoded.fst' (const (1 : ℕ))
  have hQuery : ComputableTidilyInPolyTime query encBits encWeightedCircuitQuery :=
    hLifted.prod (hCoeffs.prod (hJ.prod hE))
  have hNative : ComputableTidilyInPolyTime h encBits encBits :=
    bitsAppend (const [false,false,false]) (hWeighted.comp hQuery)
  refine ⟨h,hNative,?_⟩
  intro f hf n C hCompact
  let x := [false]++(CoefficientPresentation.number f hf).encode++C.encode
  let L := coefficientLiftCircuit C
  have hLiftCodeHere : lifted x=L.encode := by
    dsimp only [lifted,x]
    rw [number_circuit_input_data_typed,hLiftCode n C hCompact]
  have hDecodedHere : decoded x=L.fullRaw := by
    dsimp only [decoded]
    rw [hLiftCodeHere]
    have he : decodeAllRawCircuit L.encode=some (L.fullRaw,[]) := by
      simpa only [List.append_nil] using decode_all_raw_circuit_code L []
    rw [he]
    rfl
  have hQueryHere : query x=(L.encode,((polynomialCoordinateList f).map rationalEncodingData,
      ((Fin.last n).val,f.natDegree*2^L.gates.length))) := by
    dsimp only [query]
    rw [hLiftCodeHere,hDecodedHere]
    dsimp only [x]
    rw [number_circuit_input_data_typed]
    simp only [ArithmeticCircuit.fullRaw,List.length_map,polynomialCoordinateList,List.length_range,
      Nat.add_sub_cancel_right,Fin.val_last]
  have hAnswer := hWeightedCode (n+1) L (coefficient_lift_compact C hCompact)
    (polynomialCoordinateList f) (Fin.last n) (f.natDegree*2^L.gates.length)
  change [false,false,false]++weighted (query x)=_
  rw [hQueryHere,hAnswer]
  rfl
end APSCounting893.Main
end Component_40

section Component_41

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
end Component_41

section Component_42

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
end Component_42

section Component_43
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
end Component_43

section Component_44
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
end Component_44

section Component_45
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma InCountingHierarchy.native_preimage_general {A : Language} (hA : InCountingHierarchy A)
    (f : Word → Word) (hf : ComputableTidilyInPolyTime f encBits encBits) :
    InCountingHierarchy (fun x => A (f x)) := by
  obtain ⟨j,hj⟩ := hA
  have h := hj.native_tagged_preimage (fun x => [false,false]++f x)
    (bitsAppend (const [false,false]) hf).computableInPolyTime
  have he : (fun x => taggedOracle A ([false,false]++f x)) = (fun x => A (f x)) := by
    funext x
    rfl
  rw [he] at h
  exact ⟨_,h⟩

lemma InCountingHierarchy.complement_general {A : Language} (hA : InCountingHierarchy A) :
    InCountingHierarchy (fun x => ¬ A x) := by
  obtain ⟨j,hj⟩ := hA
  have h := hj.native_tagged_preimage (fun x : Word => [false,true]++x)
    (bitsAppend (const [false,true]) (id' (encIn:=encBits))).computableInPolyTime
  have he : (fun x => taggedOracle A ([false,true]++x)) = (fun x => ¬ A x) := by
    funext x
    rfl
  rw [he] at h
  exact ⟨_,h⟩

lemma InCountingHierarchy.union_general {A B : Language}
    (hA : InCountingHierarchy A) (hB : InCountingHierarchy B) :
    InCountingHierarchy (fun x => A x ∨ B x) := by
  have h := (counting_hierarchy_intersection _ _
    hA.complement_general hB.complement_general).complement_general
  have he : (fun x => ¬ (¬ A x ∧ ¬ B x)) = (fun x => A x ∨ B x) := by
    funext x
    apply propext
    tauto
  rw [he] at h
  exact h

lemma native_bool_language_in_ch (f : Word → Bool)
    (hf : ComputableTidilyInPolyTime f encBits encBool) :
    InCountingHierarchy (fun x => f x = true) := by
  have hFalse : AtCHLevel 0 (fun _ : Word => False) := by
    simpa only [Bool.false_eq_true] using constant_atCHLevel 0 false
  have h := hFalse.native_tagged_preimage (fun x => [true,f x])
    (bitsCons (const true) (bitsCons hf (const []))).computableInPolyTime
  have he : (fun x => taggedOracle (fun _ => False) [true,f x]) =
      (fun x => f x = true) := by
    funext x
    rfl
  rw [he] at h
  exact ⟨_,h⟩

end APSCounting893.Main
end Component_45

section Component_46
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma uniform_compact_number_field_aps_in_ch_proof :
    ∃ L : Language,InCountingHierarchy L ∧
      ∀ (f : Polynomial ℚ) (hf : Irreducible f) (n : ℕ) (C : ArithmeticCircuit n),
        n≤C.gates.length+1 → ValidCircuit (.number f hf) C →
        (∀ g∈C.gates,match g with | .div _ _ => False | _ => True) →
        (L ([false]++(CoefficientPresentation.number f hf).encode++C.encode) ↔
          PolynomialAPS (.number f hf) (circuitPolynomials (.number f hf) C)) := by
  obtain ⟨A,hACH,hACircuit,hASparse⟩ := aps_rational_in_counting_hierarchy
  obtain ⟨q,hq,hCode⟩ := native_number_field_circuit_reduction_proof
  refine ⟨fun x => A (q x),hACH.native_preimage_general q hq,?_⟩
  intro f hf n C hCompact hValid hNoDiv
  obtain ⟨hW,hWNoDiv,hAPS⟩ := number_field_rational_circuit_reduction f hf C hValid (by
    intro g hg
    have h := hNoDiv g hg
    cases g <;> first | trivial | exact h)
  change A (q ([false]++(CoefficientPresentation.number f hf).encode++C.encode)) ↔ _
  rw [hCode f hf n C hCompact]
  exact (hACircuit (n+1) (numberFieldAPSReductionCircuit f C) hW).trans hAPS
end APSCounting893.Main
end Component_46

open APSCounting893.Main
theorem solution :
    ∃ L : Language,InCountingHierarchy L ∧
      ∀ (f : Polynomial ℚ) (hf : Irreducible f) (n : ℕ) (C : ArithmeticCircuit n),
        n≤C.gates.length+1 → ValidCircuit (.number f hf) C →
        (∀ g∈C.gates,match g with | .div _ _ => False | _ => True) →
        (L ([false]++(CoefficientPresentation.number f hf).encode++C.encode) ↔
          PolynomialAPS (.number f hf) (circuitPolynomials (.number f hf) C)) := by
  exact APSCounting893.Main.uniform_compact_number_field_aps_in_ch_proof
