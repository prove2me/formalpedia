-- Prove2me | solution 1 for APSCounting893.Main.implicit_binary_to_residue_graph
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:52:14.914299+00:00
-- url     : https://prove2.me/submissions/db87f686-03f2-40c1-a316-7b99982566c2

import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_18.hex_3f.Def_APSCounting893_Main_ImplicitCountingArithmetic
import Definitions.hex_ae.hex_18.Def_APSCounting893_Main_IndexedResidueArithmetic
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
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
import Theorems.hex_63.hex_9f.Thm_APSCounting893_Main_bounded_majority_oracle_pp
import Theorems.hex_9e.hex_89.Thm_APSCounting893_Main_bounded_quantification_oracle_pp
import Theorems.hex_02.hex_a0.Thm_APSCounting893_Main_native_polynomial_oracle_preimage
import Theorems.hex_3e.hex_ff.Thm_APSCounting893_Main_stack_program_polynomial_simulation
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
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def mappedNaturalBitQuery (phi : Word × ℕ → Option (Word × ℕ)) (z : Word) : Word :=
  (parseNaturalBitQuery z).elim [true,false] fun u =>
    (phi u).elim [true,false] fun v => [false,false]++naturalBitQuery v.1 v.2

lemma native_mappedNaturalBitQuery (phi : Word × ℕ → Option (Word × ℕ))
    (hphi : ComputableTidilyInPolyTime phi (encPair encBits encNat)
      (encOption (encPair encBits encNat))) :
    ComputableTidilyInPolyTime (mappedNaturalBitQuery phi) encBits encBits := by
  let encI := encPair encBits encNat
  have hv := snd encI encI
  have htarget := bitsAppend (const [false,false]) (bitsAppend
    ((bitsFrame encBits).comp hv.fst') (native_graph_encodeNat.comp hv.snd'))
  have hinner := optionElimWithInput
    (body:=fun (_ : Word × ℕ) (v : Word × ℕ) => [false,false]++naturalBitQuery v.1 v.2)
    hphi (const [true,false]) htarget
  have hbody := hinner.comp (snd encBits encI)
  exact optionElimWithInput
    (body:=fun (_ : Word) (u : Word × ℕ) => (phi u).elim [true,false]
      (fun v => [false,false]++naturalBitQuery v.1 v.2))
    native_parseNaturalBitQuery (const [true,false]) hbody

lemma mappedNaturalBitQuery_correct (F G : Word → ℕ)
    (phi : Word × ℕ → Option (Word × ℕ))
    (hbits : ∀ x q,(G x).testBit q=(phi (x,q)).elim false (fun v => (F v.1).testBit v.2))
    (z : Word) :
    NaturalBitLanguage G z ↔ taggedOracle (NaturalBitLanguage F) (mappedNaturalBitQuery phi z) := by
  have hi (u : Word × ℕ) :
      taggedOracle (NaturalBitLanguage F)
        ((phi u).elim [true,false] (fun v => [false,false]++naturalBitQuery v.1 v.2)) ↔
          (G u.1).testBit u.2=true := by
    rw [hbits]
    cases hm : phi u with
    | none => simp [taggedOracle]
    | some v => simp only [Option.elim_some,List.cons_append,List.nil_append,taggedOracle,naturalBitQuery_correct]
  unfold mappedNaturalBitQuery
  cases hp : parseNaturalBitQuery z with
  | none =>
    simp only [Option.elim_none,taggedOracle,Bool.false_eq_true,iff_false]
    rintro ⟨x,q,hz,hbit⟩
    rw [hz,parseNaturalBitQuery_code] at hp
    cases hp
  | some u =>
    simp only [Option.elim_some]
    rw [hi u]
    have hz := parseNaturalBitQuery_inverse z u.1 u.2 hp
    rw [hz,naturalBitQuery_correct]

lemma AtCHLevel.natural_bit_map {F G : Word → ℕ} {j : ℕ}
    (hF : AtCHLevel j (NaturalBitLanguage F)) (phi : Word × ℕ → Option (Word × ℕ))
    (hphi : ComputableTidilyInPolyTime phi (encPair encBits encNat)
      (encOption (encPair encBits encNat)))
    (hbits : ∀ x q,(G x).testBit q=(phi (x,q)).elim false (fun v => (F v.1).testBit v.2)) :
    AtCHLevel (j+2) (NaturalBitLanguage G) := by
  have hh := hF.native_tagged_preimage (mappedNaturalBitQuery phi)
    (native_mappedNaturalBitQuery phi hphi).computableInPolyTime
  have he : (fun z => taggedOracle (NaturalBitLanguage F) (mappedNaturalBitQuery phi z))=
      NaturalBitLanguage G := by
    funext z
    exact propext (mappedNaturalBitQuery_correct F G phi hbits z).symm
  rw [he] at hh
  exact hh

end APSCounting893.Main
end Component_14

section Component_15
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def weightedBitValue (F : Word → ℕ) (phi : Word → Word × (ℕ × ℕ)) (x : Word) : ℕ :=
  if (F (phi x).1).testBit (phi x).2.1 then (phi x).2.2 else 0

def weightedBitGraphQuery (phi : Word → Word × (ℕ × ℕ)) (q : Word) : Word :=
  let t := phi (Turing.MultiTapeTM.unframe q)
  let u := ofBits (Turing.MultiTapeTM.dropFrame q)
  if t.2.2=0 then if u=0 then [true,true] else [true,false]
  else if u=t.2.2 then [false,false]++naturalBitQuery t.1 t.2.1
  else if u=0 then [false,true]++naturalBitQuery t.1 t.2.1
  else [true,false]

lemma native_weightedBitGraphQuery (phi : Word → Word × (ℕ × ℕ))
    (hphi : ComputableTidilyInPolyTime phi encBits (encPair encBits (encPair encNat encNat))) :
    ComputableTidilyInPolyTime (weightedBitGraphQuery phi) encBits encBits := by
  have ht := hphi.comp ComputableTidilyInPolyTime.unframe
  have hu := bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
  have hquery := bitsAppend ((bitsFrame encBits).comp ht.fst')
    (native_graph_encodeNat.comp ht.snd'.fst')
  have hzero := decide_eq' hu (const 0)
  have hpos := bitsAppend (const [false,false]) hquery
  have hneg := bitsAppend (const [false,true]) hquery
  have hbody := ite_decide (decide_eq' hu ht.snd'.snd') hpos
    (ite_decide hzero hneg (const [true,false]))
  have hbase : ComputableTidilyInPolyTime
      (fun q : Word => if ofBits (Turing.MultiTapeTM.dropFrame q)=0 then [true,true] else [true,false]) encBits encBits :=
    ite_decide hzero (const [true,true]) (const [true,false])
  exact (ite_decide (decide_eq' ht.snd'.snd' (const 0)) hbase hbody).of_enc_eq (fun q => rfl)

lemma weightedBitGraphQuery_correct (F : Word → ℕ) (phi : Word → Word × (ℕ × ℕ))
    (q : Word) :
    taggedOracle (NaturalBitLanguage F) (weightedBitGraphQuery phi q) ↔
      NaturalGraphLanguage (weightedBitValue F phi) q := by
  unfold weightedBitGraphQuery NaturalGraphLanguage weightedBitValue
  generalize phi (Turing.MultiTapeTM.unframe q)=t
  generalize ofBits (Turing.MultiTapeTM.dropFrame q)=u
  by_cases hw : t.2.2=0
  · simp only [if_pos hw]
    by_cases hu : u=0 <;> cases hb : (F t.1).testBit t.2.1 <;>
      simp [hw,hu,hb,taggedOracle,eq_comm]
  · simp only [if_neg hw]
    by_cases hu : u=t.2.2
    · simp only [if_pos hu]
      simp only [List.cons_append,List.nil_append,taggedOracle,naturalBitQuery_correct]
      cases hb : (F t.1).testBit t.2.1 <;> simp [hb,hu,hw,eq_comm]
    · simp only [if_neg hu]
      by_cases hz : u=0
      · simp only [if_pos hz,List.cons_append,List.nil_append,taggedOracle,naturalBitQuery_correct]
        cases hb : (F t.1).testBit t.2.1 <;> simp [hb,hz,hw,eq_comm]
      · simp only [if_neg hz,taggedOracle,Bool.false_eq_true]
        cases hb : (F t.1).testBit t.2.1 <;> simp [hb,hu,hz,eq_comm]

lemma AtCHLevel.weighted_bit_graph {F : Word → ℕ} {j : ℕ}
    (hF : AtCHLevel j (NaturalBitLanguage F)) (phi : Word → Word × (ℕ × ℕ))
    (hphi : ComputableTidilyInPolyTime phi encBits (encPair encBits (encPair encNat encNat))) :
    AtCHLevel (j+2) (NaturalGraphLanguage (weightedBitValue F phi)) := by
  have hh := hF.native_tagged_preimage (weightedBitGraphQuery phi)
    (native_weightedBitGraphQuery phi hphi).computableInPolyTime
  convert hh using 1
  funext q
  exact propext (weightedBitGraphQuery_correct F phi q).symm

lemma weightedBitValue_le (F : Word → ℕ) (phi : Word → Word × (ℕ × ℕ)) (x : Word) :
    weightedBitValue F phi x ≤ (phi x).2.2 := by
  unfold weightedBitValue
  split <;> omega

end APSCounting893.Main
end Component_15

section Component_16
set_option autoImplicit false
namespace APSCounting893.Main

/-- Binary repeated squaring keeps every running value reduced modulo max(2,p). -/
def modularPowerStep (p : ℕ) (state : ℕ × ℕ) (b : Bool) : ℕ × ℕ :=
  (if b then state.1*state.2%max 2 p else state.1%max 2 p,
    state.2*state.2%max 2 p)

def modularPower (a e p : ℕ) : ℕ :=
  (e.bits.foldl (modularPowerStep p) (1%max 2 p,a%max 2 p)).1

end APSCounting893.Main
end Component_16

section Component_17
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
end Component_17

section Component_18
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
end Component_18

section Component_19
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
end Component_19

section Component_20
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
end Component_20

section Component_21
set_option autoImplicit false
namespace APSCounting893.Main
lemma unframe_pairWord (x y : Word) : Turing.MultiTapeTM.unframe (pairWord x y)=x :=
  Turing.MultiTapeTM.unframe_frame_append x y
lemma dropFrame_pairWord (x y : Word) : Turing.MultiTapeTM.dropFrame (pairWord x y)=y :=
  Turing.MultiTapeTM.dropFrame_frame_append x y
end APSCounting893.Main
end Component_21

section Component_22
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def residueBitWeightMap (q : Word) : Word × (ℕ × ℕ) :=
  let z := Turing.MultiTapeTM.unframe q
  let k := ofBits (Turing.MultiTapeTM.dropFrame q)
  (indexedResidueSource z,(k,modularPower 2 k (indexedResiduePrime z)))

def residueBitIndexWidth (c d : ℕ) (z : Word) : ℕ :=
  polyBound c d (indexedResidueSource z).length

lemma native_indexedResidueSource : ComputableTidilyInPolyTime
    indexedResidueSource encBits encBits :=
  bitsAppend ((bitsFrame encBits).comp
    (ComputableTidilyInPolyTime.unframe.comp ComputableTidilyInPolyTime.unframe))
    ComputableTidilyInPolyTime.dropFrame

lemma native_residueBitWeightMap : ComputableTidilyInPolyTime residueBitWeightMap encBits
    (encPair encBits (encPair encNat encNat)) := by
  have hz := ComputableTidilyInPolyTime.unframe
  have hk := bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
  have hsource := native_indexedResidueSource.comp hz
  have hp := bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp
    (ComputableTidilyInPolyTime.unframe.comp hz))
  have hweight := native_modularPower.comp (hp.prod ((const 2).prod hk))
  exact hsource.prod (hk.prod hweight)

lemma native_residueBitIndexWidth (c d : ℕ) : ComputableTidilyInPolyTime
    (residueBitIndexWidth c d) encBits encUnary :=
  (native_polyBound_unary c d).comp (length_bits.comp native_indexedResidueSource)

lemma indexedResidueSource_length (z : Word) : (indexedResidueSource z).length ≤ 3*z.length+1 := by
  have h1 := length_unframe_add_dropFrame_le z
  have h2 := length_unframe_add_dropFrame_le (Turing.MultiTapeTM.unframe z)
  simp only [indexedResidueSource,List.length_append,length_frame]
  omega

lemma residueBitIndexWidth_bound (c d : ℕ) (z : Word) :
    residueBitIndexWidth c d z ≤ polyBound (c*3^d) d z.length := by
  have h := indexedResidueSource_length z
  have hb : (indexedResidueSource z).length+1 ≤ 3*(z.length+1) := by omega
  apply (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hb d)).trans
  simp only [residueBitIndexWidth,polyBound,mul_pow,Nat.mul_assoc]
  exact Nat.le_refl _

lemma indexedResidue_code (F : Word → ℕ) (x i : Word) (p : ℕ) :
    indexedResidue F (Turing.MultiTapeTM.frame (pairWord x p.bits)++i)=
      F (Turing.MultiTapeTM.frame x++i)%max 2 p := by
  simp only [indexedResidue,indexedResidueSource,indexedResiduePrime,unframe_frame_append,
    dropFrame_frame_append,unframe_pairWord,dropFrame_pairWord,ofBits,Nat.foldr_bit_bits]

lemma residueBitWeightMap_code (z : Word) (k : ℕ) :
    residueBitWeightMap (Turing.MultiTapeTM.frame z++k.bits)=
      (indexedResidueSource z,(k,modularPower 2 k (indexedResiduePrime z))) := by
  simp only [residueBitWeightMap,unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]

end APSCounting893.Main
end Component_22

section Component_23
set_option autoImplicit false
namespace APSCounting893.Main

noncomputable def indexedNaturalSumWithWidth (F : Word → ℕ) (width : Word → ℕ) (x : Word) : ℕ :=
  ∑ i : Fin (2^width x),F (Turing.MultiTapeTM.frame x++Cslib.BitString.lowBits (width x) i.val)

end APSCounting893.Main
end Component_23

section Component_24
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
end Component_24

section Component_25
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
end Component_25

section Component_26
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
end Component_26

section Component_27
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
end Component_27

section Component_28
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
end Component_28

section Component_29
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
end Component_29

section Component_30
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
end Component_30

section Component_31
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
end Component_31

section Component_32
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
end Component_32

section Component_33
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
end Component_33

section Component_34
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
end Component_34

section Component_35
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
end Component_35

section Component_36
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
end Component_36

section Component_37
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
end Component_37

section Component_38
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
end Component_38

section Component_39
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
end Component_39

section Component_40
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

noncomputable def indexedResidueWeightedSum (F : Word → ℕ) (c d : ℕ) : Word → ℕ :=
  indexedNaturalSumWithWidth (weightedBitValue F residueBitWeightMap) (residueBitIndexWidth c d)

lemma indexedResiduePrime_lt_pow (z : Word) : indexedResiduePrime z < 2^z.length := by
  have h1 := length_unframe_add_dropFrame_le z
  have h2 := length_unframe_add_dropFrame_le (Turing.MultiTapeTM.unframe z)
  have hh := Nat.foldr_bit_lt (Turing.MultiTapeTM.dropFrame (Turing.MultiTapeTM.unframe z))
  exact hh.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

lemma indexedResidueModulus_lt_pow (z : Word) : max 2 (indexedResiduePrime z) < 2^(z.length+2) := by
  apply max_lt
  · simpa only [pow_one] using
      Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : 1 < z.length+2)
  · exact (indexedResiduePrime_lt_pow z).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))

lemma weighted_residue_bits_bound (F : Word → ℕ) (q : Word) :
    (weightedBitValue F residueBitWeightMap q).bits.length ≤ polyBound 3 1 q.length := by
  have hz := length_unframe_add_dropFrame_le q
  have hle := weightedBitValue_le F residueBitWeightMap q
  have hpow : modularPower 2 (ofBits (Turing.MultiTapeTM.dropFrame q))
      (indexedResiduePrime (Turing.MultiTapeTM.unframe q)) <
        max 2 (indexedResiduePrime (Turing.MultiTapeTM.unframe q)) := by
    rw [modularPower_eq_pow_mod]
    exact Nat.mod_lt _ (by omega)
  have hb : weightedBitValue F residueBitWeightMap q < 2^(q.length+2) :=
    (hle.trans_lt hpow).trans
      ((indexedResidueModulus_lt_pow (Turing.MultiTapeTM.unframe q)).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega)))
  have hbits : (weightedBitValue F residueBitWeightMap q).bits.length ≤ q.length+2 := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr hb
  exact hbits.trans (by simp only [polyBound,pow_one];omega)

lemma weighted_residue_term_bound (F : Word → ℕ) (z i : Word) :
    weightedBitValue F residueBitWeightMap (Turing.MultiTapeTM.frame z++i) ≤
      2^polyBound 3 1 z.length := by
  have hle := weightedBitValue_le F residueBitWeightMap (Turing.MultiTapeTM.frame z++i)
  have hpow : modularPower 2 (ofBits i) (indexedResiduePrime z) < max 2 (indexedResiduePrime z) := by
    rw [modularPower_eq_pow_mod]
    exact Nat.mod_lt _ (by omega)
  simp only [residueBitWeightMap,unframe_frame_append,dropFrame_frame_append] at hle
  have hh : weightedBitValue F residueBitWeightMap (Turing.MultiTapeTM.frame z++i) <
      max 2 (indexedResiduePrime z) := hle.trans_lt hpow
  exact (hh.trans ((indexedResidueModulus_lt_pow z).trans_le
    (Nat.pow_le_pow_right (by decide) (by simp only [polyBound,pow_one];omega)))).le

lemma AtCHLevel.indexed_residue_weighted_sum {F : Word → ℕ} {j : ℕ}
    (hF : AtCHLevel j (NaturalBitLanguage F)) (c d : ℕ) :
    AtCHLevel (j+13) (NaturalGraphLanguage (indexedResidueWeightedSum F c d)) := by
  have ht := hF.weighted_bit_graph residueBitWeightMap native_residueBitWeightMap
  have hl := natural_short_less_in_ch (weightedBitValue F residueBitWeightMap) (j+2) 3 1
    (weighted_residue_bits_bound F) ht
  have hs := variable_sum_graph_in_ch (weightedBitValue F residueBitWeightMap) (j+5)
    (c*3^d) d 3 1 (residueBitIndexWidth c d) (fun z => polyBound 3 1 z.length)
    (native_residueBitIndexWidth c d) ((native_polyBound_unary 3 1).comp length_bits)
    (residueBitIndexWidth_bound c d) (fun _ => Nat.le_refl _) hl
    (fun z i _ => weighted_residue_term_bound F z i)
  simpa only [indexedResidueWeightedSum,Nat.add_assoc] using hs

lemma indexedResidueWeightedSum_bits_bound (F : Word → ℕ) (c d : ℕ) (z : Word) :
    (indexedResidueWeightedSum F c d z).bits.length ≤
      polyBound (c*3^d+4) (max d 1) z.length := by
  exact variable_natural_sum_bits_bound (weightedBitValue F residueBitWeightMap)
    (residueBitIndexWidth c d) (fun z => polyBound 3 1 z.length) (c*3^d) d 3 1
    (residueBitIndexWidth_bound c d) (fun _ => Nat.le_refl _)
    (fun z i _ => weighted_residue_term_bound F z i) z

end APSCounting893.Main
end Component_40

section Component_41
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace APSCounting893.Main

lemma binary_prefix_expansion (A H : ℕ) :
    ∑ k ∈ Finset.range H,(if A.testBit k then 2^k else 0) = A%2^H := by
  induction H with
  | zero => simp only [Finset.sum_range_zero,pow_zero,Nat.mod_one]
  | succ H ih =>
    rw [Finset.sum_range_succ,ih,pow_succ,Nat.mod_mul]
    have hmod := Nat.mod_lt (A/2^H) (by decide : 0 < 2)
    by_cases hb : A/2^H%2=1
    · simp only [Nat.testBit_eq_decide_div_mod_eq,hb,decide_true,if_true,mul_one]
    · have hz : A/2^H%2=0 := by omega
      simp only [Nat.testBit_eq_decide_div_mod_eq,hz,Nat.zero_ne_one,decide_false,Bool.false_eq_true,ite_false,mul_zero,add_zero]

lemma binary_residue_expansion (A H p : ℕ) (hA : A < 2^H) :
    A%p = (∑ k ∈ Finset.range H,(if A.testBit k then (2^k)%p else 0))%p := by
  have hbin : ∑ k ∈ Finset.range H,(if A.testBit k then 2^k else 0)=A := by
    rw [binary_prefix_expansion,Nat.mod_eq_of_lt hA]
  have hc : ((∑ k ∈ Finset.range H,(if A.testBit k then (2^k)%p else 0) : ℕ) : ZMod p)=
      ((∑ k ∈ Finset.range H,(if A.testBit k then 2^k else 0) : ℕ) : ZMod p) := by
    simp only [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro k hk
    cases hb : A.testBit k <;> simp [hb,ZMod.natCast_mod]
  exact (ZMod.natCast_eq_natCast_iff' _ _ p).mp
    (hc.trans (congrArg (fun n : ℕ => (n : ZMod p)) hbin)).symm

end APSCounting893.Main
end Component_41

section Component_42
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime Cslib.BitString

def shortGraphPostQuery (phi : Word × ℕ → ℕ) (q : Word) : Word :=
  let root := Turing.MultiTapeTM.unframe q
  let x := Turing.MultiTapeTM.unframe root
  let v := ofBits (Turing.MultiTapeTM.dropFrame q)
  let u := ofBits (Turing.MultiTapeTM.dropFrame root)
  if phi (x,v)=u then [false,false]++Turing.MultiTapeTM.frame x++v.bits
  else [true,false]

lemma native_shortGraphPostQuery (phi : Word × ℕ → ℕ)
    (hphi : ComputableTidilyInPolyTime phi (encPair encBits encNat) encNat) :
    ComputableTidilyInPolyTime (shortGraphPostQuery phi) encBits encBits := by
  have hr := ComputableTidilyInPolyTime.unframe
  have hx := ComputableTidilyInPolyTime.unframe.comp hr
  have hv := bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
  have hu := bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp hr)
  have hvalue := hphi.comp (hx.prod hv)
  have hquery := bitsAppend (const [false,false])
    (bitsAppend ((bitsFrame encBits).comp hx) (natBits.comp hv))
  exact (ite_decide (decide_eq' hvalue hu) hquery (const [true,false])).of_enc_eq (fun q => rfl)

lemma shortGraphPostQuery_semantics (F : Word → ℕ) (phi : Word × ℕ → ℕ)
    (root w : Word) :
    taggedOracle (NaturalGraphLanguage F) (shortGraphPostQuery phi (pairWord root w)) ↔
      phi (Turing.MultiTapeTM.unframe root,ofBits w)=ofBits (Turing.MultiTapeTM.dropFrame root) ∧
        F (Turing.MultiTapeTM.unframe root)=ofBits w := by
  simp only [shortGraphPostQuery,unframe_pairWord,dropFrame_pairWord]
  by_cases h : phi (Turing.MultiTapeTM.unframe root,ofBits w)=ofBits (Turing.MultiTapeTM.dropFrame root)
  · rw [if_pos h]
    simp only [List.append_assoc,List.cons_append,List.nil_append,taggedOracle,
      NaturalGraphLanguage,unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
    constructor
    · intro he;exact ⟨h,he⟩
    · intro he;exact he.2
  · simp [h,taggedOracle]

lemma AtCHLevel.short_graph_postcomp {F : Word → ℕ} {j : ℕ}
    (hgraph : AtCHLevel j (NaturalGraphLanguage F)) (a b : ℕ)
    (hF : ∀ x,(F x).bits.length ≤ polyBound a b x.length)
    (phi : Word × ℕ → ℕ)
    (hphi : ComputableTidilyInPolyTime phi (encPair encBits encNat) encNat) :
    AtCHLevel (j+3) (NaturalGraphLanguage (fun x => phi (x,F x))) := by
  have hh := hgraph.native_tagged_exists (shortGraphPostQuery phi)
    (native_shortGraphPostQuery phi hphi).computableInPolyTime (a+1) (b+1) (by omega)
  have he : (fun z => ∃ w : Word,w.length=polyBound (a+1) (b+1) z.length ∧
      taggedOracle (NaturalGraphLanguage F) (shortGraphPostQuery phi (pairWord z w)))=
      NaturalGraphLanguage (fun x => phi (x,F x)) := by
    funext z
    apply propext
    simp only [shortGraphPostQuery_semantics,NaturalGraphLanguage]
    constructor
    · rintro ⟨w,hw,hp,hv⟩
      simpa only [←hv] using hp
    · intro hp
      have hb := (graph_bit_clock_bounds F a b hF z).1
      have hv : F (Turing.MultiTapeTM.unframe z)<2^polyBound (a+1) (b+1) z.length :=
        Nat.size_le.mp (by simpa only [Nat.size_eq_bits_len] using hb)
      refine ⟨lowBits _ (F (Turing.MultiTapeTM.unframe z)),length_lowBits _ _,?_,?_⟩
      · simpa only [ofBits_eq_lsbValue,lsbValue_lowBits hv] using hp
      · simp only [ofBits_eq_lsbValue,lsbValue_lowBits hv]
  rw [he] at hh
  exact hh

end APSCounting893.Main
end Component_42

section Component_43
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime Cslib.BitString

lemma indexedResidueWeightedSum_eq (F : Word → ℕ) (c d : ℕ) (z : Word) :
    indexedResidueWeightedSum F c d z =
      ∑ k ∈ Finset.range (2^residueBitIndexWidth c d z),
        (if (F (indexedResidueSource z)).testBit k then
          (2^k)%max 2 (indexedResiduePrime z) else 0) := by
  calc
    indexedResidueWeightedSum F c d z =
        ∑ i : Fin (2^residueBitIndexWidth c d z),
          (if (F (indexedResidueSource z)).testBit i.val then
            (2^i.val)%max 2 (indexedResiduePrime z) else 0) := by
      unfold indexedResidueWeightedSum indexedNaturalSumWithWidth
      apply Finset.sum_congr rfl
      intro i hi
      have hv : ofBits (lowBits (residueBitIndexWidth c d z) i.val)=i.val := by
        simp only [ofBits_eq_lsbValue,lsbValue_lowBits i.isLt]
      simp only [weightedBitValue,residueBitWeightMap,unframe_frame_append,
        dropFrame_frame_append,hv,modularPower_eq_pow_mod]
    _ = _ := (Finset.sum_range (n:=2^residueBitIndexWidth c d z)
      (fun k : ℕ => if (F (indexedResidueSource z)).testBit k then
        (2^k)%max 2 (indexedResiduePrime z) else 0)).symm

lemma indexedResidue_eq_weighted_sum (F : Word → ℕ) (c d : ℕ)
    (hF : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length) (z : Word) :
    indexedResidue F z =
      indexedResidueWeightedSum F c d z%max 2 (indexedResiduePrime z) := by
  have hb : F (indexedResidueSource z) < 2^(2^residueBitIndexWidth c d z) := by
    apply Nat.size_le.mp
    simpa only [Nat.size_eq_bits_len,residueBitIndexWidth] using hF (indexedResidueSource z)
  rw [indexedResidueWeightedSum_eq]
  exact binary_residue_expansion _ _ _ hb

def indexedResiduePost (q : Word × ℕ) : ℕ :=
  q.2%max 2 (indexedResiduePrime q.1)

lemma native_indexedResiduePost : ComputableTidilyInPolyTime indexedResiduePost
    (encPair encBits encNat) encNat := by
  have hi := id' (encIn:=encPair encBits encNat)
  have hp := bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp
    (ComputableTidilyInPolyTime.unframe.comp hi.fst'))
  exact binary_mod' hi.snd' (native_power_modulus.comp hp)

lemma AtCHLevel.indexed_residue_graph {F : Word → ℕ} {j : ℕ}
    (hbits : AtCHLevel j (NaturalBitLanguage F)) (c d : ℕ)
    (hF : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length) :
    AtCHLevel (j+16) (NaturalGraphLanguage (indexedResidue F)) := by
  have hs := hbits.indexed_residue_weighted_sum c d
  have hp := hs.short_graph_postcomp (c*3^d+4) (max d 1)
    (indexedResidueWeightedSum_bits_bound F c d) indexedResiduePost native_indexedResiduePost
  have he : (fun x => indexedResiduePost (x,indexedResidueWeightedSum F c d x))=
      indexedResidue F := by
    funext x
    exact (indexedResidue_eq_weighted_sum F c d hF x).symm
  rw [he] at hp
  simpa only [Nat.add_assoc] using hp

end APSCounting893.Main
end Component_43

open APSCounting893.Main
theorem solution
    (F : Word → ℕ) (j c d : ℕ)
    (hF : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hbits : AtCHLevel j (NaturalBitLanguage F)) :
    AtCHLevel (j+16) (NaturalGraphLanguage (indexedResidue F)) ∧
    ∀ (x i : Word) (p : ℕ),
      indexedResidue F (Turing.MultiTapeTM.frame (pairWord x p.bits)++i)=
        F (Turing.MultiTapeTM.frame x++i)%max 2 p := by
  exact ⟨hbits.indexed_residue_graph c d hF,indexedResidue_code F⟩
