-- Prove2me | solution 1 for APSCounting893.Main.uniform_crt_to_binary_from_short_residues
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:40:26.777474+00:00
-- url     : https://prove2.me/submissions/78e79680-391a-4122-915b-3d05fdf9de67

import Definitions.hex_e3.hex_5f.Def_APSCounting893_Main_AuxiliaryPrimeBlocks
import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
import Definitions.hex_cd.hex_10.Def_APSCounting893_Main_CRTPrimeProducts
import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_d0.hex_fd.Def_APSCounting893_Main_ExtendedCRTQueryEncoding
import Definitions.hex_18.hex_3f.Def_APSCounting893_Main_ImplicitCountingArithmetic
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Definitions.hex_3a.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Frame_Basic
import Definitions.hex_fe.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Length
import Definitions.hex_49.hex_b4.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Words
import Mathlib.Data.Nat.GCD.BigOperators
import Theorems.hex_87.hex_34.Thm_APSCounting893_Main_auxiliary_numerator_interval_bound
import Theorems.hex_6e.hex_db.Thm_APSCounting893_Main_auxiliary_prime_blocks
import Theorems.hex_63.hex_9f.Thm_APSCounting893_Main_bounded_majority_oracle_pp
import Theorems.hex_9e.hex_89.Thm_APSCounting893_Main_bounded_quantification_oracle_pp
import Theorems.hex_91.hex_72.Thm_APSCounting893_Main_hab_crt_quotient_approximation_and_correction
import Theorems.hex_02.hex_a0.Thm_APSCounting893_Main_native_polynomial_oracle_preimage
import Theorems.hex_73.hex_0f.Thm_APSCounting893_Main_polynomial_odd_prime_supply
import Theorems.hex_13.hex_21.Thm_APSCounting893_Main_prime_basis_from_short_graph
import Theorems.hex_6c.hex_5b.Thm_APSCounting893_Main_prime_block_residue_oracle
import Theorems.hex_8e.hex_b8.Thm_APSCounting893_Main_shared_prime_count_oracle
import Theorems.hex_91.hex_53.Thm_APSCounting893_Main_short_oracle_extension
import Theorems.hex_3e.hex_ff.Thm_APSCounting893_Main_stack_program_polynomial_simulation
import Theorems.hex_64.hex_81.Thm_APSCounting893_Main_uniform_auxiliary_quotient_residues
import Theorems.hex_81.hex_53.Thm_APSCounting893_Main_uniform_bit_from_auxiliary_quotient
import Theorems.hex_e9.hex_2d.Thm_APSCounting893_Main_uniform_prime_ranks
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_pairWord {α : Type} {encA : α ↪ Word} (f g : α → Word)
    (hf : ComputableTidilyInPolyTime f encA encBits) (hg : ComputableTidilyInPolyTime g encA encBits) :
    ComputableTidilyInPolyTime (fun x => pairWord (f x) (g x)) encA encBits :=
  (bitsAppend ((bitsFrame encBits).comp hf) hg).of_enc_eq (fun _ => rfl)

lemma native_extendedQueryDataWord {α : Type} {encA : α ↪ Word} (w : α → Word) (B Q P : α → ℕ)
    (hw : ComputableTidilyInPolyTime w encA encBits)
    (hB : ComputableTidilyInPolyTime B encA encNat) (hQ : ComputableTidilyInPolyTime Q encA encNat)
    (hP : ComputableTidilyInPolyTime P encA encNat) :
    ComputableTidilyInPolyTime (fun x => extendedQueryDataWord (w x) (B x) (Q x) (P x)) encA encBits := by
  exact (native_pairWord _ _ hw (native_pairWord _ _ (natBits.comp hB)
    (native_pairWord _ _ (natBits.comp hQ) (natBits.comp hP)))).of_enc_eq (fun _ => rfl)

end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_crtPrimeGrid_composed {α : Type} {encA : α ↪ Word} (B : α → ℕ)
    (hB : ComputableTidilyInPolyTime B encA encNat) :
    ComputableTidilyInPolyTime (fun x => crtPrimeGrid (B x)) encA encNat := by
  have ht := binary_add' hB (const 10)
  have hs := binary_mul' ht ht
  have hpow := binary_mul' hs hs
  have h1 := binary_add' hpow (const 1)
  have h2 := binary_add' hpow (const 2)
  have hq := binary_mul' (const 4)
    (binary_add' (binary_mul' h1 (binary_mul' (const 8) h2)) (const 1))
  exact hq.of_enc_eq (fun x => by unfold crtPrimeGrid;congr 1;ring)

end APSCounting893.Main
end Component_1

section Component_2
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
end Component_2

section Component_3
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
end Component_3

section Component_4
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
end Component_4

section Component_5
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
end Component_5

section Component_6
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
end Component_6

section Component_7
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
end Component_7

section Component_8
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
end Component_8

section Component_9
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
end Component_15

section Component_16
set_option autoImplicit false
namespace APSCounting893.Main
lemma unframe_pairWord (x y : Word) : Turing.MultiTapeTM.unframe (pairWord x y)=x :=
  Turing.MultiTapeTM.unframe_frame_append x y
lemma dropFrame_pairWord (x y : Word) : Turing.MultiTapeTM.dropFrame (pairWord x y)=y :=
  Turing.MultiTapeTM.dropFrame_frame_append x y
end APSCounting893.Main
end Component_16

section Component_17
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
end Component_17

section Component_18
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
end Component_18

section Component_19
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime Cslib.BitString

def shortTransformBody (delta : Word → Word) (B : Word × (ℕ × ℕ) → Bool)
    (z : Word × (Word × ℕ)) : Word :=
  let v := ofBits z.1
  if B (z.2.1,(v,z.2.2)) then
    [false,false]++Turing.MultiTapeTM.frame (delta z.2.1)++v.bits
  else [true,false]

def shortTransformQuery (delta : Word → Word) (B : Word × (ℕ × ℕ) → Bool) (z : Word) : Word :=
  (parseNaturalBitQuery (Turing.MultiTapeTM.unframe z)).elim [true,false] fun u =>
    shortTransformBody delta B (Turing.MultiTapeTM.dropFrame z,u)

attribute [local irreducible] shortTransformBody shortTransformQuery

lemma native_shortTransformBody (delta : Word → Word) (B : Word × (ℕ × ℕ) → Bool)
    (hd : ComputableTidilyInPolyTime delta encBits encBits)
    (hB : ComputableTidilyInPolyTime B (encPair encBits (encPair encNat encNat)) encBool) :
    ComputableTidilyInPolyTime (shortTransformBody delta B)
      (encPair encBits (encPair encBits encNat)) encBits := by
  have hi := id' (encIn:=encPair encBits (encPair encBits encNat))
  have hv := bitsToNat.comp hi.fst'
  have hx := hi.snd'.fst'
  have hk := hi.snd'.snd'
  have hb := hB.comp (hx.prod (hv.prod hk))
  have hq := bitsAppend (const [false,false])
    (bitsAppend ((bitsFrame encBits).comp (hd.comp hx)) (natBits.comp hv))
  exact (hb.cond hq (const [true,false])).of_enc_eq
    (fun z => by unfold shortTransformBody;rfl)

lemma native_shortTransformQuery (delta : Word → Word) (B : Word × (ℕ × ℕ) → Bool)
    (hd : ComputableTidilyInPolyTime delta encBits encBits)
    (hB : ComputableTidilyInPolyTime B (encPair encBits (encPair encNat encNat)) encBool) :
    ComputableTidilyInPolyTime (shortTransformQuery delta B) encBits encBits := by
  have hp := native_parseNaturalBitQuery.comp ComputableTidilyInPolyTime.unframe
  let encU := encPair encBits encNat
  have hi := id' (encIn:=encPair encBits encU)
  have hw := ComputableTidilyInPolyTime.dropFrame.comp hi.fst'
  have hb := (native_shortTransformBody delta B hd hB).comp (hw.prod hi.snd')
  exact (optionElimWithInput
    (body:=fun (z : Word) (u : Word × ℕ) => shortTransformBody delta B (Turing.MultiTapeTM.dropFrame z,u))
    hp (const [true,false]) hb).of_enc_eq (fun z => by unfold shortTransformQuery;rfl)

lemma shortTransformQuery_code (H : Word → ℕ) (delta : Word → Word)
    (B : Word × (ℕ × ℕ) → Bool) (root w : Word) :
    taggedOracle (NaturalGraphLanguage H) (shortTransformQuery delta B (pairWord root w)) ↔
      ∃ x k,parseNaturalBitQuery root=some (x,k) ∧
        B (x,(ofBits w,k))=true ∧ H (delta x)=ofBits w := by
  unfold shortTransformQuery
  simp only [unframe_pairWord,dropFrame_pairWord]
  cases hp : parseNaturalBitQuery root with
  | none =>
    simp only [Option.elim_none,taggedOracle,Bool.false_eq_true,false_iff]
    rintro ⟨x,k,hx,hb,hv⟩
    cases hx
  | some u =>
    simp only [Option.elim_some]
    unfold shortTransformBody
    dsimp only
    by_cases hb : B (u.1,(ofBits w,u.2))=true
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

lemma AtCHLevel.short_graph_bit_transform {H F : Word → ℕ} {j : ℕ}
    (hG : AtCHLevel j (NaturalGraphLanguage H)) (delta : Word → Word)
    (B : Word × (ℕ × ℕ) → Bool)
    (hd : ComputableTidilyInPolyTime delta encBits encBits)
    (hB : ComputableTidilyInPolyTime B (encPair encBits (encPair encNat encNat)) encBool)
    (c d : ℕ) (hH : ∀ x,(H (delta x)).bits.length ≤ polyBound c d x.length)
    (hbits : ∀ x k,B (x,(H (delta x),k))=(F x).testBit k) :
    AtCHLevel (j+3) (NaturalBitLanguage F) := by
  have hh := hG.native_tagged_exists (shortTransformQuery delta B)
    (native_shortTransformQuery delta B hd hB).computableInPolyTime (c+1) (d+1) (by omega)
  convert hh using 1
  funext root
  apply propext
  simp only [shortTransformQuery_code]
  constructor
  · rintro ⟨x,k,he,hbit⟩
    have hp := parseNaturalBitQuery_code x k
    rw [←he] at hp
    have hlen : x.length ≤ root.length := by
      rw [he]
      simp only [naturalBitQuery,List.length_append,length_frame]
      omega
    have hclock : (H (delta x)).bits.length ≤ polyBound (c+1) (d+1) root.length := by
      apply (hH x).trans
      exact Nat.mul_le_mul (Nat.le_succ _) ((Nat.pow_le_pow_left (by omega) d).trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ d)))
    have hv : H (delta x) < 2^polyBound (c+1) (d+1) root.length :=
      Nat.size_le.mp (by simpa only [Nat.size_eq_bits_len] using hclock)
    refine ⟨lowBits _ (H (delta x)),length_lowBits _ _,x,k,hp,?_,?_⟩
    · simpa only [ofBits_eq_lsbValue,lsbValue_lowBits hv,hbits] using hbit
    · simp only [ofBits_eq_lsbValue,lsbValue_lowBits hv]
  · rintro ⟨w,hw,x,k,hp,hbit,hv⟩
    refine ⟨x,k,parseNaturalBitQuery_inverse root x k hp,?_⟩
    rw [←hv,hbits] at hbit
    exact hbit

end APSCounting893.Main
end Component_19

section Component_20
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma short_graph_native_domain_bounds (H : Word → ℕ) (e f : ℕ)
    (hH : ∀ x,(H x).bits.length ≤ polyBound e f x.length)
    (delta : Word → Word) (hd : ComputableTidilyInPolyTime delta encBits encBits) :
    ∃ a b : ℕ,∀ x,(H (delta x)).bits.length ≤ polyBound a b x.length := by
  obtain ⟨c,d,hlen⟩ := hd.polyBounded_length.exists_le
  have hdelta : ∀ x,(delta x).length ≤ polyBound c d x.length := by
    simpa only [encBits_apply,polyBound] using hlen
  refine ⟨e*(c+1)^f,d*f,?_⟩
  intro x
  apply (hH (delta x)).trans
  simp only [polyBound]
  have hb : (delta x).length+1 ≤ (c+1)*(x.length+1)^d := by
    have hp : 1 ≤ (x.length+1)^d := Nat.one_le_pow _ _ (by omega)
    have hh := hdelta x
    simp only [polyBound] at hh
    nlinarith
  have hp := Nat.pow_le_pow_left hb f
  rw [mul_pow,←pow_mul] at hp
  nlinarith

lemma AtCHLevel.short_graph_native_bit_transform {H F : Word → ℕ} {j : ℕ}
    (hG : AtCHLevel j (NaturalGraphLanguage H)) (e f : ℕ)
    (hH : ∀ x,(H x).bits.length ≤ polyBound e f x.length)
    (delta : Word → Word) (B : Word × (ℕ × ℕ) → Bool)
    (hd : ComputableTidilyInPolyTime delta encBits encBits)
    (hB : ComputableTidilyInPolyTime B (encPair encBits (encPair encNat encNat)) encBool)
    (hbits : ∀ x k,B (x,(H (delta x),k))=(F x).testBit k) :
    AtCHLevel (j+3) (NaturalBitLanguage F) := by
  obtain ⟨a,b,hbound⟩ := short_graph_native_domain_bounds H e f hH delta hd
  exact hG.short_graph_bit_transform delta B hd hB a b hbound hbits

end APSCounting893.Main
end Component_20

section Component_21
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime Cslib.BitString

def adaptiveGraphMatrixQuery (delta : Word → Word) (query : Word × ℕ → Word) (z : Word) : Word :=
  let r := unframe z
  let g := unframe r
  let x := unframe g
  let v := ofBits (dropFrame r)
  if (dropFrame z).headD false then
    [false,false]++pairWord (query (x,v)) (dropFrame g)
  else [false,false]++pairWord (delta x) v.bits

lemma native_adaptiveGraphMatrixQuery (delta : Word → Word) (query : Word × ℕ → Word)
    (hd : ComputableTidilyInPolyTime delta encBits encBits)
    (hq : ComputableTidilyInPolyTime query (encPair encBits encNat) encBits) :
    ComputableTidilyInPolyTime (adaptiveGraphMatrixQuery delta query) encBits encBits := by
  have hr := ComputableTidilyInPolyTime.unframe
  have hg := ComputableTidilyInPolyTime.unframe.comp hr
  have hx := ComputableTidilyInPolyTime.unframe.comp hg
  have hv := bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp hr)
  have hmode := (headD (encA:=encBool) (encL:=encBits) false).comp ComputableTidilyInPolyTime.dropFrame
  have hleft := native_pairWord _ _ (hd.comp hx) (natBits.comp hv)
  have hright := native_pairWord _ _ (hq.comp (hx.prod hv)) (ComputableTidilyInPolyTime.dropFrame.comp hg)
  exact (hmode.cond (bitsAppend (const [false,false]) hright)
    (bitsAppend (const [false,false]) hleft)).of_enc_eq (fun z => by unfold adaptiveGraphMatrixQuery;rfl)

lemma forall_one_bit (P : Word → Prop) :
    (∀ s : Word,s.length=1 → P s) ↔ P [false] ∧ P [true] := by
  constructor
  · intro h;exact ⟨h _ rfl,h _ rfl⟩
  · rintro ⟨hf,ht⟩ s hs
    rcases s with _|⟨a,s⟩
    · simp at hs
    rcases s with _|⟨b,s⟩
    · cases a <;> assumption
    · simp at hs

lemma adaptiveGraphMatrixQuery_correct (H : Word → ℕ) (delta : Word → Word)
    (query : Word × ℕ → Word) (g w : Word) :
    (∀ s : Word,s.length=1 →
      taggedOracle (NaturalGraphLanguage H) (adaptiveGraphMatrixQuery delta query (pairWord (pairWord g w) s))) ↔
      H (delta (unframe g))=ofBits w ∧ H (query (unframe g,ofBits w))=ofBits (dropFrame g) := by
  rw [forall_one_bit]
  simp only [adaptiveGraphMatrixQuery,unframe_pairWord,dropFrame_pairWord,List.headD_cons,
    Bool.false_eq_true,ite_false,ite_true,List.append_assoc,List.cons_append,List.nil_append,
    taggedOracle,NaturalGraphLanguage,unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]

lemma AtCHLevel.short_graph_adaptive_query {H : Word → ℕ} {j : ℕ}
    (hG : AtCHLevel j (NaturalGraphLanguage H)) (c d : ℕ)
    (hH : ∀ x,(H x).bits.length≤polyBound c d x.length)
    (delta : Word → Word) (query : Word × ℕ → Word)
    (hd : ComputableTidilyInPolyTime delta encBits encBits)
    (hq : ComputableTidilyInPolyTime query (encPair encBits encNat) encBits) :
    AtCHLevel (j+4) (NaturalGraphLanguage (fun x => H (query (x,H (delta x))))) := by
  obtain ⟨a,b,hbound⟩ := short_graph_native_domain_bounds H c d hH delta hd
  let Mat : Language := fun r => ∀ s : Word,s.length=1 →
    taggedOracle (NaturalGraphLanguage H) (adaptiveGraphMatrixQuery delta query (pairWord r s))
  have hMat : AtCHLevel (j+3) Mat := by
    simpa only [Mat,polyBound,pow_zero,mul_one] using
      hG.native_tagged_forall (adaptiveGraphMatrixQuery delta query)
        (native_adaptiveGraphMatrixQuery delta query hd hq).computableInPolyTime 1 0 (by decide)
  have hh : AtCHLevel (j+4) (fun g => ∃ w : Word,w.length=polyBound (a+1) (b+1) g.length ∧ Mat (pairWord g w)) := by
    exact ⟨Mat,hMat,(bounded_quantification_oracle_pp Mat (a+1) (b+1) (by omega)).1⟩
  convert hh using 1
  funext g
  apply propext
  simp only [Mat,adaptiveGraphMatrixQuery_correct,NaturalGraphLanguage]
  constructor
  · intro he
    let v := H (delta (unframe g))
    have hlen : (unframe g).length≤g.length := by
      have hh := length_unframe_add_dropFrame_le g
      omega
    have hclock : v<2^polyBound (a+1) (b+1) g.length := by
      apply (Nat.size_le.mp (by simpa only [v,Nat.size_eq_bits_len] using hbound (unframe g))).trans_le
      apply Nat.pow_le_pow_right (by decide)
      exact Nat.mul_le_mul (Nat.le_succ _) ((Nat.pow_le_pow_left (by omega) b).trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ b)))
    refine ⟨lowBits _ v,length_lowBits _ _,?_,?_⟩
    · simp only [ofBits_eq_lsbValue,lsbValue_lowBits hclock]
      rfl
    · simpa only [ofBits_eq_lsbValue,lsbValue_lowBits hclock,v] using he
  · rintro ⟨w,hw,hv,hqv⟩
    simpa only [←hv] using hqv

end APSCounting893.Main
end Component_21

section Component_22
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Cslib.BitString

lemma native_short_parameter_output_bounds {β : Type} {encB : β ↪ Word}
    (G : Word → ℕ) (c d : ℕ) (hG : ∀ x,(G x).bits.length≤polyBound c d x.length)
    (phi : Word × ℕ → β)
    (hphi : ComputableTidilyInPolyTime phi (encPair encBits encNat) encB) :
    ∃ a b,∀ x,(encB (phi (x,G x))).length≤polyBound a b x.length := by
  obtain ⟨u,v,hlen⟩ := hphi.polyBounded_length.exists_le
  have hh : ∀ x,(encB (phi x)).length≤polyBound u v ((encPair encBits encNat x).length) := by
    simpa only [polyBound] using hlen
  refine ⟨u*(c+2)^v,(d+1)*v,?_⟩
  intro x
  let Z := (x.length+1)^(d+1)
  have hZ : x.length+1≤Z := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1≤x.length+1) (by omega : 1≤d+1)
  have hpow : (x.length+1)^d≤Z := Nat.pow_le_pow_right (by omega) (Nat.le_succ d)
  have hGx : (G x).bits.length≤c*Z := (hG x).trans (Nat.mul_le_mul_left c hpow)
  have hin : (encPair encBits encNat (x,G x)).length+1≤(c+2)*Z := by
    simp only [length_encPair,encBits_apply,encNat_apply]
    nlinarith
  apply (hh (x,G x)).trans
  have hpowin := Nat.pow_le_pow_left hin v
  simp only [mul_pow,←pow_mul] at hpowin
  simp only [polyBound]
  dsimp only [Z] at hpowin
  rw [←pow_mul] at hpowin
  simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left u hpowin

end APSCounting893.Main
end Component_22

section Component_23
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma short_graph_adaptive_output_bounds (H : Word → ℕ) (c d : ℕ)
    (hH : ∀ x,(H x).bits.length≤polyBound c d x.length)
    (delta : Word → Word) (query : Word × ℕ → Word)
    (hd : ComputableTidilyInPolyTime delta encBits encBits)
    (hq : ComputableTidilyInPolyTime query (encPair encBits encNat) encBits) :
    ∃ a b,∀ x,(H (query (x,H (delta x)))).bits.length≤polyBound a b x.length := by
  obtain ⟨u,v,hshort⟩ := short_graph_native_domain_bounds H c d hH delta hd
  obtain ⟨a,b,hlen⟩ := native_short_parameter_output_bounds (fun x => H (delta x)) u v hshort query hq
  have hlen' : ∀ x,(query (x,H (delta x))).length≤polyBound a b x.length := by
    simpa only [encBits_apply] using hlen
  refine ⟨c*(a+1)^d,b*d,?_⟩
  intro x
  apply (hH _).trans
  have hh : (query (x,H (delta x))).length+1≤(a+1)*(x.length+1)^b := by
    have hh := hlen' x
    have hp : 1≤(x.length+1)^b := Nat.one_le_pow _ _ (by omega)
    simp only [polyBound] at hh
    nlinarith
  have hp := Nat.pow_le_pow_left hh d
  rw [mul_pow,←pow_mul] at hp
  simp only [polyBound]
  nlinarith

end APSCounting893.Main
end Component_23

section Component_24
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma carried_adaptive_short_graph (H : Word → ℕ) (j c d : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage H))
    (hH : ∀ x,(H x).bits.length≤polyBound c d x.length)
    (delta : Word → Word) (query : Word × ℕ → Word)
    (hd : ComputableTidilyInPolyTime delta encBits encBits)
    (hq : ComputableTidilyInPolyTime query (encPair encBits encNat) encBits) :
    ∃ (R : Word → ℕ) (a b : ℕ),AtCHLevel (j+4) (NaturalGraphLanguage R) ∧
      (∀ x,(R x).bits.length≤polyBound a b x.length) ∧
      (∀ x,R (true::x)=H x) ∧
      (∀ x,R (false::x)=H (query (x,H (delta x)))) := by
  let delta' := fun z : Word => if z.headD false then z.tail else delta z.tail
  let query' := fun z : Word × ℕ => if z.1.headD false then z.1.tail else query (z.1.tail,z.2)
  have hd' : ComputableTidilyInPolyTime delta' encBits encBits :=
    ((headD (encA:=encBool) (encL:=encBits) false).cond bitsTail (hd.comp bitsTail)).of_enc_eq (fun z => rfl)
  have hq' : ComputableTidilyInPolyTime query' (encPair encBits encNat) encBits := by
    have hi := id' (encIn:=encPair encBits encNat)
    have hm := (headD (encA:=encBool) (encL:=encBits) false).comp hi.fst'
    have ht := bitsTail.comp hi.fst'
    exact (hm.cond ht (hq.comp (ht.prod hi.snd'))).of_enc_eq (fun z => rfl)
  let R := fun z => H (query' (z,H (delta' z)))
  obtain ⟨a,b,hbound⟩ := short_graph_adaptive_output_bounds H c d hH delta' query' hd' hq'
  refine ⟨R,a,b,hG.short_graph_adaptive_query c d hH delta' query' hd' hq',hbound,?_,?_⟩
  · intro x
    simp only [R,query',delta',List.headD_cons,List.tail_cons,ite_true]
  · intro x
    simp only [R,query',delta',List.headD_cons,List.tail_cons,Bool.false_eq_true,ite_false]

end APSCounting893.Main
end Component_24

section Component_25
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def secondParameterSource (delta : Word → Word) (u : Word) : Word :=
  false::delta (unframe u)
def secondParameterQuery (pack : Word × (ℕ × ℕ) → Word) (u : Word × ℕ) : Word :=
  true::false::pack (unframe u.1,(ofBits (dropFrame u.1),u.2))

lemma native_secondParameterSource (delta : Word → Word)
    (hd : ComputableTidilyInPolyTime delta encBits encBits) :
    ComputableTidilyInPolyTime (secondParameterSource delta) encBits encBits :=
  (bitsCons (const false) (hd.comp ComputableTidilyInPolyTime.unframe)).of_enc_eq
    (fun u => by unfold secondParameterSource;rfl)
lemma native_secondParameterQuery (pack : Word × (ℕ × ℕ) → Word)
    (hp : ComputableTidilyInPolyTime pack (encPair encBits (encPair encNat encNat)) encBits) :
    ComputableTidilyInPolyTime (secondParameterQuery pack) (encPair encBits encNat) encBits := by
  have hi := id' (encIn:=encPair encBits encNat)
  have hx := ComputableTidilyInPolyTime.unframe.comp hi.fst'
  have ha := bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp hi.fst')
  exact (bitsCons (const true) (bitsCons (const false) (hp.comp (hx.prod (ha.prod hi.snd'))))).of_enc_eq
    (fun u => by unfold secondParameterQuery;rfl)

lemma two_short_oracle_parameter_substitution (C E D : Word → ℕ) (Good : Word → Prop)
    (j c d : ℕ) (hG : AtCHLevel j (NaturalGraphLanguage C))
    (hC : ∀ x,(C x).bits.length≤polyBound c d x.length)
    (pack : Word × (ℕ × ℕ) → Word)
    (hp : ComputableTidilyInPolyTime pack (encPair encBits (encPair encNat encNat)) encBits)
    (delta₁ delta₂ : Word → Word)
    (hd₁ : ComputableTidilyInPolyTime delta₁ encBits encBits)
    (hd₂ : ComputableTidilyInPolyTime delta₂ encBits encBits)
    (hCopy : ∀ x,C (false::x)=E x)
    (hValue : ∀ x,Good x → C (true::false::pack (x,(E (delta₁ x),E (delta₂ x))))=D x) :
    ∃ (R : Word → ℕ) (a b : ℕ),AtCHLevel (j+8) (NaturalGraphLanguage R) ∧
      (∀ x,(R x).bits.length≤polyBound a b x.length) ∧
      (∀ x,R (true::true::x)=C x) ∧
      (∀ x,Good x → R (false::x)=D x) := by
  obtain ⟨K,a,b,hKG,hKshort,hKC,hKval⟩ := carried_adaptive_short_graph C j c d hG hC
    (secondParameterSource delta₂) (secondParameterQuery pack)
    (native_secondParameterSource delta₂ hd₂) (native_secondParameterQuery pack hp)
  let firstSource := fun x => true::false::delta₁ x
  let firstQuery := fun z : Word × ℕ => false::pairWord z.1 z.2.bits
  have hs : ComputableTidilyInPolyTime firstSource encBits encBits :=
    bitsCons (const true) (bitsCons (const false) hd₁)
  have hq : ComputableTidilyInPolyTime firstQuery (encPair encBits encNat) encBits := by
    have hi := id' (encIn:=encPair encBits encNat)
    exact (bitsCons (const false) (native_pairWord _ _ hi.fst' (natBits.comp hi.snd'))).of_enc_eq (fun z => rfl)
  obtain ⟨R,u,v,hRG,hRshort,hRK,hRval⟩ := carried_adaptive_short_graph K (j+4) a b hKG hKshort firstSource firstQuery hs hq
  refine ⟨R,u,v,?_,hRshort,?_,?_⟩
  · simpa only [Nat.add_assoc] using hRG
  · intro x
    rw [hRK,hKC]
  · intro x hg
    have hh := hRval x
    change R (false::x)=K (false::pairWord x (K (true::false::delta₁ x)).bits) at hh
    rw [hKC,hCopy,hKval] at hh
    simp only [secondParameterSource,secondParameterQuery,unframe_pairWord,dropFrame_pairWord,
      ofBits,Nat.foldr_bit_bits] at hh
    rw [hCopy] at hh
    exact hh.trans (hValue x hg)

end APSCounting893.Main
end Component_25

section Component_26
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def habMetaPayload (w : Word) : Word := dropFrame (dropFrame w)
def habMetaLower (w : Word) : ℕ := ofBits (unframe w)
def habMetaUpper (w : Word) : ℕ := ofBits (unframe (dropFrame w))
def habMetaPack (z : Word × (ℕ × ℕ)) : Word :=
  pairWord z.2.1.bits (pairWord z.2.2.bits z.1)
def habRankOffset (B : Word → ℕ) (x : Word) : ℕ := crtPrimeGrid (B x)+1
def habAuxiliaryWidth (B N : Word → ℕ) (x : Word) : ℕ := B x+N x+1

lemma habMetaPack_decode (x : Word) (a b : ℕ) :
    habMetaPayload (habMetaPack (x,(a,b)))=x ∧
    habMetaLower (habMetaPack (x,(a,b)))=a ∧
    habMetaUpper (habMetaPack (x,(a,b)))=b := by
  simp only [habMetaPack,habMetaPayload,habMetaLower,habMetaUpper,unframe_pairWord,dropFrame_pairWord,ofBits,Nat.foldr_bit_bits,and_self]

lemma native_habMetaPayload : ComputableTidilyInPolyTime habMetaPayload encBits encBits :=
  (ComputableTidilyInPolyTime.dropFrame.comp ComputableTidilyInPolyTime.dropFrame).of_enc_eq (fun _ => rfl)
lemma native_habMetaPack :
    ComputableTidilyInPolyTime habMetaPack (encPair encBits (encPair encNat encNat)) encBits := by
  have hi := id' (encIn:=encPair encBits (encPair encNat encNat))
  exact (native_pairWord _ _ (natBits.comp hi.snd'.fst')
    (native_pairWord _ _ (natBits.comp hi.snd'.snd') hi.fst')).of_enc_eq (fun _ => rfl)
lemma native_habRankOffset (B : Word → ℕ) (hB : ComputableTidilyInPolyTime B encBits encNat) :
    ComputableTidilyInPolyTime (habRankOffset B) encBits encNat :=
  (binary_add' (native_crtPrimeGrid_composed B hB) (const 1)).of_enc_eq (fun _ => rfl)
lemma native_habAuxiliaryWidth (B N : Word → ℕ)
    (hB : ComputableTidilyInPolyTime B encBits encNat) (hN : ComputableTidilyInPolyTime N encBits encNat) :
    ComputableTidilyInPolyTime (habAuxiliaryWidth B N) encBits encNat :=
  (binary_add' (binary_add' hB hN) (const 1)).of_enc_eq (fun _ => rfl)

def habMetaFactorQuery (B N : Word → ℕ) (z : Word × (ℕ × ℕ)) : Word :=
  let x := habMetaPayload z.1
  let offset := habRankOffset B x
  let width := habAuxiliaryWidth B N x
  true::pairWord (false::false::pairWord offset.bits (pairWord width.bits z.2.2.bits)) z.2.1.bits

def habMetaDividendQuery (delta : Word × ℕ → Word) (z : Word × ℕ) : Word :=
  false::true::delta (habMetaPayload z.1,z.2)
def habMetaPrimeQuery (delta : ℕ × ℕ → Word) (z : ℕ × ℕ) : Word := false::true::delta z
def habMetaQuotientQuery (z : Word × ℕ) : Word := false::pairWord z.1 z.2.bits
def habMetaRetainedDividendQuery (delta : Word × ℕ → Word) (z : Word × ℕ) : Word :=
  [true,false,true,false,true,false,true]++delta (habMetaPayload z.1,z.2)

lemma native_habMetaFactorQuery (B N : Word → ℕ)
    (hB : ComputableTidilyInPolyTime B encBits encNat) (hN : ComputableTidilyInPolyTime N encBits encNat) :
    ComputableTidilyInPolyTime (habMetaFactorQuery B N) (encPair encBits (encPair encNat encNat)) encBits := by
  have hi := id' (encIn:=encPair encBits (encPair encNat encNat))
  have hx := native_habMetaPayload.comp hi.fst'
  have ho := natBits.comp ((native_habRankOffset B hB).comp hx)
  have hw := natBits.comp ((native_habAuxiliaryWidth B N hB hN).comp hx)
  have hpair := native_pairWord _ _ ho (native_pairWord _ _ hw (natBits.comp hi.snd'.snd'))
  exact (bitsCons (const true) (native_pairWord _ _ (bitsCons (const false) (bitsCons (const false) hpair))
    (natBits.comp hi.snd'.fst'))).of_enc_eq (fun _ => rfl)

lemma native_habMetaDividendQuery (delta : Word × ℕ → Word)
    (hd : ComputableTidilyInPolyTime delta (encPair encBits encNat) encBits) :
    ComputableTidilyInPolyTime (habMetaDividendQuery delta) (encPair encBits encNat) encBits := by
  have hi := id' (encIn:=encPair encBits encNat)
  exact (bitsCons (const false) (bitsCons (const true)
    (hd.comp ((native_habMetaPayload.comp hi.fst').prod hi.snd')))).of_enc_eq (fun _ => rfl)
lemma native_habMetaPrimeQuery (delta : ℕ × ℕ → Word)
    (hd : ComputableTidilyInPolyTime delta (encPair encNat encNat) encBits) :
    ComputableTidilyInPolyTime (habMetaPrimeQuery delta) (encPair encNat encNat) encBits :=
  (bitsCons (const false) (bitsCons (const true) hd)).of_enc_eq (fun _ => rfl)
lemma native_habMetaQuotientQuery :
    ComputableTidilyInPolyTime habMetaQuotientQuery (encPair encBits encNat) encBits := by
  have hi := id' (encIn:=encPair encBits encNat)
  exact (bitsCons (const false) (native_pairWord _ _ hi.fst' (natBits.comp hi.snd'))).of_enc_eq (fun _ => rfl)
lemma native_habMetaRetainedDividendQuery (delta : Word × ℕ → Word)
    (hd : ComputableTidilyInPolyTime delta (encPair encBits encNat) encBits) :
    ComputableTidilyInPolyTime (habMetaRetainedDividendQuery delta) (encPair encBits encNat) encBits := by
  have hi := id' (encIn:=encPair encBits encNat)
  exact (bitsAppend (const [true,false,true,false,true,false,true])
    (hd.comp ((native_habMetaPayload.comp hi.fst').prod hi.snd'))).of_enc_eq (fun _ => rfl)

end APSCounting893.Main
end Component_26

section Component_27
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main

lemma hab_enlarged_auxiliary_blocks (P : ℕ → ℕ)
    (hPrime : ∀ k,0<k → (P k).Prime)
    (hOdd : ∀ k,0<k → P k≠2)
    (hRank : ∀ k,0<k → oddPrimeCount (P k)=k)
    (hUpper : ∀ k,0<k → P k≤4*(((k+10)^4+1)*(8*((k+10)^4+2))+1))
    (offset B maxModulus s M : ℕ) (hOffset : oddPrimeCount maxModulus≤offset) (hM : M≤2^B) :
    (∀ i,2^s*M≤auxiliaryPrimeBlock P offset (B+s+1) i) ∧
    (∀ i,auxiliaryPrimeBlock P offset (B+s+1) i%2=1) := by
  have hLarge := (auxiliary_prime_blocks P hPrime hRank hUpper offset (B+s) maxModulus hOffset).1
  refine ⟨?_,?_⟩
  · intro i
    calc
      2^s*M≤2^s*2^B := Nat.mul_le_mul_left _ hM
      _ = 2^(B+s) := by rw [←pow_add,Nat.add_comm]
      _ ≤ _ := (hLarge i).le
  · intro i
    unfold auxiliaryPrimeBlock
    apply Finset.prod_induction (fun j : Fin (B+s+1) => P (offset+i*(B+s+1)+j.val+1))
      (fun v : ℕ => v%2=1)
    · intro a b ha hb
      rw [Nat.mul_mod,ha,hb]
    · rfl
    · intro j hj
      exact (hPrime _ (by omega)).eq_two_or_odd.resolve_left (hOdd _ (by omega))

end APSCounting893.Main
end Component_27

section Component_28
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
end Component_28

section Component_29
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open scoped BigOperators

lemma crtOddPrimeModuli_mono {A B : ℕ} (h : A≤B) : crtOddPrimeModuli A ⊆ crtOddPrimeModuli B := by
  intro p hp
  obtain ⟨ha,hp,h2⟩ := crtOddPrimeModuli_mem.mp hp
  exact crtOddPrimeModuli_mem.mpr ⟨ha.trans h,hp,h2⟩

lemma crtInterval_product_identity (A B : ℕ) (hAB : A≤B) :
    crtOddPrimeProduct A*(∏ p ∈ crtOddPrimeModuli B \ crtOddPrimeModuli A,p)=crtOddPrimeProduct B := by
  simpa only [crtOddPrimeProduct,Nat.mul_comm] using Finset.prod_sdiff (f:=fun p : ℕ => p) (crtOddPrimeModuli_mono hAB)

lemma crtInterval_cofactor_identity (A B p : ℕ) (hAB : A≤B) :
    crtOddPrimeCofactor A p*(∏ r ∈ (crtOddPrimeModuli B \ crtOddPrimeModuli A).erase p,r)=
      crtOddPrimeCofactor B p := by
  have hsub : (crtOddPrimeModuli A).erase p ⊆ (crtOddPrimeModuli B).erase p := by
    intro r hr
    obtain ⟨hrp,hr⟩ := Finset.mem_erase.mp hr
    exact Finset.mem_erase.mpr ⟨hrp,crtOddPrimeModuli_mono hAB hr⟩
  have he : (crtOddPrimeModuli B).erase p \ (crtOddPrimeModuli A).erase p=
      (crtOddPrimeModuli B \ crtOddPrimeModuli A).erase p := by
    ext r
    simp only [Finset.mem_sdiff,Finset.mem_erase]
    tauto
  have hh := Finset.prod_sdiff (f:=fun r : ℕ => r) hsub
  rw [he] at hh
  simpa only [crtOddPrimeCofactor,Nat.mul_comm] using hh

end APSCounting893.Main
end Component_29

section Component_30
set_option autoImplicit false
namespace APSCounting893.Main

lemma hab_ranked_primes_monotone (P : ℕ → ℕ) (hzero : P 0=0)
    (hPrime : ∀ k,0<k → (P k).Prime)
    (hRank : ∀ k,0<k → oddPrimeCount (P k)=k) : Monotone P := by
  intro a b hab
  by_cases he : a=b
  · rw [he]
  by_cases ha : a=0
  · rw [ha,hzero];omega
  by_contra hn
  have hba : P b≤P a := by omega
  have hcount : oddPrimeCount (P b)≤oddPrimeCount (P a) := by
    change (crtOddPrimeModuli (P b)).card≤(crtOddPrimeModuli (P a)).card
    exact Finset.card_le_card (crtOddPrimeModuli_mono hba)
  rw [hRank a (by omega),hRank b (by omega)] at hcount
  omega

end APSCounting893.Main
end Component_30

section Component_31
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main

lemma hab_dyadic_auxiliary_facts (P : ℕ → ℕ) (hzero : P 0=0)
    (hPrime : ∀ k,0<k → (P k).Prime) (hOdd : ∀ k,0<k → P k≠2)
    (hRank : ∀ k,0<k → oddPrimeCount (P k)=k)
    (hUpper : ∀ k,0<k → P k≤4*(((k+10)^4+1)*(8*((k+10)^4+2))+1))
    (offset B maxModulus s X : ℕ) (hOffset : oddPrimeCount maxModulus≤offset)
    (hX : X<2^B) (hPrefix : X<crtOddPrimeProduct (P offset)) :
    let width := B+s+1
    let A := fun i : ℕ => auxiliaryPrimeBlock P offset width i
    let Num := X*(∏ i : Fin s,(A i.val+1)/2)
    let D := crtPrimeBlockProduct (P offset) (P (offset+s*width))
    P offset≤P (offset+s*width) ∧
      Num<crtOddPrimeProduct (P (offset+s*width)) ∧
      X/2^s=if X<(Num/D)*2^s then Num/D-1 else Num/D := by
  dsimp only
  let width := B+s+1
  let A := fun i : Fin s => auxiliaryPrimeBlock P offset width i.val
  let Half := fun i : Fin s => (A i+1)/2
  obtain ⟨hLarge,hParity⟩ := hab_enlarged_auxiliary_blocks P hPrime hOdd hRank hUpper offset B maxModulus s (2^B) hOffset le_rfl
  have hA : ∀ i : Fin s,2^s*2^B≤A i := fun i => hLarge i.val
  have hHalf : ∀ i : Fin s,2*Half i=A i+1 := by
    intro i
    have hh : A i%2=1 := hParity i.val
    dsimp only [Half]
    omega
  have hApprox := hab_crt_quotient_approximation_and_correction s (2^B) X (by positivity) hX A Half hA hHalf
  obtain ⟨hD,hNum⟩ := auxiliary_numerator_interval_bound P hzero hPrime hOdd hRank offset width s X hPrefix
  let Num := X*(∏ i : Fin s,Half i)
  let Divisor := ∏ i : Fin s,A i
  have hDiv : Divisor=crtPrimeBlockProduct (P offset) (P (offset+s*width)) := hD
  have hc : X/2^s=if X<(Num/Divisor)*2^s then Num/Divisor-1 else Num/Divisor := hApprox.2.2
  rw [hDiv] at hc
  refine ⟨hab_ranked_primes_monotone P hzero hPrime hRank (by omega),hNum,?_⟩
  exact hc

end APSCounting893.Main
end Component_31

section Component_32
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main

lemma hab_ranked_prefix_height_bound (P : ℕ → ℕ)
    (hRank : ∀ k,0<k → oddPrimeCount (P k)=k) (B : ℕ) :
    2^B≤crtOddPrimeProduct (P (crtPrimeGrid B+1)) := by
  have hcount : oddPrimeCount (P (crtPrimeGrid B+1))≤P (crtPrimeGrid B+1)+1 := by
    unfold oddPrimeCount
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  rw [hRank _ (by omega)] at hcount
  have hGrid : crtPrimeGrid B≤P (crtPrimeGrid B+1) := by omega
  apply (crtOddPrimeProduct_large B).trans
  unfold crtOddPrimeProduct
  apply Finset.prod_le_prod_of_subset_of_one_le' (crtOddPrimeModuli_mono hGrid)
  intro p hp hn
  exact (crtOddPrimeModuli_mem.mp hp).2.1.one_lt.le

lemma hab_zero_modulus_offset (offset : ℕ) : oddPrimeCount 0≤offset := by
  have hz : oddPrimeCount 0=0 := by decide
  rw [hz]
  exact Nat.zero_le _

end APSCounting893.Main
end Component_32

section Component_33
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM

def habMetaGood (P : ℕ → ℕ) (Good : Word → Prop) (B N : Word → ℕ) (w : Word) : Prop :=
  let x := habMetaPayload w
  Good x ∧ N x≤B x ∧
    habMetaLower w=P (habRankOffset B x) ∧
    habMetaUpper w=P (habRankOffset B x+N x*habAuxiliaryWidth B N x)
def habMetaFactors (P : ℕ → ℕ) (B N : Word → ℕ) (w : Word) (i : ℕ) : ℕ :=
  auxiliaryPrimeBlock P (habRankOffset B (habMetaPayload w)) (habAuxiliaryWidth B N (habMetaPayload w)) i
def habMetaNumerator (P : ℕ → ℕ) (X B N : Word → ℕ) (w : Word) : ℕ :=
  X (habMetaPayload w)*(∏ i : Fin (N (habMetaPayload w)),(habMetaFactors P B N w i.val+1)/2)
def habMetaQuotient (P : ℕ → ℕ) (X B N : Word → ℕ) (w : Word) : ℕ :=
  habMetaNumerator P X B N w/crtPrimeBlockProduct (habMetaLower w) (habMetaUpper w)

lemma habMetaGood_pack (P : ℕ → ℕ) (Good : Word → Prop) (B N : Word → ℕ)
    (x : Word) (hg : Good x) (hs : N x≤B x) :
    habMetaGood P Good B N (habMetaPack (x,(P (habRankOffset B x),
      P (habRankOffset B x+N x*habAuxiliaryWidth B N x)))) := by
  have hd := habMetaPack_decode x (P (habRankOffset B x)) (P (habRankOffset B x+N x*habAuxiliaryWidth B N x))
  unfold habMetaGood
  rw [hd.1,hd.2.1,hd.2.2]
  exact ⟨hg,hs,rfl,rfl⟩

lemma hab_meta_auxiliary_facts (P : ℕ → ℕ) (hzero : P 0=0)
    (hPrime : ∀ k,0<k → (P k).Prime) (hOdd : ∀ k,0<k → P k≠2)
    (hRank : ∀ k,0<k → oddPrimeCount (P k)=k)
    (hUpper : ∀ k,0<k → P k≤4*(((k+10)^4+1)*(8*((k+10)^4+2))+1))
    (X B N : Word → ℕ) (Good : Word → Prop) (hBound : ∀ x,Good x → X x<2^B x)
    (w : Word) (hg : habMetaGood P Good B N w) :
    habMetaLower w≤habMetaUpper w ∧
      habMetaNumerator P X B N w<crtOddPrimeProduct (habMetaUpper w) ∧
      X (habMetaPayload w)/2^N (habMetaPayload w)=
        if X (habMetaPayload w)<habMetaQuotient P X B N w*2^N (habMetaPayload w)
        then habMetaQuotient P X B N w-1 else habMetaQuotient P X B N w := by
  let x := habMetaPayload w
  have hbound : X x<2^B x := hBound x hg.1
  have hprefix : X x<crtOddPrimeProduct (P (habRankOffset B x)) :=
    hbound.trans_le (hab_ranked_prefix_height_bound P hRank (B x))
  have hf := hab_dyadic_auxiliary_facts P hzero hPrime hOdd hRank hUpper
    (habRankOffset B x) (B x) 0 (N x) (X x) (hab_zero_modulus_offset _) hbound hprefix
  have hlo : habMetaLower w=P (habRankOffset B x) := hg.2.2.1
  have hhi : habMetaUpper w=P (habRankOffset B x+N x*habAuxiliaryWidth B N x) := hg.2.2.2
  refine ⟨?_,?_,?_⟩
  · rw [hlo,hhi]
    exact hf.1
  · rw [hhi]
    exact hf.2.1
  · unfold habMetaQuotient
    rw [hlo,hhi]
    exact hf.2.2

lemma hab_meta_factors_odd (P : ℕ → ℕ)
    (hPrime : ∀ k,0<k → (P k).Prime) (hOdd : ∀ k,0<k → P k≠2)
    (hRank : ∀ k,0<k → oddPrimeCount (P k)=k)
    (hUpper : ∀ k,0<k → P k≤4*(((k+10)^4+1)*(8*((k+10)^4+2))+1))
    (B N : Word → ℕ) (w : Word) (i : ℕ) :
    habMetaFactors P B N w i%2=1 :=
  (hab_enlarged_auxiliary_blocks P hPrime hOdd hRank hUpper
    (habRankOffset B (habMetaPayload w)) (B (habMetaPayload w)) 0 (N (habMetaPayload w))
    (2^B (habMetaPayload w)) (hab_zero_modulus_offset _) le_rfl).2 i

end APSCounting893.Main
end Component_33

section Component_34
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
end Component_34

section Component_35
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
end Component_35

section Component_36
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
end Component_36

section Component_37
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma AtCHLevel.short_graph_precomp {H : Word → ℕ} {j : ℕ}
    (hG : AtCHLevel j (NaturalGraphLanguage H)) (delta : Word → Word)
    (hd : ComputableTidilyInPolyTime delta encBits encBits) :
    AtCHLevel (j+1) (NaturalGraphLanguage (fun x => H (delta x))) := by
  let query := fun z => pairWord (delta (unframe z)) (dropFrame z)
  have hquery : ComputableTidilyInPolyTime query encBits encBits :=
    (bitsAppend ((bitsFrame encBits).comp (hd.comp ComputableTidilyInPolyTime.unframe)) ComputableTidilyInPolyTime.dropFrame).of_enc_eq (fun _ => rfl)
  have hh : AtCHLevel (j+1) (fun z => NaturalGraphLanguage H (query z)) :=
    ⟨NaturalGraphLanguage H,hG,(native_polynomial_oracle_preimage query hquery.computableInPolyTime (NaturalGraphLanguage H)).inOraclePP⟩
  convert hh using 1
  funext z
  exact propext (by simp only [query,NaturalGraphLanguage,unframe_pairWord,dropFrame_pairWord])

lemma AtCHLevel.short_graph_prepostcomp {H : Word → ℕ} {j : ℕ} (hG : AtCHLevel j (NaturalGraphLanguage H))
    (e f : ℕ) (hH : ∀ x,(H x).bits.length ≤ polyBound e f x.length)
    (delta : Word → Word) (hd : ComputableTidilyInPolyTime delta encBits encBits)
    (phi : Word × ℕ → ℕ) (hphi : ComputableTidilyInPolyTime phi (encPair encBits encNat) encNat) :
    AtCHLevel (j+4) (NaturalGraphLanguage (fun x => phi (x,H (delta x)))) := by
  obtain ⟨a,b,hbound⟩ := short_graph_native_domain_bounds H e f hH delta hd
  have hh := (hG.short_graph_precomp delta hd).short_graph_postcomp a b hbound phi hphi
  simpa only [Nat.add_assoc] using hh

end APSCounting893.Main
end Component_37

section Component_38
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def rankCarrySource (delta : ℕ → Word) (z : Word) : Word :=
  if z.headD false then z.tail else delta (ofBits z.tail)

lemma rank_carry_graph (H : Word → ℕ) (P : ℕ → ℕ) (j c d : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage H))
    (hH : ∀ x,(H x).bits.length≤polyBound c d x.length)
    (delta : ℕ → Word) (hd : ComputableTidilyInPolyTime delta encNat encBits)
    (hP : ∀ k,H (delta k)=P k) :
    ∃ (E : Word → ℕ) (a b : ℕ),AtCHLevel (j+1) (NaturalGraphLanguage E) ∧
      (∀ x,(E x).bits.length≤polyBound a b x.length) ∧
      (∀ x,E (true::x)=H x) ∧
      (∀ k,E (false::k.bits)=P k) := by
  have hs : ComputableTidilyInPolyTime (rankCarrySource delta) encBits encBits :=
    ((headD (encA:=encBool) (encL:=encBits) false).cond bitsTail (hd.comp (bitsToNat.comp bitsTail))).of_enc_eq
      (fun z => by unfold rankCarrySource;rfl)
  let E := fun z => H (rankCarrySource delta z)
  obtain ⟨a,b,hbound⟩ := short_graph_native_domain_bounds H c d hH _ hs
  refine ⟨E,a,b,hG.short_graph_precomp _ hs,hbound,?_,?_⟩
  · intro x
    simp only [E,rankCarrySource,List.headD_cons,List.tail_cons,ite_true]
  · intro k
    simp only [E,rankCarrySource,List.headD_cons,List.tail_cons,Bool.false_eq_true,ite_false,ofBits,Nat.foldr_bit_bits]
    exact hP k

end APSCounting893.Main
end Component_38

section Component_39
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma hab_ranked_auxiliary_quotient (H X B N : Word → ℕ) (P : ℕ → ℕ) (Good : Word → Prop) (j c d : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage H))
    (hH : ∀ x,(H x).bits.length≤polyBound c d x.length)
    (hB : ComputableTidilyInPolyTime B encBits encNat) (hN : ComputableTidilyInPolyTime N encBits encNat)
    (deltaX : Word × ℕ → Word) (deltaP : ℕ × ℕ → Word) (deltaRank : ℕ → Word)
    (hdX : ComputableTidilyInPolyTime deltaX (encPair encBits encNat) encBits)
    (hdP : ComputableTidilyInPolyTime deltaP (encPair encNat encNat) encBits)
    (hdRank : ComputableTidilyInPolyTime deltaRank encNat encBits)
    (hresX : ∀ x,Good x → ∀ p,p.Prime → p≠2 → H (deltaX (x,p))=X x%p)
    (hPrime : ∀ B p,H (deltaP (B,p))=if p.Prime ∧ p≠2 ∧ p≤B then 1 else 0)
    (hRankValue : ∀ k,H (deltaRank k)=P k)
    (hzero : P 0=0) (hPPrime : ∀ k,0<k → (P k).Prime) (hPOdd : ∀ k,0<k → P k≠2)
    (hPRank : ∀ k,0<k → oddPrimeCount (P k)=k)
    (hPUpper : ∀ k,0<k → P k≤4*(((k+10)^4+1)*(8*((k+10)^4+2))+1))
    (hBound : ∀ x,Good x → X x<2^B x) :
    ∃ (R : Word → ℕ) (a b : ℕ),AtCHLevel (j+644) (NaturalGraphLanguage R) ∧
      (∀ x,(R x).bits.length≤polyBound a b x.length) ∧
      (∀ x,R (true::false::true::false::true::false::true::x)=H x) ∧
      (∀ w,habMetaGood P Good B N w → ∀ p,p.Prime →
        R (habMetaQuotientQuery (w,p))=habMetaQuotient P X B N w%p) := by
  obtain ⟨E,a,b,hEG,hEshort,hEH,hEP⟩ := rank_carry_graph H P j c d hG hH deltaRank hdRank hRankValue
  obtain ⟨G,hGG,hGshort,hGE,hGprod⟩ := prime_block_residue_oracle E (j+1) a b hEG hEshort
  have hGG' : AtCHLevel (j+64) (NaturalGraphLanguage G) := by simpa only [Nat.add_assoc] using hGG
  have hEnum : (fun k => E (false::k.bits))=P := funext hEP
  rw [hEnum] at hGprod
  let Xmeta := fun w => X (habMetaPayload w)
  let Nmeta := fun w => N (habMetaPayload w)
  have hNm : ComputableTidilyInPolyTime Nmeta encBits encNat := hN.comp native_habMetaPayload
  have hPG : ∀ B p,G (habMetaPrimeQuery deltaP (B,p))=if p.Prime ∧ p≠2 ∧ p≤B then 1 else 0 := by
    intro B p
    change G (false::true::deltaP (B,p))=_
    rw [hGE,hEH,hPrime]
  have hXG : ∀ w p,habMetaGood P Good B N w → p.Prime → p≠2 →
      G (habMetaDividendQuery deltaX (w,p))=Xmeta w%p := by
    intro w p hg hp hp2
    change G (false::true::deltaX (habMetaPayload w,p))=_
    rw [hGE,hEH]
    exact hresX _ hg.1 _ hp hp2
  have hAG : ∀ w p,habMetaGood P Good B N w → p.Prime → p≠2 → ∀ i<Nmeta w,
      G (habMetaFactorQuery B N (w,(p,i)))=habMetaFactors P B N w i%p := by
    intro w p hg hp hp2 i hi
    exact hGprod _ _ _ _ hp
  obtain ⟨R,u,v,hRG,hRshort,hRGcopy,hRval⟩ := uniform_auxiliary_quotient_residues G Nmeta Xmeta (habMetaFactors P B N)
    (habMetaGood P Good B N) (habMetaFactorQuery B N) (habMetaDividendQuery deltaX) (habMetaPrimeQuery deltaP)
    (j+64) (1+a) (max 1 b) hGG' hGshort hNm
    (native_habMetaFactorQuery B N hB hN) (native_habMetaDividendQuery deltaX hdX) (native_habMetaPrimeQuery deltaP hdP)
    hPG hAG hXG (fun w hg i hi => hab_meta_factors_odd P hPPrime hPOdd hPRank hPUpper B N w i)
  refine ⟨R,u,v,?_,hRshort,?_,?_⟩
  · simpa only [Nat.add_assoc] using hRG
  · intro x
    rw [hRGcopy,hGE,hEH]
  · intro w hg p hp
    have hf := hab_meta_auxiliary_facts P hzero hPPrime hPOdd hPRank hPUpper X B N Good hBound w hg
    exact hRval w hg hf.1 hf.2.1 p hp

end APSCounting893.Main
end Component_39

section Component_40
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def habMetadataCarryPrefix : Word :=
  [true,true,true,true,true,true,false,true,true,false,true,false,true,false,true]
def habMetadataCarryInput (q : Word) : Word :=
  true::true::(frame (habMetadataCarryPrefix++unframe q)++dropFrame q)

lemma habMetadataCarryInput_code (x : Word) (k : ℕ) :
    habMetadataCarryInput (naturalBitQuery x k)=
      true::true::naturalBitQuery (habMetadataCarryPrefix++x) k := by
  simp only [habMetadataCarryInput,naturalBitQuery,unframe_frame_append,dropFrame_frame_append]

lemma native_habMetadataCarryInput :
    ComputableTidilyInPolyTime habMetadataCarryInput encBits encBits := by
  have hx := bitsAppend (const habMetadataCarryPrefix) ComputableTidilyInPolyTime.unframe
  have hq := bitsAppend ((bitsFrame encBits).comp hx) ComputableTidilyInPolyTime.dropFrame
  exact (bitsCons (const true) (bitsCons (const true) hq)).of_enc_eq (fun _ => rfl)

end APSCounting893.Main
end Component_40

section Component_41
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma hab_ranked_metadata_bit (H X B N : Word → ℕ) (P : ℕ → ℕ) (Good : Word → Prop) (j c d : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage H))
    (hH : ∀ x,(H x).bits.length≤polyBound c d x.length)
    (hB : ComputableTidilyInPolyTime B encBits encNat) (hN : ComputableTidilyInPolyTime N encBits encNat)
    (deltaX : Word × ℕ → Word) (deltaP : ℕ × ℕ → Word) (deltaRank : ℕ → Word)
    (hdX : ComputableTidilyInPolyTime deltaX (encPair encBits encNat) encBits)
    (hdP : ComputableTidilyInPolyTime deltaP (encPair encNat encNat) encBits)
    (hdRank : ComputableTidilyInPolyTime deltaRank encNat encBits)
    (hresX : ∀ x,Good x → ∀ p,p.Prime → p≠2 → H (deltaX (x,p))=X x%p)
    (hPrime : ∀ B p,H (deltaP (B,p))=if p.Prime ∧ p≠2 ∧ p≤B then 1 else 0)
    (hRankValue : ∀ k,H (deltaRank k)=P k)
    (hzero : P 0=0) (hPPrime : ∀ k,0<k → (P k).Prime) (hPOdd : ∀ k,0<k → P k≠2)
    (hPRank : ∀ k,0<k → oddPrimeCount (P k)=k)
    (hPUpper : ∀ k,0<k → P k≤4*(((k+10)^4+1)*(8*((k+10)^4+2))+1))
    (hBound : ∀ x,Good x → X x<2^B x) :
    ∃ L : Language,AtCHLevel (j+812) L ∧
      (∀ w,habMetaGood P Good B N w →
        (L (false::w) ↔ (X (habMetaPayload w)).testBit (N (habMetaPayload w))=true)) ∧
      (∀ x k,L (habMetadataCarryInput (naturalBitQuery x k)) ↔ (H x).testBit k=true) := by
  obtain ⟨C,a,b,hCG,hCshort,hCH,hCval⟩ := hab_ranked_auxiliary_quotient H X B N P Good j c d
    hG hH hB hN deltaX deltaP deltaRank hdX hdP hdRank hresX hPrime hRankValue hzero hPPrime hPOdd hPRank hPUpper hBound
  let Xmeta := fun w => X (habMetaPayload w)
  let Nmeta := fun w => N (habMetaPayload w)
  let Bmeta := fun w => B (habMetaPayload w)
  have hNm : ComputableTidilyInPolyTime Nmeta encBits encNat := hN.comp native_habMetaPayload
  have hBm : ComputableTidilyInPolyTime Bmeta encBits encNat := hB.comp native_habMetaPayload
  have hXC : ∀ w,habMetaGood P Good B N w → ∀ p,p.Prime → p≠2 →
      C (habMetaRetainedDividendQuery deltaX (w,p))=Xmeta w%p := by
    intro w hg p hp hp2
    change C (true::false::true::false::true::false::true::deltaX (habMetaPayload w,p))=_
    rw [hCH]
    exact hresX _ hg.1 _ hp hp2
  have hCorrect : ∀ w,habMetaGood P Good B N w →
      Xmeta w/2^Nmeta w=if Xmeta w<habMetaQuotient P X B N w*2^Nmeta w
      then habMetaQuotient P X B N w-1 else habMetaQuotient P X B N w := by
    intro w hg
    exact (hab_meta_auxiliary_facts P hzero hPPrime hPOdd hPRank hPUpper X B N Good hBound w hg).2.2
  obtain ⟨L,hLG,hLval,hLcarry⟩ := uniform_bit_from_auxiliary_quotient C Xmeta (habMetaQuotient P X B N)
    Nmeta Bmeta (habMetaGood P Good B N) (j+644) a b hCG hCshort
    (habMetaRetainedDividendQuery deltaX) habMetaQuotientQuery (native_habMetaRetainedDividendQuery deltaX hdX)
    native_habMetaQuotientQuery hNm hBm hXC hCval
    (fun w hg => hBound _ hg.1) (fun w hg => hg.2.1) hCorrect
  refine ⟨L,?_,hLval,?_⟩
  · simpa only [Nat.add_assoc] using hLG
  · intro x k
    rw [habMetadataCarryInput_code]
    have hh := hLcarry (true::false::true::false::true::false::true::x) k
    rw [hCH] at hh
    exact hh

end APSCounting893.Main
end Component_41

section Component_42
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def xorOracleQuery (left right : Word → Word) (z : Word) : Word :=
  let r := unframe z
  let x := unframe r
  let mode := (dropFrame r).headD false
  let sel := (dropFrame z).headD false
  let q := if sel then right x else left x
  let neg := if sel then !mode else mode
  false::neg::q

lemma native_xorOracleQuery (left right : Word → Word)
    (hL : ComputableTidilyInPolyTime left encBits encBits)
    (hR : ComputableTidilyInPolyTime right encBits encBits) :
    ComputableTidilyInPolyTime (xorOracleQuery left right) encBits encBits := by
  have hr := ComputableTidilyInPolyTime.unframe
  have hx := ComputableTidilyInPolyTime.unframe.comp hr
  have hm := (headD (encA:=encBool) (encL:=encBits) false).comp (ComputableTidilyInPolyTime.dropFrame.comp hr)
  have hs := (headD (encA:=encBool) (encL:=encBits) false).comp ComputableTidilyInPolyTime.dropFrame
  have hq := hs.cond (hR.comp hx) (hL.comp hx)
  have hn := hs.cond (bool_not.comp hm) hm
  exact (bitsCons (const false) (bitsCons hn hq)).of_enc_eq (fun z => by unfold xorOracleQuery;rfl)

lemma xorOracleQuery_pair (A : Language) (left right : Word → Word) (x w s : Word) :
    taggedOracle A (xorOracleQuery left right (pairWord (pairWord x w) s)) ↔
    if s.headD false then
      if w.headD false then A (right x) else ¬A (right x)
    else if w.headD false then ¬A (left x) else A (left x) := by
  simp only [xorOracleQuery,unframe_pairWord,dropFrame_pairWord]
  cases hs : s.headD false <;> cases hw : w.headD false <;> simp only [hs,hw,
    Bool.false_eq_true,ite_false,ite_true,Bool.not_false,Bool.not_true,taggedOracle]

lemma AtCHLevel.native_xor_preimages {A : Language} {j : ℕ} (hA : AtCHLevel j A)
    (left right : Word → Word)
    (hL : ComputableTidilyInPolyTime left encBits encBits)
    (hR : ComputableTidilyInPolyTime right encBits encBits) :
    AtCHLevel (j+4) (fun x => (A (left x) ∧ ¬A (right x)) ∨ (¬A (left x) ∧ A (right x))) := by
  let Mat : Language := fun r => ∀ s : Word,s.length=1 →
    taggedOracle A (xorOracleQuery left right (pairWord r s))
  have hMat : AtCHLevel (j+3) Mat := by
    simpa only [Mat,polyBound,pow_zero,mul_one] using
      hA.native_tagged_forall (xorOracleQuery left right) (native_xorOracleQuery left right hL hR).computableInPolyTime 1 0 (by decide)
  have hh : AtCHLevel (j+4) (fun x => ∃ w : Word,w.length=1 ∧ Mat (pairWord x w)) :=
    ⟨Mat,hMat,by simpa only [polyBound,pow_zero,mul_one] using (bounded_quantification_oracle_pp Mat 1 0 (by decide)).1⟩
  convert hh using 1
  funext x
  apply propext
  have hsingle : ∀ w : Word,w.length=1 → w=[false] ∨ w=[true] := by
    intro w hw
    rcases w with _|⟨a,w⟩
    · simp at hw
    rcases w with _|⟨b,w⟩
    · cases a <;> simp
    · simp at hw
  constructor
  · rintro (h|h)
    · refine ⟨[false],rfl,?_⟩
      intro s hs
      rcases hsingle s hs with rfl|rfl <;> simp only [xorOracleQuery_pair,List.headD_cons,Bool.false_eq_true,ite_false,ite_true] <;> tauto
    · refine ⟨[true],rfl,?_⟩
      intro s hs
      rcases hsingle s hs with rfl|rfl <;> simp only [xorOracleQuery_pair,List.headD_cons,Bool.false_eq_true,ite_false,ite_true] <;> tauto
  · rintro ⟨w,hw,hm⟩
    rcases hsingle w hw with rfl|rfl
    · left
      have hf := hm [false] rfl
      have ht := hm [true] rfl
      simp only [xorOracleQuery_pair,List.headD_cons,Bool.false_eq_true,ite_false,ite_true] at hf ht
      exact ⟨hf,ht⟩
    · right
      have hf := hm [false] rfl
      have ht := hm [true] rfl
      simp only [xorOracleQuery_pair,List.headD_cons,Bool.false_eq_true,ite_false,ite_true] at hf ht
      exact ⟨hf,ht⟩

end APSCounting893.Main
end Component_42

section Component_43
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def xorCarryLeft (left : Word → Word) (z : Word) : Word :=
  [false,false]++(if z.headD false then z.tail else left z.tail)
def xorCarryRight (right : Word → Word) (z : Word) : Word :=
  if z.headD false then [true,false] else [false,false]++right z.tail

lemma AtCHLevel.carried_native_xor {A : Language} {j : ℕ} (hA : AtCHLevel j A)
    (left right : Word → Word)
    (hL : ComputableTidilyInPolyTime left encBits encBits)
    (hR : ComputableTidilyInPolyTime right encBits encBits) :
    ∃ L : Language,AtCHLevel (j+5) L ∧
      (∀ x,L (true::x) ↔ A x) ∧
      (∀ x,L (false::x) ↔ (A (left x) ∧ ¬A (right x)) ∨ (¬A (left x) ∧ A (right x))) := by
  have hm := headD (encA:=encBool) (encL:=encBits) false
  have hleft : ComputableTidilyInPolyTime (xorCarryLeft left) encBits encBits :=
    (bitsAppend (const [false,false]) (hm.cond bitsTail (hL.comp bitsTail))).of_enc_eq (fun z => by unfold xorCarryLeft;rfl)
  have hright : ComputableTidilyInPolyTime (xorCarryRight right) encBits encBits :=
    (hm.cond (const [true,false]) (bitsAppend (const [false,false]) (hR.comp bitsTail))).of_enc_eq
      (fun z => by unfold xorCarryRight;rfl)
  let L := fun z => (taggedOracle A (xorCarryLeft left z) ∧ ¬taggedOracle A (xorCarryRight right z)) ∨
    (¬taggedOracle A (xorCarryLeft left z) ∧ taggedOracle A (xorCarryRight right z))
  refine ⟨L,?_,?_,?_⟩
  · simpa only [Nat.add_assoc] using hA.tagged.native_xor_preimages (xorCarryLeft left) (xorCarryRight right) hleft hright
  · intro x
    simp only [L,xorCarryLeft,xorCarryRight,List.headD_cons,List.tail_cons,ite_true,
      List.cons_append,List.nil_append,taggedOracle,Bool.false_eq_true,not_false_eq_true,and_true,and_false,or_false]
  · intro x
    simp only [L,xorCarryLeft,xorCarryRight,List.headD_cons,List.tail_cons,Bool.false_eq_true,ite_false,
      List.cons_append,List.nil_append,taggedOracle]

end APSCounting893.Main
end Component_43

section Component_44
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

open Classical in
noncomputable def languageIndicator (A : Language) (x : Word) : ℕ := if A x then 1 else 0

def languageIndicatorGraphQuery (z : Word) : Word :=
  let x := unframe z
  let v := ofBits (dropFrame z)
  if v=1 then false::false::x else if v=0 then false::true::x else [true,false]

lemma native_languageIndicatorGraphQuery :
    ComputableTidilyInPolyTime languageIndicatorGraphQuery encBits encBits := by
  have hx := ComputableTidilyInPolyTime.unframe
  have hv := bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
  have htrue := bitsCons (const false) (bitsCons (const false) hx)
  have hfalse := bitsCons (const false) (bitsCons (const true) hx)
  exact (ite_decide (decide_eq' hv (const 1)) htrue
    (ite_decide (decide_eq' hv (const 0)) hfalse (const [true,false]))).of_enc_eq
      (fun z => by unfold languageIndicatorGraphQuery;rfl)

lemma AtCHLevel.language_indicator_graph {A : Language} {j : ℕ} (hA : AtCHLevel j A) :
    AtCHLevel (j+2) (NaturalGraphLanguage (languageIndicator A)) := by
  have hh := hA.native_tagged_preimage languageIndicatorGraphQuery native_languageIndicatorGraphQuery.computableInPolyTime
  convert hh using 1
  funext z
  apply propext
  classical
  unfold languageIndicatorGraphQuery NaturalGraphLanguage languageIndicator
  dsimp only
  by_cases hv1 : ofBits (dropFrame z)=1
  · rw [if_pos hv1]
    simp only [taggedOracle]
    by_cases hp : A (unframe z) <;> simp [hp,hv1]
  · by_cases hv0 : ofBits (dropFrame z)=0
    · rw [if_neg hv1,if_pos hv0]
      simp only [taggedOracle]
      by_cases hp : A (unframe z) <;> simp [hp,hv0]
    · rw [if_neg hv1,if_neg hv0]
      simp only [taggedOracle,Bool.false_eq_true]
      by_cases hp : A (unframe z)
      · simp only [if_pos hp,iff_false]
        exact fun he => hv1 he.symm
      · simp only [if_neg hp,iff_false]
        exact fun he => hv0 he.symm

lemma languageIndicator_short (A : Language) (x : Word) : (languageIndicator A x).bits.length≤1 := by
  classical
  unfold languageIndicator
  split_ifs <;> decide

end APSCounting893.Main
end Component_44

section Component_45
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma short_graph_from_bit_carry (A : Language) (H : Word → ℕ) (j c d : ℕ)
    (hA : AtCHLevel j A) (hH : ∀ x,(H x).bits.length≤polyBound c d x.length)
    (delta : Word → Word) (hd : ComputableTidilyInPolyTime delta encBits encBits)
    (hcarry : ∀ x k,A (delta (naturalBitQuery x k)) ↔ (H x).testBit k=true) :
    ∃ R : Word → ℕ,AtCHLevel (j+5) (NaturalGraphLanguage R) ∧
      (∀ x,(R x).bits.length≤polyBound (1+c) (max 0 d) x.length) ∧
      (∀ x,R (false::x)=H x) ∧
      (∀ x,R (true::x)=languageIndicator A x) := by
  have hI : ∀ x,(languageIndicator A x).bits.length≤polyBound 1 0 x.length := by
    simpa only [polyBound,pow_zero,mul_one] using languageIndicator_short A
  have hcopy : ∀ x k,languageIndicator A (delta (naturalBitQuery x k))=if (H x).testBit k then 1 else 0 := by
    classical
    intro x k
    unfold languageIndicator
    by_cases hb : (H x).testBit k=true
    · rw [if_pos ((hcarry x k).mpr hb),if_pos hb]
    · rw [if_neg (fun ha => hb ((hcarry x k).mp ha)),if_neg hb]
  obtain ⟨R,hRG,hshort,hRI,hRH⟩ := short_oracle_extension (languageIndicator A) H (j+2) c d 1 0
    hA.language_indicator_graph hI hH delta hd hcopy
  exact ⟨R,by simpa only [Nat.add_assoc] using hRG,hshort,hRH,hRI⟩

end APSCounting893.Main
end Component_45

section Component_46
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma hab_actual_bit_graph (H X B N : Word → ℕ) (P : ℕ → ℕ) (Good : Word → Prop) (j c d : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage H))
    (hH : ∀ x,(H x).bits.length≤polyBound c d x.length)
    (hB : ComputableTidilyInPolyTime B encBits encNat) (hN : ComputableTidilyInPolyTime N encBits encNat)
    (deltaX : Word × ℕ → Word) (deltaP : ℕ × ℕ → Word) (deltaRank : ℕ → Word)
    (hdX : ComputableTidilyInPolyTime deltaX (encPair encBits encNat) encBits)
    (hdP : ComputableTidilyInPolyTime deltaP (encPair encNat encNat) encBits)
    (hdRank : ComputableTidilyInPolyTime deltaRank encNat encBits)
    (hresX : ∀ x,Good x → ∀ p,p.Prime → p≠2 → H (deltaX (x,p))=X x%p)
    (hPrime : ∀ B p,H (deltaP (B,p))=if p.Prime ∧ p≠2 ∧ p≤B then 1 else 0)
    (hRankValue : ∀ k,H (deltaRank k)=P k)
    (hzero : P 0=0) (hPPrime : ∀ k,0<k → (P k).Prime) (hPOdd : ∀ k,0<k → P k≠2)
    (hPRank : ∀ k,0<k → oddPrimeCount (P k)=k)
    (hPUpper : ∀ k,0<k → P k≤4*(((k+10)^4+1)*(8*((k+10)^4+2))+1))
    (hBound : ∀ x,Good x → X x<2^B x) :
    ∃ (R : Word → ℕ) (a b : ℕ),AtCHLevel (j+825) (NaturalGraphLanguage R) ∧
      (∀ x,(R x).bits.length≤polyBound a b x.length) ∧
      (∀ x,R (true::true::false::x)=H x) ∧
      (∀ x,Good x → N x≤B x → R (false::x)=if (X x).testBit (N x) then 1 else 0) := by
  classical
  obtain ⟨L,hLG,hLval,hLcarry⟩ := hab_ranked_metadata_bit H X B N P Good j c d
    hG hH hB hN deltaX deltaP deltaRank hdX hdP hdRank hresX hPrime hRankValue hzero hPPrime hPOdd hPRank hPUpper hBound
  obtain ⟨C,hCG,hCshort,hCH,hCI⟩ := short_graph_from_bit_carry L H (j+812) c d hLG hH
    habMetadataCarryInput native_habMetadataCarryInput hLcarry
  have hCG' : AtCHLevel (j+817) (NaturalGraphLanguage C) := by simpa only [Nat.add_assoc] using hCG
  let first := fun x => deltaRank (habRankOffset B x)
  let second := fun x => deltaRank (habRankOffset B x+N x*habAuxiliaryWidth B N x)
  have hfirst : ComputableTidilyInPolyTime first encBits encBits :=
    hdRank.comp (native_habRankOffset B hB)
  have hsecond : ComputableTidilyInPolyTime second encBits encBits :=
    hdRank.comp (binary_add' (native_habRankOffset B hB)
      (binary_mul' hN (native_habAuxiliaryWidth B N hB hN)))
  let D := fun x => if (X x).testBit (N x) then 1 else 0
  let G := fun x => Good x ∧ N x≤B x
  have hvalue : ∀ x,G x →
      C (true::false::habMetaPack (x,(H (first x),H (second x))))=D x := by
    intro x hg
    change C (true::false::habMetaPack (x,(H (deltaRank (habRankOffset B x)),
      H (deltaRank (habRankOffset B x+N x*habAuxiliaryWidth B N x)))))=_
    rw [hRankValue,hRankValue,hCI]
    let w := habMetaPack (x,(P (habRankOffset B x),P (habRankOffset B x+N x*habAuxiliaryWidth B N x)))
    have hw : habMetaGood P Good B N w := habMetaGood_pack P Good B N x hg.1 hg.2
    have hdecode : habMetaPayload w=x :=
      (habMetaPack_decode x (P (habRankOffset B x)) (P (habRankOffset B x+N x*habAuxiliaryWidth B N x))).1
    have hbit : L (false::w) ↔ (X x).testBit (N x)=true := by
      simpa only [hdecode] using hLval w hw
    change languageIndicator L (false::w)=D x
    unfold languageIndicator
    dsimp only [D]
    by_cases hb : (X x).testBit (N x)=true
    · rw [if_pos (hbit.mpr hb),if_pos hb]
    · rw [if_neg (fun hl => hb (hbit.mp hl)),if_neg hb]
  obtain ⟨R,a,b,hRG,hRshort,hRC,hRval⟩ := two_short_oracle_parameter_substitution C H D G
    (j+817) (1+c) (max 0 d) hCG' hCshort habMetaPack native_habMetaPack first second hfirst hsecond hCH hvalue
  refine ⟨R,a,b,?_,hRshort,?_,?_⟩
  · simpa only [Nat.add_assoc] using hRG
  · intro x
    rw [hRC,hCH]
  · intro x hg hs
    exact hRval x ⟨hg,hs⟩

end APSCounting893.Main
end Component_46

section Component_47
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma hab_uniform_native_bit_graph (H X B N : Word → ℕ) (P : ℕ → ℕ) (Good : Word → Prop) (j c d : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage H))
    (hH : ∀ x,(H x).bits.length≤polyBound c d x.length)
    (hB : ComputableTidilyInPolyTime B encBits encNat) (hN : ComputableTidilyInPolyTime N encBits encNat)
    (deltaX : Word × ℕ → Word) (deltaP : ℕ × ℕ → Word) (deltaRank : ℕ → Word)
    (hdX : ComputableTidilyInPolyTime deltaX (encPair encBits encNat) encBits)
    (hdP : ComputableTidilyInPolyTime deltaP (encPair encNat encNat) encBits)
    (hdRank : ComputableTidilyInPolyTime deltaRank encNat encBits)
    (hresX : ∀ x,Good x → ∀ p,p.Prime → p≠2 → H (deltaX (x,p))=X x%p)
    (hPrime : ∀ B p,H (deltaP (B,p))=if p.Prime ∧ p≠2 ∧ p≤B then 1 else 0)
    (hRankValue : ∀ k,H (deltaRank k)=P k)
    (hzero : P 0=0) (hPPrime : ∀ k,0<k → (P k).Prime) (hPOdd : ∀ k,0<k → P k≠2)
    (hPRank : ∀ k,0<k → oddPrimeCount (P k)=k)
    (hPUpper : ∀ k,0<k → P k≤4*(((k+10)^4+1)*(8*((k+10)^4+2))+1))
    (hBound : ∀ x,Good x → X x<2^B x) :
    ∃ (R : Word → ℕ) (a b : ℕ),AtCHLevel (j+828) (NaturalGraphLanguage R) ∧
      (∀ x,(R x).bits.length≤polyBound a b x.length) ∧
      (∀ x,R (true::true::false::x)=H x) ∧
      (∀ x,Good x → R (false::x)=if (X x).testBit (N x) then 1 else 0) := by
  obtain ⟨C,a,b,hCG,hCshort,hCH,hCval⟩ := hab_actual_bit_graph H X B N P Good j c d
    hG hH hB hN deltaX deltaP deltaRank hdX hdP hdRank hresX hPrime hRankValue hzero hPPrime hPOdd hPRank hPUpper hBound
  let phi := fun z : Word × ℕ =>
    if z.1.headD false then z.2 else if N z.1.tail≤B z.1.tail then z.2 else 0
  have hphi : ComputableTidilyInPolyTime phi (encPair encBits encNat) encNat := by
    have hi := id' (encIn:=encPair encBits encNat)
    have ht := bitsTail.comp hi.fst'
    have hm := (headD (encA:=encBool) (encL:=encBits) false).comp hi.fst'
    exact (hm.cond hi.snd' (ite_decide (binary_le' (hN.comp ht) (hB.comp ht)) hi.snd' (const 0))).of_enc_eq
      (fun z => rfl)
  let R := fun z => phi (z,C z)
  have hRG : AtCHLevel (j+828) (NaturalGraphLanguage R) := by
    simpa only [Nat.add_assoc] using hCG.short_graph_postcomp a b hCshort phi hphi
  refine ⟨R,a,b,hRG,?_,?_,?_⟩
  · intro x
    have hle : R x≤C x := by
      dsimp only [R,phi]
      split_ifs <;> omega
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr (hle.trans_lt (Nat.size_le.mp (by simpa only [Nat.size_eq_bits_len] using hCshort x)))
  · intro x
    change phi (true::true::false::x,C (true::true::false::x))=_
    simp only [phi,List.headD_cons,ite_true,hCH]
  · intro x hg
    change (if N x≤B x then C (false::x) else 0)=_
    by_cases hs : N x≤B x
    · rw [if_pos hs]
      exact hCval x hg hs
    · rw [if_neg hs]
      have hx : X x<2^N x := (hBound x hg).trans_le (Nat.pow_le_pow_right (by decide) (by omega : B x≤N x))
      rw [Nat.testBit_eq_false_of_lt hx]
      rfl

end APSCounting893.Main
end Component_47

section Component_48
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
end Component_48

section Component_49
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def bitOracleTransformQuery (phi : Word × ℕ → Word) (z : Word) : Word :=
  (parseNaturalBitQuery z).elim [true,false] phi

lemma native_bitOracleTransformQuery (phi : Word × ℕ → Word)
    (hphi : ComputableTidilyInPolyTime phi (encPair encBits encNat) encBits) :
    ComputableTidilyInPolyTime (bitOracleTransformQuery phi) encBits encBits := by
  have hh := hphi.comp (snd encBits (encPair encBits encNat))
  exact (optionElimWithInput
    (body:=fun (_ : Word) (u : Word × ℕ) => phi u)
    native_parseNaturalBitQuery (const [true,false]) hh).of_enc_eq
      (fun z => by unfold bitOracleTransformQuery;rfl)

lemma bitOracleTransformQuery_correct (F G : Word → ℕ) (phi : Word × ℕ → Word)
    (hbits : ∀ x k,taggedOracle (NaturalBitLanguage F) (phi (x,k)) ↔ (G x).testBit k=true)
    (z : Word) :
    taggedOracle (NaturalBitLanguage F) (bitOracleTransformQuery phi z) ↔ NaturalBitLanguage G z := by
  unfold bitOracleTransformQuery
  cases hp : parseNaturalBitQuery z with
  | none =>
    simp only [Option.elim_none,taggedOracle,Bool.false_eq_true,false_iff]
    rintro ⟨x,k,he,hb⟩
    rw [he,parseNaturalBitQuery_code] at hp
    cases hp
  | some u =>
    simp only [Option.elim_some]
    rw [hbits]
    have he := parseNaturalBitQuery_inverse z u.1 u.2 hp
    rw [he,naturalBitQuery_correct]

lemma AtCHLevel.native_bit_oracle_transform {F G : Word → ℕ} {j : ℕ}
    (hF : AtCHLevel j (NaturalBitLanguage F)) (phi : Word × ℕ → Word)
    (hphi : ComputableTidilyInPolyTime phi (encPair encBits encNat) encBits)
    (hbits : ∀ x k,taggedOracle (NaturalBitLanguage F) (phi (x,k)) ↔ (G x).testBit k=true) :
    AtCHLevel (j+2) (NaturalBitLanguage G) := by
  have hh := hF.native_tagged_preimage (bitOracleTransformQuery phi)
    (native_bitOracleTransformQuery phi hphi).computableInPolyTime
  have he : (fun z => taggedOracle (NaturalBitLanguage F) (bitOracleTransformQuery phi z))=
      NaturalBitLanguage G := by
    funext z
    exact propext (bitOracleTransformQuery_correct F G phi hbits z)
  rw [he] at hh
  exact hh

end APSCounting893.Main
end Component_49

section Component_50
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma bitOracleTransformLanguage_correct (A : Language) (G : Word → ℕ) (phi : Word × ℕ → Word)
    (hbits : ∀ x k,taggedOracle A (phi (x,k)) ↔ (G x).testBit k=true)
    (z : Word) :
    taggedOracle A (bitOracleTransformQuery phi z) ↔ NaturalBitLanguage G z := by
  unfold bitOracleTransformQuery
  cases hp : parseNaturalBitQuery z with
  | none =>
    simp only [Option.elim_none,taggedOracle,Bool.false_eq_true,false_iff]
    rintro ⟨x,k,he,hb⟩
    rw [he,parseNaturalBitQuery_code] at hp
    cases hp
  | some u =>
    simp only [Option.elim_some]
    rw [hbits]
    have he := parseNaturalBitQuery_inverse z u.1 u.2 hp
    rw [he,naturalBitQuery_correct]

lemma AtCHLevel.general_native_bit_transform {A : Language} {G : Word → ℕ} {j : ℕ}
    (hA : AtCHLevel j A) (phi : Word × ℕ → Word)
    (hphi : ComputableTidilyInPolyTime phi (encPair encBits encNat) encBits)
    (hbits : ∀ x k,taggedOracle A (phi (x,k)) ↔ (G x).testBit k=true) :
    AtCHLevel (j+2) (NaturalBitLanguage G) := by
  have hh := hA.native_tagged_preimage (bitOracleTransformQuery phi)
    (native_bitOracleTransformQuery phi hphi).computableInPolyTime
  convert hh using 1
  funext z
  exact propext (bitOracleTransformLanguage_correct A G phi hbits z).symm

end APSCounting893.Main
end Component_50

section Component_51
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def crtToBinaryBitQuery (z : Word × ℕ) : Word :=
  [false,false]++frame (false::pairWord z.1 z.2.bits)++(1 : ℕ).bits

lemma native_crtToBinaryBitQuery :
    ComputableTidilyInPolyTime crtToBinaryBitQuery (encPair encBits encNat) encBits := by
  have hi := id' (encIn:=encPair encBits encNat)
  have hword := bitsCons (const false) (native_pairWord _ _ hi.fst' (natBits.comp hi.snd'))
  exact (bitsAppend (const [false,false])
    (bitsAppend ((bitsFrame encBits).comp hword) (const (1 : ℕ).bits))).of_enc_eq (fun z => rfl)

lemma uniform_crt_to_binary_proof (H X B : Word → ℕ) (P : ℕ → ℕ) (j c d : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage H))
    (hH : ∀ x,(H x).bits.length≤polyBound c d x.length)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (deltaX : Word × ℕ → Word) (deltaP : ℕ × ℕ → Word) (deltaRank : ℕ → Word)
    (hdX : ComputableTidilyInPolyTime deltaX (encPair encBits encNat) encBits)
    (hdP : ComputableTidilyInPolyTime deltaP (encPair encNat encNat) encBits)
    (hdRank : ComputableTidilyInPolyTime deltaRank encNat encBits)
    (hresX : ∀ x p,p.Prime → p≠2 → H (deltaX (x,p))=X x%p)
    (hPrime : ∀ M p,H (deltaP (M,p))=if p.Prime ∧ p≠2 ∧ p≤M then 1 else 0)
    (hRankValue : ∀ k,H (deltaRank k)=P k)
    (hzero : P 0=0) (hPPrime : ∀ k,0<k → (P k).Prime) (hPOdd : ∀ k,0<k → P k≠2)
    (hPRank : ∀ k,0<k → oddPrimeCount (P k)=k)
    (hPUpper : ∀ k,0<k → P k≤4*(((k+10)^4+1)*(8*((k+10)^4+2))+1))
    (hBound : ∀ x,X x<2^B x) :
    AtCHLevel (j+830) (NaturalBitLanguage X) := by
  let X' := fun u => X (unframe u)
  let B' := fun u => B (unframe u)
  let N' := fun u => ofBits (dropFrame u)
  let dX := fun z : Word × ℕ => deltaX (unframe z.1,z.2)
  have hB' : ComputableTidilyInPolyTime B' encBits encNat := hB.comp ComputableTidilyInPolyTime.unframe
  have hN' : ComputableTidilyInPolyTime N' encBits encNat := bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
  have hdX' : ComputableTidilyInPolyTime dX (encPair encBits encNat) encBits := by
    have hi := id' (encIn:=encPair encBits encNat)
    exact hdX.comp ((ComputableTidilyInPolyTime.unframe.comp hi.fst').prod hi.snd')
  obtain ⟨R,a,b,hRG,hRshort,hRH,hRval⟩ := hab_uniform_native_bit_graph H X' B' N' P (fun _ => True) j c d
    hG hH hB' hN' dX deltaP deltaRank hdX' hdP hdRank
    (fun u hu p hp hp2 => hresX _ _ hp hp2) hPrime hRankValue hzero hPPrime hPOdd hPRank hPUpper
    (fun u hu => hBound _)
  have hbits : ∀ x k,taggedOracle (NaturalGraphLanguage R) (crtToBinaryBitQuery (x,k)) ↔ (X x).testBit k=true := by
    intro x k
    have hv := hRval (pairWord x k.bits) trivial
    change R (false::pairWord x k.bits)=
      if (X (unframe (pairWord x k.bits))).testBit (ofBits (dropFrame (pairWord x k.bits))) then 1 else 0 at hv
    simp only [unframe_pairWord,dropFrame_pairWord,ofBits,Nat.foldr_bit_bits] at hv
    simp only [crtToBinaryBitQuery,List.append_assoc,List.cons_append,List.nil_append,taggedOracle,NaturalGraphLanguage,
      unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
    rw [hv]
    cases hb : (X x).testBit k <;> simp only [hb,Bool.false_eq_true,ite_false,ite_true,Nat.zero_ne_one]
  have hh := hRG.general_native_bit_transform crtToBinaryBitQuery native_crtToBinaryBitQuery hbits
  simpa only [Nat.add_assoc] using hh

end APSCounting893.Main
end Component_51

section Component_52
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
end Component_52

section Component_53
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma uniform_crt_to_binary_from_short_residues_proof (H X B : Word → ℕ) (j c d : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage H))
    (hH : ∀ x,(H x).bits.length≤polyBound c d x.length)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (deltaX : Word × ℕ → Word)
    (hdX : ComputableTidilyInPolyTime deltaX (encPair encBits encNat) encBits)
    (hresX : ∀ x p,p.Prime → p≠2 → H (deltaX (x,p))=X x%p)
    (hBound : ∀ x,X x<2^B x) :
    AtCHLevel (j+984) (NaturalBitLanguage X) := by
  have hHB : AtCHLevel (j+3) (NaturalBitLanguage H) := hG.short_graph_bits c d hH
  have hExp : ∀ x,(H x).bits.length≤2^polyBound c d x.length :=
    fun x => (hH x).trans Nat.lt_two_pow_self.le
  obtain ⟨R,C,e,f,hRG,hRshort,hCG,hCshort,hCR,hCount,hRcopy⟩ := shared_prime_count_oracle H (j+3) c d hExp hHB
  have hCG' : AtCHLevel (j+75) (NaturalGraphLanguage C) := by simpa only [Nat.add_assoc] using hCG
  obtain ⟨E,u,v,hEG,hEshort,hEC,hEzero,hEPrime⟩ := uniform_prime_ranks C (j+75) e f hCG' hCshort hCount
  have hEG' : AtCHLevel (j+86) (NaturalGraphLanguage E) := by simpa only [Nat.add_assoc] using hEG
  let oldQuery := fun q => true::originalBitCarrierDomain q
  have hOldNative : ComputableTidilyInPolyTime oldQuery encBits encBits :=
    bitsCons (const true) native_originalBitCarrierDomain
  have hOld : ∀ x k,E (oldQuery (naturalBitQuery x k))=if (H x).testBit k then 1 else 0 := by
    intro x k
    change E (true::originalBitCarrierDomain (naturalBitQuery x k))=_
    rw [hEC]
    exact originalBitCarrier_correct H C R hCR hRcopy x k
  obtain ⟨D,hDG,hDshort,hDE,hDH⟩ := short_oracle_extension E H (j+86) c d u v hEG' hEshort hH oldQuery hOldNative hOld
  have hDG' : AtCHLevel (j+89) (NaturalGraphLanguage D) := by simpa only [Nat.add_assoc] using hDG
  obtain ⟨J,deltaP,hJG,hJshort,hJD,hJco,hdP,hPrime⟩ := prime_basis_from_short_graph D (j+89) (u+c) (max v d) hDG' hDshort
  have hJG' : AtCHLevel (j+154) (NaturalGraphLanguage J) := by simpa only [Nat.add_assoc] using hJG
  let P := fun (k : ℕ) => E (false::k.bits)
  let dX := fun z => false::false::deltaX z
  let dRank := fun k : ℕ => false::true::false::k.bits
  have hdX' : ComputableTidilyInPolyTime dX (encPair encBits encNat) encBits :=
    bitsCons (const false) (bitsCons (const false) hdX)
  have hdRank : ComputableTidilyInPolyTime dRank encNat encBits :=
    bitsCons (const false) (bitsCons (const true) (bitsCons (const false) natBits))
  have hXJ : ∀ x p,p.Prime → p≠2 → J (dX (x,p))=X x%p := by
    intro x p hp hp2
    change J (false::false::deltaX (x,p))=_
    rw [hJD,hDH]
    exact hresX x p hp hp2
  have hRankJ : ∀ k,J (dRank k)=P k := by
    intro k
    change J (false::true::false::k.bits)=_
    rw [hJD,hDE]
  have hh := uniform_crt_to_binary_proof J X B P (j+154) (1+(u+c)) (max 1 (max v d))
    hJG' hJshort hB dX deltaP dRank hdX' hdP hdRank hXJ hPrime hRankJ hEzero
    (fun k hk => (hEPrime k hk).1) (fun k hk => (hEPrime k hk).2.1)
    (fun k hk => (hEPrime k hk).2.2.1) (fun k hk => (hEPrime k hk).2.2.2) hBound
  simpa only [Nat.add_assoc] using hh

end APSCounting893.Main
end Component_53

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution (H X B : Word → ℕ) (j c d : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage H))
    (hH : ∀ x,(H x).bits.length≤polyBound c d x.length)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (deltaX : Word × ℕ → Word)
    (hdX : ComputableTidilyInPolyTime deltaX (encPair encBits encNat) encBits)
    (hresX : ∀ x p,p.Prime → p≠2 → H (deltaX (x,p))=X x%p)
    (hBound : ∀ x,X x<2^B x) :
    AtCHLevel (j+984) (NaturalBitLanguage X) := by
  exact uniform_crt_to_binary_from_short_residues_proof H X B j c d hG hH hB deltaX hdX hresX hBound
