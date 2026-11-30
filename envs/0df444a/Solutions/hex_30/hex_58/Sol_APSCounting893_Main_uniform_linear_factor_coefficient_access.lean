-- Prove2me | solution 1 for APSCounting893.Main.uniform_linear_factor_coefficient_access
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:15.180354+00:00
-- url     : https://prove2.me/submissions/a11c3646-0e2c-4feb-aa26-f19a6a69cf93

import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_12.hex_08.Def_APSCounting893_Main_ModularJacobianComputation
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Definitions.hex_49.hex_b4.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Words
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Theorems.hex_63.hex_9f.Thm_APSCounting893_Main_bounded_majority_oracle_pp
import Theorems.hex_9e.hex_89.Thm_APSCounting893_Main_bounded_quantification_oracle_pp
import Theorems.hex_02.hex_a0.Thm_APSCounting893_Main_native_polynomial_oracle_preimage
import Theorems.hex_a6.hex_21.Thm_APSCounting893_Main_native_polynomial_simulation
import Theorems.hex_3e.hex_ff.Thm_APSCounting893_Main_stack_program_polynomial_simulation
import Theorems.hex_12.hex_b8.Thm_APSCounting893_Main_uniform_implicit_gate_product
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_modAdd : ComputableTidilyInPolyTime
    (fun q : ℕ × (ℕ × ℕ) => modAdd q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encNat encNat)) encNat := by
  have hi := id' (encIn:=encPair encNat (encPair encNat encNat))
  exact binary_mod' (binary_add' hi.snd'.fst' hi.snd'.snd') hi.fst'

lemma native_modMul : ComputableTidilyInPolyTime
    (fun q : ℕ × (ℕ × ℕ) => modMul q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encNat encNat)) encNat := by
  have hi := id' (encIn:=encPair encNat (encPair encNat encNat))
  exact binary_mod' (binary_mul' hi.snd'.fst' hi.snd'.snd') hi.fst'

lemma native_modSub : ComputableTidilyInPolyTime
    (fun q : ℕ × (ℕ × ℕ) => modSub q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encNat encNat)) encNat := by
  have hi := id' (encIn:=encPair encNat (encPair encNat encNat))
  have hp := hi.fst'
  exact binary_mod' (binary_sub' (binary_add' (binary_mod' hi.snd'.fst' hp) hp)
    (binary_mod' hi.snd'.snd' hp)) hp

lemma native_modSigned : ComputableTidilyInPolyTime
    (fun q : ℕ × (Bool × ℕ) => modSigned q.1 q.2)
    (encPair encNat (encPair encBool encNat)) encNat := by
  have hi := id' (encIn:=encPair encNat (encPair encBool encNat))
  have hnegative := native_modSub.comp (hi.fst'.prod ((const 0).prod hi.snd'.snd'))
  have hpositive := binary_mod' hi.snd'.snd' hi.fst'
  exact hi.snd'.fst'.cond hnegative hpositive

lemma native_residueJetAdd : ComputableTidilyInPolyTime
    (fun q : ℕ × (ResidueJet × ResidueJet) => residueJetAdd q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encResidueJet encResidueJet)) encResidueJet := by
  have hi := id' (encIn:=encPair encNat (encPair encResidueJet encResidueJet))
  exact (native_modAdd.comp (hi.fst'.prod (hi.snd'.fst'.fst'.prod hi.snd'.snd'.fst'))).prod
    (native_modAdd.comp (hi.fst'.prod (hi.snd'.fst'.snd'.prod hi.snd'.snd'.snd')))

lemma native_residueJetSub : ComputableTidilyInPolyTime
    (fun q : ℕ × (ResidueJet × ResidueJet) => residueJetSub q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encResidueJet encResidueJet)) encResidueJet := by
  have hi := id' (encIn:=encPair encNat (encPair encResidueJet encResidueJet))
  exact (native_modSub.comp (hi.fst'.prod (hi.snd'.fst'.fst'.prod hi.snd'.snd'.fst'))).prod
    (native_modSub.comp (hi.fst'.prod (hi.snd'.fst'.snd'.prod hi.snd'.snd'.snd')))

lemma native_residueJetMul : ComputableTidilyInPolyTime
    (fun q : ℕ × (ResidueJet × ResidueJet) => residueJetMul q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encResidueJet encResidueJet)) encResidueJet := by
  have hi := id' (encIn:=encPair encNat (encPair encResidueJet encResidueJet))
  have hprod := native_modMul.comp (hi.fst'.prod (hi.snd'.fst'.fst'.prod hi.snd'.snd'.fst'))
  have hleft := native_modMul.comp (hi.fst'.prod (hi.snd'.fst'.fst'.prod hi.snd'.snd'.snd'))
  have hright := native_modMul.comp (hi.fst'.prod (hi.snd'.fst'.snd'.prod hi.snd'.snd'.fst'))
  exact hprod.prod (native_modAdd.comp (hi.fst'.prod (hleft.prod hright)))

end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def linearFactorPackingWidth (N A : Word → ℕ) (x : Word) : ℕ :=
  (N x+1)*((A x+1).bits.length+1)+1
lemma native_linearFactorPackingWidth (N A : Word → ℕ)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hA : ComputableTidilyInPolyTime A encBits encNat) :
    ComputableTidilyInPolyTime (linearFactorPackingWidth N A) encBits encNat := by
  have hL:=unary_to_binary.comp ((encoding_length encNat).comp (binary_add' hA (const 1)))
  exact (binary_add' (binary_mul' (binary_add' hN (const 1)) (binary_add' hL (const 1))) (const 1)).of_enc_eq
    (fun _=>by simp only [linearFactorPackingWidth,Function.comp_apply,encNat_apply])
def boundedLinearFactorPoint (a : Word × ℕ → ℕ) (A : Word → ℕ) (z : Word) : ℕ :=
  min (a (unframe z,ofBits (dropFrame z))) (A (unframe z))
lemma native_boundedLinearFactorPoint (a : Word × ℕ → ℕ) (A : Word → ℕ)
    (ha : ComputableTidilyInPolyTime a (encPair encBits encNat) encNat)
    (hA : ComputableTidilyInPolyTime A encBits encNat) :
    ComputableTidilyInPolyTime (boundedLinearFactorPoint a A) encBits encNat := by
  have hx:=ComputableTidilyInPolyTime.unframe
  have hi:=bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
  have hv:=ha.comp (hx.prod hi)
  have hB:=hA.comp hx
  exact (ite_decide (binary_le' hv hB) hv hB).of_enc_eq (fun z=>by
    simp only [boundedLinearFactorPoint,Function.comp_apply,min_def])
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

def fastUnaryPrefix (w : Word) : Option (ℕ × Word):=
  let n:=w.idxOf false
  if n < w.length then some (n,w.drop (n+1)) else none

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
      by_cases h : w.idxOf false < w.length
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
  if p.1 ≤ p.2.length then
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
    if p.1 ≤ p.2.length then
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
    Set.ncard {w : Word | w.length=s ∧ ofBits w < t}=t := by
  have he : {w : Word | w.length=s ∧ ofBits w < t}=
      lowBits s '' {n : ℕ | n < t} := by
    ext w
    constructor
    · rintro ⟨hlen,hval⟩
      refine ⟨ofBits w,hval,?_⟩
      rw [ofBits_eq_lsbValue,←hlen,lowBits_lsbValue]
    · rintro ⟨n,hn,rfl⟩
      refine ⟨length_lowBits _ _,?_⟩
      rw [ofBits_eq_lsbValue,lsbValue_lowBits (hn.trans_le ht)]
      exact hn
  have hi : Set.InjOn (lowBits s) {n : ℕ | n < t} := by
    intro n hn m hm he
    have hv := congrArg lsbValue he
    simpa only [lsbValue_lowBits (hn.trans_le ht),lsbValue_lowBits (hm.trans_le ht)] using hv
  rw [he,hi.ncard_image]
  have hr : {n : ℕ | n < t}=(Finset.range t : Set ℕ) := by ext n;simp
  rw [hr]
  simp

lemma words_fixed_length_ncard (s : ℕ) : Set.ncard {w : Word | w.length=s}=2^s := by
  have he : {w : Word | w.length=s}={w : Word | w.length=s ∧ ofBits w < 2^s} := by
    ext w
    constructor
    · intro h
      have hlen : w.length=s := h
      exact ⟨h,by simpa only [hlen,ofBits] using Nat.foldr_bit_lt w⟩
    · exact And.left
  rw [he,words_below_threshold_ncard s (2^s) le_rfl]

lemma words_at_least_threshold_ncard (s t : ℕ) :
    Set.ncard {w : Word | w.length=s ∧ t ≤ ofBits w}=2^s-t := by
  classical
  let U : Set Word := {w | w.length=s}
  let V : Set Word := {w | w.length=s ∧ ofBits w < t}
  have hu : U.Finite := by
    apply Set.finite_of_ncard_ne_zero
    apply Nat.ne_of_gt
    rw [show U={w : Word | w.length=s} by rfl,words_fixed_length_ncard]
    positivity
  have hv : V ⊆ U := fun _ h => h.1
  have he : {w : Word | w.length=s ∧ t ≤ ofBits w}=U\V := by ext w;simp [U,V];omega
  rw [he,Set.ncard_sdiff hv (hu.subset hv),show U={w : Word | w.length=s} by rfl,words_fixed_length_ncard]
  by_cases ht : t ≤ 2^s
  · rw [show V={w : Word | w.length=s ∧ ofBits w < t} by rfl,words_below_threshold_ncard s t ht]
  · have hV : V=U := by
      ext w
      constructor
      · exact fun h => h.1
      · intro h;refine ⟨h,?_⟩
        have hlen : w.length=s := h
        have hb : ofBits w < 2^s := by simpa only [hlen,ofBits] using Nat.foldr_bit_lt w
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
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def naturalBitMembershipTest (bit : Word × ℕ → Bool) (z : Word) : Bool :=
  (parseNaturalBitQuery z).elim false bit
lemma native_naturalBitMembershipTest (bit : Word × ℕ → Bool)
    (hBit : ComputableTidilyInPolyTime bit (encPair encBits encNat) encBool) :
    ComputableTidilyInPolyTime (naturalBitMembershipTest bit) encBits encBool := by
  exact (optionElimWithInput (body:=fun (_ : Word) (q : Word × ℕ)=>bit q)
    native_parseNaturalBitQuery (const false) (hBit.comp (snd encBits (encPair encBits encNat)))).of_enc_eq
    (fun _=>rfl)
lemma naturalBitMembershipTest_correct (F : Word → ℕ) (bit : Word × ℕ → Bool)
    (hBit : ∀ x q,bit (x,q)=(F x).testBit q) (z : Word) :
    naturalBitMembershipTest bit z=true ↔ NaturalBitLanguage F z := by
  unfold naturalBitMembershipTest
  cases hp : parseNaturalBitQuery z with
  | none=>
    simp only [Option.elim_none,Bool.false_eq_true,false_iff]
    rintro ⟨x,q,he,hb⟩
    rw [he,parseNaturalBitQuery_code] at hp
    cases hp
  | some v=>
    simp only [Option.elim_some,hBit]
    rw [parseNaturalBitQuery_inverse z v.1 v.2 hp,naturalBitQuery_correct]
lemma native_natural_bits_level_zero (F : Word → ℕ) (bit : Word × ℕ → Bool)
    (hNative : ComputableTidilyInPolyTime bit (encPair encBits encNat) encBool)
    (hBit : ∀ x q,bit (x,q)=(F x).testBit q) :
    AtCHLevel 0 (NaturalBitLanguage F) := by
  have hh:=native_polynomial_simulation.2 (naturalBitMembershipTest bit)
    (native_naturalBitMembershipTest bit hNative).computableInPolyTime (fun _=>False)
  have he : (fun z=>naturalBitMembershipTest bit z=true)=NaturalBitLanguage F := by
    funext z
    exact propext (naturalBitMembershipTest_correct F bit hBit z)
  rw [he] at hh
  exact hh
end APSCounting893.Main
end Component_9

section Component_10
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
end Component_10

section Component_11
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma powerOfTwo_bounded_add_testBit (w a q : ℕ) (ha : a < 2^w) :
    (2^w+a).testBit q=if q < w then a.testBit q else decide (q=w) := by
  have hh:=Nat.testBit_two_pow_mul_add 1 ha q
  simp only [mul_one] at hh
  rw [hh]
  by_cases hq : q < w
  · rw [if_pos hq,if_pos hq]
  · rw [if_neg hq,if_neg hq]
    have he : q-w=0 ↔ q=w := by omega
    apply Bool.eq_iff_iff.mpr
    simpa only [Nat.testBit_one_eq_true_iff_self_eq_zero,decide_eq_true_eq] using he
def nativePowerOfTwoBoundedAdditionBit (width value : Word → ℕ) (q : Word × ℕ) : Bool :=
  if q.2 < width q.1 then (value q.1).testBit q.2 else decide (q.2=width q.1)
lemma native_powerOfTwoBoundedAdditionBit (width value : Word → ℕ)
    (hw : ComputableTidilyInPolyTime width encBits encNat)
    (hv : ComputableTidilyInPolyTime value encBits encNat) :
    ComputableTidilyInPolyTime (nativePowerOfTwoBoundedAdditionBit width value) (encPair encBits encNat) encBool := by
  have hx:=fst encBits encNat
  have hq:=snd encBits encNat
  exact (ite_decide (binary_lt' hq (hw.comp hx)) (native_binary_bit_read.comp ((hv.comp hx).prod hq))
    (decide_eq' hq (hw.comp hx))).of_enc_eq (fun _=>rfl)
lemma powerOfTwo_bounded_add_bits_level_zero (width value : Word → ℕ)
    (hw : ComputableTidilyInPolyTime width encBits encNat)
    (hv : ComputableTidilyInPolyTime value encBits encNat)
    (hBound : ∀ x,value x < 2^width x) :
    AtCHLevel 0 (NaturalBitLanguage (fun x=>2^width x+value x)) := by
  apply native_natural_bits_level_zero _ (nativePowerOfTwoBoundedAdditionBit width value)
    (native_powerOfTwoBoundedAdditionBit width value hw hv)
  intro x q
  exact (powerOfTwo_bounded_add_testBit (width x) (value x) q (hBound x)).symm
end APSCounting893.Main
end Component_11

section Component_12
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma powerOfTwo_bounded_add_exponential_height (width value : Word → ℕ)
    (hw : ComputableTidilyInPolyTime width encBits encNat)
    (hBound : ∀ x,value x < 2^width x) :
    ∃ c d : ℕ,∀ x,(2^width x+value x).bits.length ≤ 2^polyBound c d x.length := by
  obtain ⟨c,d,hLen⟩:=(binary_add' hw (const 1)).polyBounded_length.exists_le
  have hh : ∀ x,(width x+1).bits.length ≤ polyBound c d x.length := by
    simpa only [encNat_apply,encBits_apply,polyBound] using hLen
  refine ⟨c,d,?_⟩
  intro x
  have hW : width x+1 < 2^polyBound c d x.length :=
    Nat.size_le.mp (by simpa only [Nat.size_eq_bits_len] using hh x)
  have hF : 2^width x+value x < 2^(width x+1) := by
    have hv:=hBound x
    rw [pow_succ]
    omega
  have hBits : (2^width x+value x).bits.length ≤ width x+1 := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr hF
  exact hBits.trans hW.le
end APSCounting893.Main
end Component_12

section Component_13
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma linearFactorPackingWidth_point_bound (N A : Word → ℕ) (x : Word) :
    A x < 2^linearFactorPackingWidth N A x := by
  have hh : A x+1 < 2^(A x+1).bits.length:=Nat.size_le.mp (by rw [Nat.size_eq_bits_len])
  have hw : (A x+1).bits.length ≤ linearFactorPackingWidth N A x := by
    unfold linearFactorPackingWidth
    nlinarith
  exact (Nat.lt_succ_self (A x)).trans_le (hh.le.trans (Nat.pow_le_pow_right (by decide) hw))
def linearFactorPackingInput (N A : Word → ℕ) (a : Word × ℕ → ℕ) (z : Word) : ℕ :=
  2^linearFactorPackingWidth N A (unframe z)+boundedLinearFactorPoint a A z
lemma linearFactorPackingInput_bound (N A : Word → ℕ) (a : Word × ℕ → ℕ) (z : Word) :
    boundedLinearFactorPoint a A z < 2^linearFactorPackingWidth N A (unframe z) :=
  (min_le_right _ _).trans_lt (linearFactorPackingWidth_point_bound N A (unframe z))
lemma linearFactorPackingInput_bits (N A : Word → ℕ) (a : Word × ℕ → ℕ)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hA : ComputableTidilyInPolyTime A encBits encNat)
    (ha : ComputableTidilyInPolyTime a (encPair encBits encNat) encNat) :
    AtCHLevel 0 (NaturalBitLanguage (linearFactorPackingInput N A a)) := by
  exact powerOfTwo_bounded_add_bits_level_zero
    (fun z=>linearFactorPackingWidth N A (unframe z)) (boundedLinearFactorPoint a A)
    ((native_linearFactorPackingWidth N A hN hA).comp ComputableTidilyInPolyTime.unframe)
    (native_boundedLinearFactorPoint a A ha hA) (linearFactorPackingInput_bound N A a)
lemma linearFactorPackingInput_height (N A : Word → ℕ) (a : Word × ℕ → ℕ)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hA : ComputableTidilyInPolyTime A encBits encNat) :
    ∃ c d : ℕ,∀ z,(linearFactorPackingInput N A a z).bits.length ≤ 2^polyBound c d z.length := by
  exact powerOfTwo_bounded_add_exponential_height
    (fun z=>linearFactorPackingWidth N A (unframe z)) (boundedLinearFactorPoint a A)
    ((native_linearFactorPackingWidth N A hN hA).comp ComputableTidilyInPolyTime.unframe)
    (linearFactorPackingInput_bound N A a)
end APSCounting893.Main
end Component_13

section Component_14
set_option autoImplicit false
namespace APSCounting893.Main

lemma bounded_natural_digits_block (B : ℕ) (hB : 0 < B) (a : List ℕ)
    (ha : ∀ x ∈ a,x < B) (q : ℕ) :
    Nat.ofDigits B a/B^q%B=a.getD q 0 := by
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop q hB a ha,Nat.ofDigits_mod_eq_head!]
  have hHead : (a.drop q).head! = a.getD q 0 := by
    simp only [List.head!_eq_head?_getD,List.head?_drop,List.getD]
    rfl
  rw [hHead]
  apply Nat.mod_eq_of_lt
  by_cases hq : q < a.length
  · rw [List.getD_eq_getElem _ _ hq]
    exact ha _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact hB
end APSCounting893.Main
end Component_14

section Component_15
set_option autoImplicit false
namespace APSCounting893.Main

lemma ofDigits_range_map (B N : ℕ) (a : ℕ → ℕ) :
    Nat.ofDigits B ((List.range N).map a)=∑ i ∈ Finset.range N,a i*B^i := by
  induction N with
  | zero=>simp
  | succ N ih=>
    rw [List.range_succ,List.map_append,Nat.ofDigits_append,ih]
    simp only [List.map_singleton,Nat.ofDigits_singleton,List.length_map,List.length_range,Finset.sum_range_succ]
    rw [Nat.mul_comm (B^N)]
lemma naturalPolynomial_eval_ofDigits (p : Polynomial ℕ) (B N : ℕ) (hN : p.natDegree < N) :
    p.eval B=Nat.ofDigits B ((List.range N).map p.coeff) := by
  rw [Polynomial.eval_eq_sum_range' hN,ofDigits_range_map]
lemma naturalPolynomial_coeff_block (p : Polynomial ℕ) (B : ℕ) (hB : 0 < B)
    (hCoeff : ∀ i,p.coeff i < B) (q : ℕ) :
    p.eval B/B^q%B=p.coeff q := by
  rw [naturalPolynomial_eval_ofDigits p B (p.natDegree+1) (by omega),
    bounded_natural_digits_block B hB _ (by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      exact hCoeff i)]
  by_cases hq : q < p.natDegree+1
  · rw [List.getD_eq_getElem _ _ (by simpa using hq)]
    simp only [List.getElem_map,List.getElem_range]
  · rw [List.getD_eq_default _ _ (by simpa using (by omega : p.natDegree+1 ≤ q))]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
end APSCounting893.Main
end Component_15

section Component_16
set_option autoImplicit false
namespace APSCounting893.Main
lemma naturalPolynomial_coeff_le_eval_one (p : Polynomial ℕ) (q : ℕ) : p.coeff q ≤ p.eval 1 := by
  classical
  by_cases hq : q < p.natDegree+1
  · rw [Polynomial.eval_eq_sum_range]
    simp only [one_pow,mul_one]
    exact Finset.single_le_sum (fun i hi=>Nat.zero_le _) (Finset.mem_range.mpr hq)
  · have hz : p.coeff q=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hz]
    exact Nat.zero_le _
end APSCounting893.Main
end Component_16

section Component_17
set_option autoImplicit false
namespace APSCounting893.Main
lemma naturalLinearFactors_coefficient_bound {N : ℕ} (a : Fin N → ℕ) (A : ℕ) (hA : ∀ i,a i ≤ A) (q : ℕ) :
    (∏ i : Fin N,(Polynomial.X+Polynomial.C (a i))).coeff q ≤ (A+1)^N := by
  apply (naturalPolynomial_coeff_le_eval_one _ q).trans
  rw [Polynomial.eval_prod]
  simp only [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
  have hh:=Finset.prod_le_prod' (s:=Finset.univ) (fun i hi=>Nat.add_le_add_left (hA i) 1)
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Nat.add_comm] using hh
lemma naturalLinearFactors_packing_width_bound (N A : ℕ) :
    (A+1)^N < 2^((N+1)*((A+1).bits.length+1)+1) := by
  have ha : A+1 < 2^(A+1).bits.length :=
    Nat.size_le.mp (by rw [Nat.size_eq_bits_len])
  have hh:=Nat.pow_le_pow_left ha.le N
  rw [←pow_mul] at hh
  have hw : (A+1).bits.length*N < (N+1)*((A+1).bits.length+1)+1 := by nlinarith
  exact hh.trans_lt (Nat.pow_lt_pow_right (by decide) hw)
lemma naturalLinearFactors_coeff_packing {N : ℕ} (a : Fin N → ℕ) (A : ℕ) (hA : ∀ i,a i ≤ A) (q : ℕ) :
    let w:=(N+1)*((A+1).bits.length+1)+1
    (∏ i : Fin N,(2^w+a i))/2^(w*q)%2^w=
      (∏ i : Fin N,(Polynomial.X+Polynomial.C (a i))).coeff q := by
  dsimp only
  let w:=(N+1)*((A+1).bits.length+1)+1
  have hCoeff : ∀ i,(∏ j : Fin N,(Polynomial.X+Polynomial.C (a j))).coeff i < 2^w :=
    fun i=>(naturalLinearFactors_coefficient_bound a A hA i).trans_lt (naturalLinearFactors_packing_width_bound N A)
  have hh:=naturalPolynomial_coeff_block (∏ j : Fin N,(Polynomial.X+Polynomial.C (a j))) (2^w) (by positivity) hCoeff q
  rw [Polynomial.eval_prod] at hh
  simp only [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,←pow_mul] at hh
  exact hh
end APSCounting893.Main
end Component_17

section Component_18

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
end Component_18

section Component_19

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
end Component_19

section Component_20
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
end Component_20

section Component_21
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
end Component_21

section Component_22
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
end Component_22

section Component_23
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
end Component_23

section Component_24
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
end Component_24

section Component_25
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def variableNaturalBitBlock (F : Word → ℕ) (source : Word → Word)
    (width index : Word → ℕ) (x : Word) : ℕ :=
  (F (source x) >>> (width x*index x))%2^width x

def variableNaturalBlockBitMap (source : Word → Word) (width index : Word → ℕ)
    (q : Word × ℕ) : Option (Word × ℕ) :=
  if q.2 < width q.1 then some (source q.1,width q.1*index q.1+q.2) else none
lemma native_variableNaturalBlockBitMap (source : Word → Word) (width index : Word → ℕ)
    (hs : ComputableTidilyInPolyTime source encBits encBits)
    (hw : ComputableTidilyInPolyTime width encBits encNat)
    (hi : ComputableTidilyInPolyTime index encBits encNat) :
    ComputableTidilyInPolyTime (variableNaturalBlockBitMap source width index)
      (encPair encBits encNat) (encOption (encPair encBits encNat)) := by
  have hq:=id' (encIn:=encPair encBits encNat)
  have hW:=hw.comp hq.fst'
  have hI:=hi.comp hq.fst'
  have hPos:=binary_add' (binary_mul' hW hI) hq.snd'
  have hSome:=(optionSome (encPair encBits encNat)).comp ((hs.comp hq.fst').prod hPos)
  exact (ite_decide (binary_lt' hq.snd' hW) hSome (const none)).of_enc_eq (fun _=>rfl)
lemma variableNaturalBitBlock_bit (F : Word → ℕ) (source : Word → Word)
    (width index : Word → ℕ) (x : Word) (q : ℕ) :
    (variableNaturalBitBlock F source width index x).testBit q=
      (variableNaturalBlockBitMap source width index (x,q)).elim false
        (fun v=>(F v.1).testBit v.2) := by
  unfold variableNaturalBitBlock variableNaturalBlockBitMap
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases h : q < width x <;> simp only [h,decide_true,decide_false,
    Bool.true_and,Bool.false_and,if_true,if_false,Option.elim_some,Option.elim_none]
lemma AtCHLevel.variable_natural_bit_block {F : Word → ℕ} {j : ℕ}
    (hF : AtCHLevel j (NaturalBitLanguage F)) (source : Word → Word) (width index : Word → ℕ)
    (hs : ComputableTidilyInPolyTime source encBits encBits)
    (hw : ComputableTidilyInPolyTime width encBits encNat)
    (hi : ComputableTidilyInPolyTime index encBits encNat) :
    AtCHLevel (j+2) (NaturalBitLanguage (variableNaturalBitBlock F source width index)) :=
  hF.natural_bit_map (variableNaturalBlockBitMap source width index)
    (native_variableNaturalBlockBitMap source width index hs hw hi)
    (variableNaturalBitBlock_bit F source width index)
lemma variableNaturalBitBlock_exponential_height (F : Word → ℕ) (source : Word → Word)
    (width index : Word → ℕ) (hw : ComputableTidilyInPolyTime width encBits encNat) :
    ∃ c d : ℕ,∀ x,(variableNaturalBitBlock F source width index x).bits.length ≤ 2^polyBound c d x.length := by
  obtain ⟨c,d,hsize⟩:=hw.polyBounded_length.exists_le
  have hwidth : ∀ x,(width x).bits.length ≤ polyBound c d x.length := by
    simpa only [encNat_apply,encBits_apply,polyBound] using hsize
  refine ⟨c,d,?_⟩
  intro x
  have hh : (variableNaturalBitBlock F source width index x).bits.length ≤ width x := by
    rw [Nat.size_eq_bits_len]
    apply Nat.size_le.mpr
    exact Nat.mod_lt _ (by positivity)
  have hb : width x < 2^polyBound c d x.length :=
    Nat.size_le.mp (by simpa only [Nat.size_eq_bits_len] using hwidth x)
  exact hh.trans hb.le
end APSCounting893.Main
end Component_25

section Component_26
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma native_root_width_exponential_height (width : Word → ℕ)
    (hw : ComputableTidilyInPolyTime width encBits encNat) (F : Word → ℕ)
    (hBound : ∀ z,F z < 2^width (unframe z)) :
    ∃ c d : ℕ,∀ z,(F z).bits.length ≤ 2^polyBound c d (unframe z).length := by
  obtain ⟨c,d,hLen⟩:=hw.polyBounded_length.exists_le
  have hW : ∀ x,(width x).bits.length ≤ polyBound c d x.length := by
    simpa only [encNat_apply,encBits_apply,polyBound] using hLen
  refine ⟨c,d,?_⟩
  intro z
  have hBits : (F z).bits.length ≤ width (unframe z) := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr (hBound z)
  exact hBits.trans (Nat.size_le.mp (by simpa only [Nat.size_eq_bits_len] using hW (unframe z))).le
end APSCounting893.Main
end Component_26

section Component_27
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def linearFactorPackingChild (q : Word × ℕ) : Word:=frame q.1++q.2.bits
lemma native_linearFactorPackingChild :
    ComputableTidilyInPolyTime linearFactorPackingChild (encPair encBits encNat) encBits :=
  bitsAppend ((bitsFrame encBits).comp (fst encBits encNat)) (natBits.comp (snd encBits encNat))
lemma linearFactorPackingInput_child (N A : Word → ℕ) (a : Word × ℕ → ℕ) (x : Word) (i : ℕ) :
    linearFactorPackingInput N A a (linearFactorPackingChild (x,i))=
      2^linearFactorPackingWidth N A x+min (a (x,i)) (A x) := by
  simp only [linearFactorPackingInput,linearFactorPackingChild,boundedLinearFactorPoint,
    unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
lemma uniform_linear_factor_coefficient_access_proof (N A : Word → ℕ) (a : Word × ℕ → ℕ)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hA : ComputableTidilyInPolyTime A encBits encNat)
    (ha : ComputableTidilyInPolyTime a (encPair encBits encNat) encNat)
    (hBound : ∀ x i,i < N x → a (x,i) ≤ A x) :
    ∃ (B : Word → ℕ) (C E : ℕ),
      AtCHLevel 1065 (NaturalBitLanguage B) ∧
      (∀ w,(B w).bits.length ≤ 2^polyBound C E (unframe w).length) ∧
      ∀ w,B w=(∏ i : Fin (N (unframe w)),
        (Polynomial.X+Polynomial.C (a (unframe w,i.val)))).coeff (ofBits (dropFrame w)) := by
  classical
  obtain ⟨c,d,hHeight⟩:=linearFactorPackingInput_height N A a hN hA
  obtain ⟨G,cG,dG,hGBits,hGHeight,hCarry,hProduct⟩:=uniform_implicit_gate_product
    (linearFactorPackingInput N A a) N linearFactorPackingChild 0 c d
    (linearFactorPackingInput_bits N A a hN hA ha) hHeight hN native_linearFactorPackingChild
  let source : Word → Word:=fun w=>false::unframe w
  let width : Word → ℕ:=fun w=>linearFactorPackingWidth N A (unframe w)
  let index : Word → ℕ:=fun w=>ofBits (dropFrame w)
  let B:=variableNaturalBitBlock G source width index
  have hW:=native_linearFactorPackingWidth N A hN hA
  have hSource : ComputableTidilyInPolyTime source encBits encBits:=bitsCons (const false) ComputableTidilyInPolyTime.unframe
  have hWidth : ComputableTidilyInPolyTime width encBits encNat:=hW.comp ComputableTidilyInPolyTime.unframe
  have hIndex : ComputableTidilyInPolyTime index encBits encNat:=bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
  have hBBits : AtCHLevel 1065 (NaturalBitLanguage B):=hGBits.variable_natural_bit_block source width index hSource hWidth hIndex
  have hBitBound : ∀ w,B w < 2^linearFactorPackingWidth N A (unframe w) := by
    intro w
    exact Nat.mod_lt _ (by positivity)
  obtain ⟨C,E,hBHeight⟩:=native_root_width_exponential_height (linearFactorPackingWidth N A) hW B hBitBound
  refine ⟨B,C,E,hBBits,hBHeight,?_⟩
  intro w
  change (G (false::unframe w) >>> (linearFactorPackingWidth N A (unframe w)*ofBits (dropFrame w)))%
    2^linearFactorPackingWidth N A (unframe w)=_
  rw [Nat.shiftRight_eq_div_pow,hProduct]
  simp only [linearFactorPackingInput_child]
  have hPack:=naturalLinearFactors_coeff_packing
    (fun i : Fin (N (unframe w))=>min (a (unframe w,i.val)) (A (unframe w)))
    (A (unframe w)) (fun _=>min_le_right _ _) (ofBits (dropFrame w))
  have hPoly : (∏ i : Fin (N (unframe w)),(Polynomial.X+Polynomial.C (min (a (unframe w,i.val)) (A (unframe w)))))=
      ∏ i : Fin (N (unframe w)),(Polynomial.X+Polynomial.C (a (unframe w,i.val))) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [min_eq_left (hBound _ _ i.isLt)]
  rw [hPoly] at hPack
  exact hPack
end APSCounting893.Main
end Component_27

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution (N A : Word → ℕ) (a : Word × ℕ → ℕ)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hA : ComputableTidilyInPolyTime A encBits encNat)
    (ha : ComputableTidilyInPolyTime a (encPair encBits encNat) encNat)
    (hBound : ∀ x i,i < N x → a (x,i) ≤ A x) :
    ∃ (B : Word → ℕ) (C E : ℕ),
      AtCHLevel 1065 (NaturalBitLanguage B) ∧
      (∀ w,(B w).bits.length ≤ 2^polyBound C E (unframe w).length) ∧
      ∀ w,B w=(∏ i : Fin (N (unframe w)),
        (Polynomial.X+Polynomial.C (a (unframe w,i.val)))).coeff (ofBits (dropFrame w)) := by
  exact uniform_linear_factor_coefficient_access_proof N A a hN hA ha hBound
