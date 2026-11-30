-- Prove2me | solution 1 for APSCounting893.Main.reduced_rational_aps_in_ch
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T09:49:53.66761+00:00
-- url     : https://prove2.me/submissions/ee4b5219-9762-4c05-8b71-4fb4dd64c189

import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_9d.hex_93.Def_APSCounting893_Main_SampledResultant
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_3a.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Frame_Basic
import Definitions.hex_49.hex_b4.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Words
import Mathlib.Algebra.BigOperators.Fin
import Theorems.hex_63.hex_9f.Thm_APSCounting893_Main_bounded_majority_oracle_pp
import Theorems.hex_02.hex_a0.Thm_APSCounting893_Main_native_polynomial_oracle_preimage
import Theorems.hex_d6.hex_c0.Thm_APSCounting893_Main_sampled_grid_correctness
import Theorems.hex_05.hex_7b.Thm_APSCounting893_Main_sampled_trailing_test_in_ch
import Theorems.hex_2b.hex_ad.Thm_APSCounting893_Main_sampling_grid_resource_bound
import Theorems.hex_3e.hex_ff.Thm_APSCounting893_Main_stack_program_polynomial_simulation
import Theorems.hex_43.hex_07.Thm_APSCounting893_Main_uniform_word_block_count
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
lemma correctness_probability_majority (r : ℕ) (P : Word → Prop) (Q : Prop)
    (h : (Set.ncard {w : Word | w.length=r ∧ (P w ↔ Q)} : ℝ)/(2^r : ℝ) ≥ 11/12) :
    (2^r < 2*Set.ncard {w : Word | w.length=r ∧ P w}) ↔ Q := by
  classical
  let U : Set Word := {w | w.length=r}
  let A : Set Word := {w | w.length=r ∧ P w}
  have hU : U.Finite := by
    apply Set.finite_of_ncard_ne_zero
    rw [show U={w : Word | w.length=r} by rfl,words_fixed_length_ncard]
    positivity
  have hAU : A ⊆ U := fun _ hw => hw.1
  have hTotal : Set.ncard U=2^r := words_fixed_length_ncard r
  have hPos : (0 : ℝ) < 2^r := by positivity
  have hBound := (le_div_iff₀ hPos).mp h
  by_cases hQ : Q
  · have hGood : {w : Word | w.length=r ∧ (P w ↔ Q)}=A := by
      ext w
      simp [A,hQ]
    rw [hGood] at hBound
    have hMajor : (2^r : ℝ) < 2*(Set.ncard A : ℝ) := by nlinarith
    have hNat : 2^r < 2*Set.ncard A := by exact_mod_cast hMajor
    exact iff_of_true hNat hQ
  · have hGood : {w : Word | w.length=r ∧ (P w ↔ Q)}=U\A := by
      ext w
      simp only [Set.mem_setOf_eq,Set.mem_diff,U,A,hQ,iff_false]
      tauto
    rw [hGood] at hBound
    have hSplit : Set.ncard (U\A)+Set.ncard A=2^r := by
      rw [Set.ncard_sdiff_add_ncard U A hU (hU.subset hAU),Set.union_eq_left.mpr hAU,hTotal]
    have hSplitReal : (Set.ncard (U\A) : ℝ)+(Set.ncard A : ℝ)=2^r := by
      exact_mod_cast hSplit
    have hNot : ¬ (2^r < 2*Set.ncard A) := by
      intro hn
      have hh : (2^r : ℝ) < 2*(Set.ncard A : ℝ) := by exact_mod_cast hn
      nlinarith
    exact iff_of_false hNot hQ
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
set_option maxHeartbeats 500000
namespace APSCounting893.Main

lemma encodeNat_length_pos (n : ℕ) : 0<(encodeNat n).length := by
  simp [encodeNat]

lemma arithmeticGate_encode_length_pos {n : ℕ} (g : ArithmeticGate n) : 0<g.encode.length := by
  cases g <;> simp [ArithmeticGate.encode,encodeNat]

lemma gates_length_le_flatMap_encode {n : ℕ} (gs : List (ArithmeticGate n)) :
    gs.length≤(gs.flatMap ArithmeticGate.encode).length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have hg:=arithmeticGate_encode_length_pos g
    simp only [List.length_cons,List.flatMap_cons,List.length_append]
    omega

lemma circuit_gates_length_le_encode {n : ℕ} (C : ArithmeticCircuit n) : C.gates.length≤C.encode.length := by
  have hh:=gates_length_le_flatMap_encode C.gates
  simp only [ArithmeticCircuit.encode,encodeList,List.length_append]
  omega

lemma output_count_le_encode {n : ℕ} (C : ArithmeticCircuit n) : C.outputs.length≤C.encode.length := by
  have hh : C.outputs.length≤(C.outputs.flatMap encodeNat).length := by
    induction C.outputs with
    | nil => rfl
    | cons o os ih =>
      have ho:=encodeNat_length_pos o
      simp only [List.length_cons,List.flatMap_cons,List.length_append]
      omega
  simp only [ArithmeticCircuit.encode,encodeList,List.length_append]
  omega

lemma ReducedCircuit.dimension_le_encode (I : ReducedCircuit) : I.n+1≤I.C.encode.length := by
  rw [←I.outputCount]
  exact output_count_le_encode I.C

end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_polyBound_unary (a b : ℕ) : ComputableTidilyInPolyTime
    (polyBound a b) encUnary encUnary := by
  have hi := id' (encIn:=encUnary)
  have hplus := unary_add.comp (hi.prod (const 1))
  have hp := (unary_pow b).comp hplus
  have hh := unary_mul.comp ((const a).prod hp)
  exact hh.of_enc_eq (fun n => rfl)

end APSCounting893.Main
end Component_6

section Component_7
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
end Component_7

section Component_8
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def samplingInputPrefix (x : Word) : ℕ × Word := (decodeNat x).getD (0,[])
def samplingArity (x : Word) : ℕ := min (samplingInputPrefix x).1 x.length
def samplingCount (x : Word) : ℕ := 3*samplingArity x+1
def samplingWidth (x : Word) : ℕ := polyBound 40 2 x.length
def samplingSeedLength (x : Word) : ℕ := polyBound 160 3 x.length

lemma native_sampling_input_prefix :
    ComputableTidilyInPolyTime samplingInputPrefix encBits (encPair encNat encBits) :=
  optionGetDWithInput native_decodeNat (const (0,[]))

lemma native_sampling_arity :
    ComputableTidilyInPolyTime samplingArity encBits encNat := by
  have hN := native_sampling_input_prefix.fst'
  have hLen := unary_to_binary.comp length_bits
  have h := ite_decide (binary_le' hN hLen) hN hLen
  apply h.of_enc_eq
  intro x
  by_cases hn : (samplingInputPrefix x).1 ≤ x.length
  · simp only [samplingArity,Function.comp_apply,hn,if_true,min_eq_left hn]
  · simp only [samplingArity,Function.comp_apply,hn,if_false,min_eq_right (by omega : x.length ≤ (samplingInputPrefix x).1)]

lemma native_sampling_count :
    ComputableTidilyInPolyTime samplingCount encBits encNat :=
  binary_add' (binary_mul' (const 3) native_sampling_arity) (const 1)

lemma native_sampling_count_unary :
    ComputableTidilyInPolyTime samplingCount encBits encUnary := by
  apply binary_to_unary_bounded native_sampling_count
    ((native_polyBound_unary 4 1).comp length_bits)
  intro x
  have h := Nat.min_le_right (samplingInputPrefix x).1 x.length
  simp only [samplingCount,samplingArity,Function.comp_apply,polyBound,pow_one]
  omega

lemma native_sampling_width_unary :
    ComputableTidilyInPolyTime samplingWidth encBits encUnary :=
  (native_polyBound_unary 40 2).comp length_bits

lemma native_sampling_seed_length_unary :
    ComputableTidilyInPolyTime samplingSeedLength encBits encUnary :=
  (native_polyBound_unary 160 3).comp length_bits

lemma sampling_arity_code {n : ℕ} (C : ArithmeticCircuit n) (hn : n ≤ C.encode.length) :
    samplingArity C.encode=n := by
  have hPrefix : (samplingInputPrefix C.encode).1=n := by
    unfold samplingInputPrefix ArithmeticCircuit.encode
    rw [List.append_assoc,decodeNat_code]
    rfl
  simp only [samplingArity,hPrefix,Nat.min_eq_left hn]

lemma sampling_count_code (I : ReducedCircuit) :
    samplingCount I.C.encode=I.n+I.n+(I.n+1) := by
  have h := sampling_arity_code I.C (by
    have hh := I.dimension_le_encode
    omega)
  simp only [samplingCount,h]
  omega

end APSCounting893.Main
end Component_8

section Component_9
set_option autoImplicit false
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

end APSCounting893.Main
end Component_9

section Component_10
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def samplingMagnitude (d : (Word × Word) × ℕ) : ℕ :=
  ofBits ((d.1.2.drop (d.2*samplingWidth d.1.1)).take (samplingWidth d.1.1))+1

lemma drop_clamp_length (w : Word) (d : ℕ) :
    w.drop (min d w.length)=w.drop d := by
  by_cases h : d ≤ w.length
  · rw [min_eq_left h]
  · rw [min_eq_right (by omega),List.drop_length,List.drop_eq_nil_of_le (by omega)]

lemma native_sampling_magnitude :
    ComputableTidilyInPolyTime samplingMagnitude
      (encPair (encPair encBits encBits) encNat) encNat := by
  have hData := fst (encPair encBits encBits) encNat
  have hx := hData.fst'
  have hw := hData.snd'
  have hi := snd (encPair encBits encBits) encNat
  have hk := native_sampling_width_unary.comp hx
  have hOffset := binary_mul' hi (unary_to_binary.comp hk)
  have hWordLen := unary_to_binary.comp (length_bits.comp hw)
  have hClampRaw := ite_decide (binary_le' hOffset hWordLen) hOffset hWordLen
  have hClamp : ComputableTidilyInPolyTime
      (fun d : (Word × Word) × ℕ =>
        min (d.2*samplingWidth d.1.1) d.1.2.length)
      (encPair (encPair encBits encBits) encNat) encNat := by
    apply hClampRaw.of_enc_eq
    intro d
    by_cases h : d.2*samplingWidth d.1.1 ≤ d.1.2.length
    · simp only [Function.comp_apply,h,if_true,min_eq_left h]
    · simp only [Function.comp_apply,h,if_false,min_eq_right (by omega : d.1.2.length ≤ d.2*samplingWidth d.1.1)]
  have hUnary := binary_to_unary_bounded hClamp (length_bits.comp hw)
    (fun d => Nat.min_le_right _ _)
  have hDrop := bitsDropWithInput hw hUnary
  have hChunk := bitsTakeWithInput hDrop hk
  have hResult := binary_add' (bitsToNat.comp hChunk) (const 1)
  apply hResult.of_enc_eq
  intro d
  simp only [samplingMagnitude,Function.comp_apply,drop_clamp_length]

end APSCounting893.Main
end Component_10

section Component_11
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
end Component_11

section Component_12
set_option autoImplicit false
namespace APSCounting893.Main
lemma unframe_pairWord (x y : Word) : Turing.MultiTapeTM.unframe (pairWord x y)=x :=
  Turing.MultiTapeTM.unframe_frame_append x y
lemma dropFrame_pairWord (x y : Word) : Turing.MultiTapeTM.dropFrame (pairWord x y)=y :=
  Turing.MultiTapeTM.dropFrame_frame_append x y
end APSCounting893.Main
end Component_12

section Component_13
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def sampledWordFromSeed (d : Word × Word) : Word :=
  d.1 ++ encodeList (fun i : ℕ => false::encodeNat (samplingMagnitude (d,i)))
    (List.range (samplingCount d.1))

def samplingOracleWord (z : Word) : Word :=
  sampledWordFromSeed (unframe z,dropFrame z)

lemma native_sampled_word_from_seed :
    ComputableTidilyInPolyTime sampledWordFromSeed (encPair encBits encBits) encBits := by
  have hx := fst encBits encBits
  have hRange := native_bounded_sum_range.comp (native_sampling_count_unary.comp hx)
  have hTerm : ComputableTidilyInPolyTime
      (fun d : (Word × Word) × ℕ => false::encodeNat (samplingMagnitude d))
      (encPair (encPair encBits encBits) encNat) encBits :=
    bitsCons (const false) (native_encodeNat.comp native_sampling_magnitude)
  have hWords := mapWithInput
    (f:=fun d i => false::encodeNat (samplingMagnitude (d,i))) hRange hTerm
  have hSerialized := (native_encodeList encBits id (id' (encIn:=encBits))).comp hWords
  have hResult := bitsAppend hx hSerialized
  apply hResult.of_enc_eq
  intro d
  simp only [sampledWordFromSeed,Function.comp_apply,encodeList,List.length_map,
    List.flatMap_map,Function.comp_def,id_eq]

lemma native_sampling_oracle_word :
    ComputableTidilyInPolyTime samplingOracleWord encBits encBits :=
  native_sampled_word_from_seed.comp
    (ComputableTidilyInPolyTime.unframe.prod ComputableTidilyInPolyTime.dropFrame)

lemma sampling_oracle_word_pair (x w : Word) :
    samplingOracleWord (pairWord x w)=sampledWordFromSeed (x,w) := by
  simp only [samplingOracleWord,unframe_pairWord,dropFrame_pairWord]

lemma list_of_fn_nat_values {α : Type} (n : ℕ) (v : ℕ → α) :
    List.ofFn (fun i : Fin n => v i.val)=(List.range n).map v := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

lemma sampled_word_from_seed_code (I : ReducedCircuit) (w : Word) :
    sampledWordFromSeed (I.C.encode,w) =
      encodeSample I (fun i =>
        ((ofBits ((w.drop (i.val*samplingWidth I.C.encode)).take
          (samplingWidth I.C.encode))+1 : ℕ) : ℤ)) := by
  have hCount := sampling_count_code I
  simp only [sampledWordFromSeed,encodeSample,hCount,samplingMagnitude]
  rw [list_of_fn_nat_values (I.n+I.n+(I.n+1))
    (fun j : ℕ => ((ofBits ((w.drop (j*samplingWidth I.C.encode)).take
      (samplingWidth I.C.encode))+1 : ℕ) : ℤ))]
  have hEncode (t : ℕ) : encodeInt (t : ℤ)=false::encodeNat t := by
    have hn : ¬ (t : ℤ) < 0 := by omega
    simp only [encodeInt,hn,decide_false,Int.natAbs_natCast]
  simp only [encodeList,List.length_map,List.flatMap_map,Function.comp_def,hEncode]

end APSCounting893.Main
end Component_13

section Component_14
set_option autoImplicit false
namespace APSCounting893.Main
lemma prefix_word_count (r s : ℕ) (P : Word → Prop) :
    Set.ncard {w : Word | w.length=r+s ∧ P (w.take r)}=
      Set.ncard {u : Word | u.length=r ∧ P u}*2^s := by
  classical
  let S : Set Word:={u | u.length=r ∧ P u}
  let U : Set Word:={v | v.length=s}
  let append : Word × Word → Word:=fun p=>p.1++p.2
  have hTake (p : Word × Word) (hp : p∈S ×ˢ U) : (append p).take r=p.1:=by
    have hh : (p.1++p.2).take p.1.length=p.1:=List.take_left
    simpa only [hp.1.1] using hh
  have hDrop (p : Word × Word) (hp : p∈S ×ˢ U) : (append p).drop r=p.2:=by
    have hh : (p.1++p.2).drop p.1.length=p.2:=List.drop_left
    simpa only [hp.1.1] using hh
  have hInj : Set.InjOn append (S ×ˢ U):=by
    intro p hp q hq he
    apply Prod.ext
    · have ht:=congrArg (List.take r) he
      rw [hTake p hp,hTake q hq] at ht
      exact ht
    · have ht:=congrArg (List.drop r) he
      rw [hDrop p hp,hDrop q hq] at ht
      exact ht
  have hImage : {w : Word | w.length=r+s ∧ P (w.take r)}=append '' (S ×ˢ U):=by
    ext w
    constructor
    · rintro ⟨hLen,hP⟩
      refine ⟨(w.take r,w.drop r),⟨⟨?_,hP⟩,?_⟩,List.take_append_drop r w⟩
      · simp only [List.length_take,hLen]
        omega
      · change (w.drop r).length=s
        simp only [List.length_drop,hLen]
        omega
    · rintro ⟨p,hp,rfl⟩
      refine ⟨?_,?_⟩
      · have hSecond : p.2.length=s:=hp.2
        simp only [append,List.length_append,hp.1.1,hSecond]
      · rw [hTake p hp]
        exact hp.1.2
  rw [hImage,hInj.ncard_image,Set.ncard_prod]
  exact congrArg (fun n=>Set.ncard S*n) (words_fixed_length_ncard s)
lemma prefix_word_majority_iff (r R : ℕ) (P : Word → Prop) (h : r ≤ R) :
    (2^R < 2*Set.ncard {w : Word | w.length=R ∧ P (w.take r)}) ↔
      2^r < 2*Set.ncard {u : Word | u.length=r ∧ P u} := by
  have hR : R=r+(R-r):=by omega
  rw [hR,prefix_word_count,pow_add]
  rw [show 2*(Set.ncard {u : Word | u.length=r ∧ P u}*2^(R-r))=
    (2*Set.ncard {u : Word | u.length=r ∧ P u})*2^(R-r) by ring]
  exact Nat.mul_lt_mul_right (by positivity)
end APSCounting893.Main
end Component_14

section Component_15
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
lemma sampling_seed_resource_bound (I : ReducedCircuit) :
    (I.n+I.n+(I.n+1))*samplingWidth I.C.encode ≤ samplingSeedLength I.C.encode := by
  have hn := I.dimension_le_encode
  dsimp only [samplingWidth,samplingSeedLength,polyBound]
  have hs : I.n+I.n+(I.n+1) ≤ 4*(I.C.encode.length+1) := by omega
  calc
    _ ≤ (4*(I.C.encode.length+1))*(40*(I.C.encode.length+1)^2) :=
      Nat.mul_le_mul_right _ hs
    _ = _ := by ring

lemma sampling_block_take_prefix (w : Word) (s k i : ℕ) (hi : i < s) :
    ((w.take (s*k)).drop (i*k)).take k=(w.drop (i*k)).take k := by
  rw [List.drop_take,List.take_take]
  have h : k ≤ s*k-i*k := by
    have hh := Nat.mul_le_mul_right k (show i+1 ≤ s by omega)
    simp only [Nat.add_mul,one_mul] at hh
    omega
  rw [Nat.min_eq_left h]

lemma sampled_word_seed_prefix (x w : Word) :
    sampledWordFromSeed (x,w.take (samplingCount x*samplingWidth x))=
      sampledWordFromSeed (x,w) := by
  simp only [sampledWordFromSeed,encodeList]
  apply congrArg (fun t => x++(encodeNat (List.range (samplingCount x)).length++t))
  apply List.flatMap_congr
  intro i hi
  have hi' : i < samplingCount x := List.mem_range.mp hi
  dsimp only [samplingMagnitude]
  rw [sampling_block_take_prefix w _ _ i hi']
end APSCounting893.Main
end Component_15

section Component_16
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma reduced_sampling_majority (L : Language)
    (hL : ∀ (I : ReducedCircuit) (theta : SampleTuple I),
      L (encodeSample I theta) ↔ MvPolynomial.eval (fun _ => (0 : ℚ))
        (nestedTrailing [0,1,2] (rationalSampledResultant I theta))=0)
    (I : ReducedCircuit) :
    (2^samplingSeedLength I.C.encode <
      2*Set.ncard {w : Word | w.length=samplingSeedLength I.C.encode ∧
        L (sampledWordFromSeed (I.C.encode,w))}) ↔ hasAPS I.rawMap.F := by
  classical
  let k := samplingWidth I.C.encode
  let s := I.n+I.n+(I.n+1)
  let P : Word → Prop := fun w => L (sampledWordFromSeed (I.C.encode,w))
  have hGrid : 48*sourceDStar I.n I.rawMap.d ≤ 2^k := by
    obtain ⟨j,hj,hSize,hjBound⟩ := sampling_grid_resource_bound I
    apply hSize.le.trans
    rw [hj]
    exact Nat.pow_le_pow_right (by decide) hjBound
  have hProb := sampled_grid_correctness I (2^k) (Nat.two_pow_pos k) hGrid
  have hSample (w : Word) : P w ↔
      L (encodeSample I (fun i => ((ofBits ((w.drop (i.val*k)).take k)+1 : ℕ) : ℤ))) := by
    rw [show P w=L (sampledWordFromSeed (I.C.encode,w)) from rfl,
      sampled_word_from_seed_code]
  let Good : (Fin s → ℕ) → Prop := fun theta =>
    L (encodeSample I (fun i => ((theta i+1 : ℕ) : ℤ))) ↔ hasAPS I.rawMap.F
  have hCount := uniform_word_block_count s k Good
  have hGridGood :
      {theta : Fin s → Fin (2^k) | Good (fun i => (theta i).val)}=
      {theta : Fin s → Fin (2^k) |
        MvPolynomial.eval (fun _ : Fin 4 => (0 : ℚ))
          (nestedTrailing [0,1,2] (rationalSampledResultant I
            (fun i => ((theta i).val : ℤ)+1)))=0 ↔ hasAPS I.rawMap.F} := by
    ext theta
    simp only [Set.mem_setOf_eq,Good,hL,Nat.cast_add,Nat.cast_one]
  have hWordGood :
      {w : Word | w.length=s*k ∧ Good (fun i => ofBits ((w.drop (i.val*k)).take k))}=
      {w : Word | w.length=s*k ∧ (P w ↔ hasAPS I.rawMap.F)} := by
    ext w
    simp only [Set.mem_setOf_eq,Good,hSample]
  rw [hWordGood,hGridGood] at hCount
  have hCard : Fintype.card (Fin s → Fin (2^k))=2^(s*k) := by
    simp only [Fintype.card_fun,Fintype.card_fin,←pow_mul]
    rw [Nat.mul_comm]
  have hWordProb :
      (Set.ncard {w : Word | w.length=s*k ∧ (P w ↔ hasAPS I.rawMap.F)} : ℝ)/
        (2^(s*k) : ℝ) ≥ 11/12 := by
    rw [hCount]
    simpa only [s,hCard,Nat.cast_pow,Nat.cast_ofNat] using hProb
  have hShort := correctness_probability_majority (s*k) P (hasAPS I.rawMap.F) hWordProb
  have hPrefix (w : Word) : P (w.take (s*k))=P w := by
    dsimp only [P]
    rw [show s=samplingCount I.C.encode from (sampling_count_code I).symm]
    rw [sampled_word_seed_prefix]
  have hPad := prefix_word_majority_iff (s*k) (samplingSeedLength I.C.encode) P
    (sampling_seed_resource_bound I)
  simp only [hPrefix] at hPad
  exact hPad.trans hShort
end APSCounting893.Main
end Component_16

section Component_17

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
end Component_17

section Component_18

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
end Component_18

section Component_19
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
end Component_19

section Component_20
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
end Component_20

section Component_21
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma reduced_rational_aps_in_ch_proof :
    ∃ L : Language, InCountingHierarchy L ∧
      ∀ I : ReducedCircuit, L I.C.encode ↔ hasAPS I.rawMap.F := by
  obtain ⟨A,⟨j,hA⟩,hOracle⟩ := sampled_trailing_test_in_ch
  let query : Word → Word := fun z => false::false::samplingOracleWord z
  have hQuery : ComputableTidilyInPolyTime query encBits encBits :=
    bitsCons (const false) (bitsCons (const false) native_sampling_oracle_word)
  have hCH := hA.native_tagged_majority query hQuery.computableInPolyTime 160 3
  refine ⟨_,⟨j+3,hCH⟩,?_⟩
  intro I
  have hEq (w : Word) :
      taggedOracle A (query (pairWord I.C.encode w)) ↔
        A (sampledWordFromSeed (I.C.encode,w)) := by
    simp only [query,taggedOracle,sampling_oracle_word_pair]
  simpa only [hEq,samplingSeedLength] using reduced_sampling_majority A hOracle I
end APSCounting893.Main
end Component_21

open APSCounting893.Main
theorem solution :
    ∃ L : Language, InCountingHierarchy L ∧
      ∀ I : ReducedCircuit, L I.C.encode ↔ hasAPS I.rawMap.F := by
  exact reduced_rational_aps_in_ch_proof
