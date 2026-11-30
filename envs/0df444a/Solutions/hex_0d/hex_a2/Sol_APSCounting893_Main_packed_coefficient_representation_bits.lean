-- Prove2me | solution 1 for APSCounting893.Main.packed_coefficient_representation_bits
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T06:08:52.117733+00:00
-- url     : https://prove2.me/submissions/57eba855-04b8-497d-8f63-58d992503efe

import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_d0.hex_fd.Def_APSCounting893_Main_ExtendedCRTQueryEncoding
import Definitions.hex_12.hex_08.Def_APSCounting893_Main_ModularJacobianComputation
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_11.hex_03.Def_APSCounting893_Main_PackedCoefficientRepresentations
import Definitions.hex_9d.hex_93.Def_APSCounting893_Main_SampledResultant
import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_32.hex_31.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Fold
import Definitions.hex_5b.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Iteration
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_3a.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Frame_Basic
import Definitions.hex_49.hex_b4.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Words
import Mathlib.Data.Nat.Digits.Defs
import Theorems.hex_63.hex_9f.Thm_APSCounting893_Main_bounded_majority_oracle_pp
import Theorems.hex_9e.hex_89.Thm_APSCounting893_Main_bounded_quantification_oracle_pp
import Theorems.hex_02.hex_a0.Thm_APSCounting893_Main_native_polynomial_oracle_preimage
import Theorems.hex_5e.hex_1e.Thm_APSCounting893_Main_sampled_resultant_degree_bound
import Theorems.hex_ed.hex_b4.Thm_APSCounting893_Main_sampled_resultant_rational_model
import Theorems.hex_3e.hex_ff.Thm_APSCounting893_Main_stack_program_polynomial_simulation
import Theorems.hex_48.hex_92.Thm_APSCounting893_Main_uniform_long_integer_comparison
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
end Component_3

section Component_4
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
end Component_4

section Component_5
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
end Component_5

section Component_6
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
end Component_6

section Component_7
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
end Component_7

section Component_8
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
end Component_8

section Component_9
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
end Component_9

section Component_10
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
end Component_10

section Component_11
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
end Component_11

section Component_12
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def coefficientQueryPrefix (w : Word) : ℕ × Word:=(decodeNat w).getD (0,[])
def coefficientQueryHead (w : Word) : Word:=
  (coefficientQueryPrefix w).2.take (min (coefficientQueryPrefix w).1 w.length)
def coefficientQueryTail (w : Word) : Word:=
  (coefficientQueryPrefix w).2.drop (min (coefficientQueryPrefix w).1 w.length)
lemma native_coefficient_query_prefix :
    ComputableTidilyInPolyTime coefficientQueryPrefix encBits (encPair encNat encBits):=
  optionGetDWithInput native_decodeNat (const (0,[]))
lemma native_coefficient_query_head_tail :
    ComputableTidilyInPolyTime coefficientQueryHead encBits encBits ∧
    ComputableTidilyInPolyTime coefficientQueryTail encBits encBits := by
  have hP:=native_coefficient_query_prefix
  have hLen:=unary_to_binary.comp length_bits
  have hClampRaw:=ite_decide (binary_le' hP.fst' hLen) hP.fst' hLen
  have hClamp : ComputableTidilyInPolyTime
      (fun w : Word=>min (coefficientQueryPrefix w).1 w.length) encBits encNat:=by
    apply hClampRaw.of_enc_eq
    intro w
    by_cases h : (coefficientQueryPrefix w).1 ≤ w.length
    · simp only [Function.comp_apply,h,ite_true,min_eq_left h]
    · simp only [Function.comp_apply,h,ite_false,min_eq_right (by omega : w.length ≤ (coefficientQueryPrefix w).1)]
  have hUnary:=binary_to_unary_bounded hClamp length_bits (fun w=>Nat.min_le_right _ _)
  exact ⟨bitsTakeWithInput hP.snd' hUnary,bitsDropWithInput hP.snd' hUnary⟩
lemma coefficient_query_head_tail_code (x : Word) (e : Fin 4 →₀ ℕ) (p : CoefficientPart) (q : ℕ) :
    coefficientQueryHead (coefficientQuery x e p q)=x ∧
    coefficientQueryTail (coefficientQuery x e p q)=
      encodeList encodeNat (List.ofFn (fun i=>e i))++p.encode++encodeNat q := by
  have hPrefix : coefficientQueryPrefix (coefficientQuery x e p q)=
      (x.length,x++encodeList encodeNat (List.ofFn (fun i=>e i))++p.encode++encodeNat q):=by
    simp only [coefficientQueryPrefix,coefficientQuery,List.append_assoc,decodeNat_code,Option.getD_some]
  have hLength : x.length ≤ (coefficientQuery x e p q).length:=by
    simp only [coefficientQuery,List.length_append]
    omega
  simp only [coefficientQueryHead,coefficientQueryTail,hPrefix,min_eq_left hLength,List.append_assoc,
    List.take_left,List.drop_left,true_and]
def coefficientQueryExponentData (w : Word) : List ℕ × Word:=
  (decoderList decodeNat (coefficientQueryTail w)).getD ([],[])
lemma native_coefficient_query_exponent_data :
    ComputableTidilyInPolyTime coefficientQueryExponentData encBits (encPair (encList encNat) encBits):=
  optionGetDWithInput
    ((native_decoderList encNat decodeNat native_decodeNat).comp native_coefficient_query_head_tail.2)
    (const ([],[]))
lemma coefficient_query_exponent_data_code (x : Word) (e : Fin 4 →₀ ℕ) (p : CoefficientPart) (q : ℕ) :
    coefficientQueryExponentData (coefficientQuery x e p q)=
      (List.ofFn (fun i=>e i),p.encode++encodeNat q) := by
  have hParsed:=decoderList_mapped_code decodeNat encodeNat id (List.ofFn (fun i=>e i))
    (fun a _ rest=>decodeNat_code a rest) (fun a _=>by simp [encodeNat]) (p.encode++encodeNat q)
  unfold coefficientQueryExponentData
  rw [(coefficient_query_head_tail_code x e p q).2]
  simpa only [List.append_assoc,List.map_id,Option.getD_some] using congrArg
    (fun o : Option (List ℕ × Word)=>o.getD ([],[])) hParsed
end APSCounting893.Main
end Component_12

section Component_13
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def coefficientQueryPartTag (w : Word) : ℕ:=
  let t:=(coefficientQueryExponentData w).2
  if t.headD false then 2 else if t.tail.headD false then 1 else 0
def coefficientQueryBitTail (w : Word) : Word:=
  let t:=(coefficientQueryExponentData w).2
  if t.headD false then t.tail else t.tail.tail
def coefficientQueryBitPosition (w : Word) : ℕ:=
  ((decodeNat (coefficientQueryBitTail w)).getD (0,[])).1
def coefficientQueryPartWord (tag : ℕ) : Word:=
  if tag=0 then [false,false] else if tag=1 then [false,true] else [true]
lemma native_coefficient_query_part_word :
    ComputableTidilyInPolyTime coefficientQueryPartWord encNat encBits:=
  ite_decide (decide_eq' (id' (encIn:=encNat)) (const 0)) (const [false,false])
    (ite_decide (decide_eq' (id' (encIn:=encNat)) (const 1)) (const [false,true]) (const [true]))
lemma native_coefficient_query_part_tag :
    ComputableTidilyInPolyTime coefficientQueryPartTag encBits encNat := by
  have ht:=native_coefficient_query_exponent_data.snd'
  have hHead:=headD (encA:=encBool) (encL:=encBits) false
  exact (hHead.comp ht).cond (const 2) ((hHead.comp (bitsTail.comp ht)).cond (const 1) (const 0))
lemma native_coefficient_query_bit_tail :
    ComputableTidilyInPolyTime coefficientQueryBitTail encBits encBits := by
  have ht:=native_coefficient_query_exponent_data.snd'
  exact ((headD (encA:=encBool) (encL:=encBits) false).comp ht).cond
    (bitsTail.comp ht) (bitsTail.comp (bitsTail.comp ht))
lemma native_coefficient_query_bit_position :
    ComputableTidilyInPolyTime coefficientQueryBitPosition encBits encNat:=
  (optionGetDWithInput (native_decodeNat.comp native_coefficient_query_bit_tail) (const (0,[]))).fst'
lemma coefficient_query_parts_code (x : Word) (e : Fin 4 →₀ ℕ) (p : CoefficientPart) (q : ℕ) :
    coefficientQueryPartTag (coefficientQuery x e p q)=
      (match p with | .sign=>0 | .numerator=>1 | .denominator=>2) ∧
    coefficientQueryBitPosition (coefficientQuery x e p q)=q ∧
    coefficientQueryPartWord (coefficientQueryPartTag (coefficientQuery x e p q))=p.encode := by
  have hd : decodeNat (encodeNat q)=some (q,[]):=by simpa using decodeNat_code q []
  cases p <;> simp [coefficientQueryPartTag,coefficientQueryBitPosition,coefficientQueryBitTail,
    coefficient_query_exponent_data_code,CoefficientPart.encode,coefficientQueryPartWord,hd]
lemma coefficient_query_part_tag_le (w : Word) : coefficientQueryPartTag w ≤ 2:=by
  unfold coefficientQueryPartTag
  dsimp only
  split_ifs <;> omega

def coefficientQueryCanonicalCode (w : Word) : Word:=
  encodeNat (coefficientQueryHead w).length++coefficientQueryHead w++
    encodeList encodeNat (coefficientQueryExponentData w).1++
    coefficientQueryPartWord (coefficientQueryPartTag w)++encodeNat (coefficientQueryBitPosition w)
def coefficientQueryCanonicalValid (w : Word) : Bool:=
  decide ((coefficientQueryExponentData w).1.length=4) && decide (w=coefficientQueryCanonicalCode w)
lemma native_coefficient_query_canonical_code :
    ComputableTidilyInPolyTime coefficientQueryCanonicalCode encBits encBits := by
  have hh:=native_coefficient_query_head_tail.1
  have hHeadLength:=unary_to_binary.comp (length_bits.comp hh)
  have hFirst:=bitsAppend (native_encodeNat.comp hHeadLength) hh
  have hExponents:=(native_encodeList encNat encodeNat native_encodeNat).comp native_coefficient_query_exponent_data.fst'
  exact bitsAppend (bitsAppend (bitsAppend hFirst hExponents)
    (native_coefficient_query_part_word.comp native_coefficient_query_part_tag))
    (native_encodeNat.comp native_coefficient_query_bit_position)
lemma native_coefficient_query_canonical_valid :
    ComputableTidilyInPolyTime coefficientQueryCanonicalValid encBits encBool:=
  bool_and' (decide_eq' (unary_to_binary.comp ((length_list encNat).comp native_coefficient_query_exponent_data.fst'))
    (const 4)) (decide_eq' (id' (encIn:=encBits)) native_coefficient_query_canonical_code)
lemma coefficient_query_canonical_valid_code (x : Word) (e : Fin 4 →₀ ℕ) (p : CoefficientPart) (q : ℕ) :
    coefficientQueryCanonicalValid (coefficientQuery x e p q)=true := by
  obtain ⟨hTag,hPosition,hPart⟩:=coefficient_query_parts_code x e p q
  simp only [coefficientQueryCanonicalValid,coefficient_query_exponent_data_code,List.length_ofFn,
    decide_true,Bool.true_and,decide_eq_true_eq,coefficientQueryCanonicalCode,
    (coefficient_query_head_tail_code x e p q).1,hPart,hPosition]
  rfl
end APSCounting893.Main
end Component_13

section Component_14
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma four_coordinate_list_reconstruct (ds : List ℕ) (hLength : ds.length=4) :
    List.ofFn (fun i : Fin 4=>ds.getD i.val 0)=ds := by
  apply List.ext_getElem
  · simp only [List.length_ofFn,hLength]
  · intro i hi hj
    simpa only [List.getElem_ofFn] using List.getD_eq_getElem ds 0 hj
noncomputable def coefficientQueryParsedExponent (w : Word) : Fin 4 →₀ ℕ:=
  Finsupp.equivFunOnFinite.symm (fun i=>(coefficientQueryExponentData w).1.getD i.val 0)
def coefficientQueryParsedPart (w : Word) : CoefficientPart:=
  if coefficientQueryPartTag w=0 then .sign else
    if coefficientQueryPartTag w=1 then .numerator else .denominator
lemma coefficient_query_parsed_part_word (w : Word) :
    coefficientQueryPartWord (coefficientQueryPartTag w)=(coefficientQueryParsedPart w).encode := by
  unfold coefficientQueryPartWord coefficientQueryParsedPart
  split_ifs <;> rfl
lemma coefficient_query_canonical_valid_iff (w : Word) :
    coefficientQueryCanonicalValid w=true ↔
      ∃ (x : Word) (e : Fin 4 →₀ ℕ) (p : CoefficientPart) (q : ℕ),w=coefficientQuery x e p q := by
  constructor
  · intro hValid
    have hh : (coefficientQueryExponentData w).1.length=4 ∧ w=coefficientQueryCanonicalCode w:=by
      simpa only [coefficientQueryCanonicalValid,Bool.and_eq_true,decide_eq_true_eq] using hValid
    refine ⟨coefficientQueryHead w,coefficientQueryParsedExponent w,
      coefficientQueryParsedPart w,coefficientQueryBitPosition w,?_⟩
    conv_lhs => rw [hh.2]
    unfold coefficientQueryCanonicalCode coefficientQuery
    have hList : List.ofFn (fun i=>coefficientQueryParsedExponent w i)=(coefficientQueryExponentData w).1:=by
      exact four_coordinate_list_reconstruct _ hh.1
    rw [hList,coefficient_query_parsed_part_word]
  · rintro ⟨x,e,p,q,rfl⟩
    exact coefficient_query_canonical_valid_code x e p q
end APSCounting893.Main
end Component_14

section Component_15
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
end Component_15

section Component_16
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace APSCounting893.Main

lemma encodeNat_length_pos (n : ℕ) : 0 < (encodeNat n).length := by
  simp [encodeNat]

lemma arithmeticGate_encode_length_pos {n : ℕ} (g : ArithmeticGate n) : 0 < g.encode.length := by
  cases g <;> simp [ArithmeticGate.encode,encodeNat]

lemma gates_length_le_flatMap_encode {n : ℕ} (gs : List (ArithmeticGate n)) :
    gs.length ≤ (gs.flatMap ArithmeticGate.encode).length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have hg:=arithmeticGate_encode_length_pos g
    simp only [List.length_cons,List.flatMap_cons,List.length_append]
    omega

lemma circuit_gates_length_le_encode {n : ℕ} (C : ArithmeticCircuit n) : C.gates.length ≤ C.encode.length := by
  have hh:=gates_length_le_flatMap_encode C.gates
  simp only [ArithmeticCircuit.encode,encodeList,List.length_append]
  omega

lemma output_count_le_encode {n : ℕ} (C : ArithmeticCircuit n) : C.outputs.length ≤ C.encode.length := by
  have hh : C.outputs.length ≤ (C.outputs.flatMap encodeNat).length := by
    induction C.outputs with
    | nil => rfl
    | cons o os ih =>
      have ho:=encodeNat_length_pos o
      simp only [List.length_cons,List.flatMap_cons,List.length_append]
      omega
  simp only [ArithmeticCircuit.encode,encodeList,List.length_append]
  omega

lemma ReducedCircuit.dimension_le_encode (I : ReducedCircuit) : I.n+1 ≤ I.C.encode.length := by
  rw [←I.outputCount]
  exact output_count_le_encode I.C

end APSCounting893.Main
end Component_16

section Component_17
set_option autoImplicit false
namespace APSCounting893.Main
lemma integer_list_count_le_encoding (xs : List ℤ) : xs.length ≤ (encodeList encodeInt xs).length := by
  have hh : xs.length ≤ (xs.flatMap encodeInt).length:=by
    induction xs with
    | nil=>rfl
    | cons z zs ih=>
      have hz : 0 < (encodeInt z).length:=by simp [encodeInt]
      simp only [List.length_cons,List.flatMap_cons,List.length_append]
      omega
  simp only [encodeList,List.length_append]
  omega
lemma sampled_input_dimension_length (I : ReducedCircuit) (theta : SampleTuple I) :
    I.n+(I.n+1)+1 ≤ (encodeSample I theta).length := by
  have hC:=I.dimension_le_encode
  have hTheta:=integer_list_count_le_encoding (List.ofFn theta)
  simp only [List.length_ofFn] at hTheta
  simp only [encodeSample,List.length_append]
  omega
end APSCounting893.Main
end Component_17

section Component_18
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_sampled_resultant_coefficient_radix :
    ComputableTidilyInPolyTime sampledResultantCoefficientRadix encBits encNat:=
  binary_add' (binary_two_pow.comp ((native_polyBound_unary 32 2).comp length_bits)) (const 1)
lemma sampled_resultant_coefficient_radix_positive (x : Word) : 0 < sampledResultantCoefficientRadix x:=by
  exact Nat.zero_lt_succ _
lemma sampled_resultant_coefficient_radix_bound (I : ReducedCircuit) (theta : SampleTuple I)
    (e : Fin 4 →₀ ℕ) (he : e∈(rationalSampledResultant I theta).support) (i : Fin 4) :
    e i < sampledResultantCoefficientRadix (encodeSample I theta) := by
  classical
  have hMap:=(sampled_resultant_rational_model I theta).1
  have hCoeff : (sampledResultant I theta).coeff e≠0:=by
    rw [←hMap,MvPolynomial.coeff_map]
    exact (map_ne_zero_iff (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective).2
      (MvPolynomial.mem_support_iff.mp he)
  have hSupport:=MvPolynomial.mem_support_iff.mpr hCoeff
  have hCoordinate : e i ≤ (sampledResultant I theta).totalDegree:=
    (MvPolynomial.le_degreeOf_of_mem_support i hSupport).trans (MvPolynomial.degreeOf_le_totalDegree _ i)
  obtain ⟨hDegree,hBound⟩:=sampled_resultant_degree_bound I theta
  have hLength : I.C.encode.length ≤ (encodeSample I theta).length:=by
    simp only [encodeSample,List.length_append]
    omega
  have hClock : polyBound 32 2 I.C.encode.length ≤ polyBound 32 2 (encodeSample I theta).length:=by
    unfold polyBound
    exact Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left (Nat.add_le_add_right hLength 1) 2)
  exact Nat.lt_succ_of_le ((hCoordinate.trans (hDegree.trans hBound)).trans
    (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hClock))
end APSCounting893.Main
end Component_18

section Component_19
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma naturalDigitStep_size (B acc v : ℕ) :
    (v+B*acc).bits.length ≤ acc.bits.length+B.bits.length+v.bits.length+1 := by
  have hA:=Nat.size_add_le v (B*acc)
  have hM:=Nat.size_mul_le B acc
  simp only [Nat.size_eq_bits_len]
  omega
lemma native_naturalOfDigits : ComputableTidilyInPolyTime
    (fun q : ℕ × List ℕ=>Nat.ofDigits q.1 q.2)
    (encPair encNat (encList encNat)) encNat := by
  let encI:=encPair encNat (encList encNat)
  have hlist:=(listReverse encNat).comp (snd encNat (encList encNat))
  have hi:=fst (encPair encI encNat) encNat
  have hv:=snd (encPair encI encNat) encNat
  have hstep:=binary_add' hv (binary_mul' hi.fst'.fst' hi.snd')
  have hfold : ComputableTidilyInPolyTime
      (fun q : ℕ × List ℕ=>q.2.reverse.foldl (fun acc v=>v+q.1*acc) 0) encI encNat := by
    apply foldlWithInput_of_bounded_growth
      (growth:=fun q : ℕ × List ℕ=>q.1.bits.length+(encList encNat q.2).length+1)
      (const 0) ⟨hlist,hstep,inferInstance,inferInstance⟩
    refine ⟨PolyBounded.of_forall_le 1 1 ?_,?_⟩
    · intro q
      simp only [encI,length_encPair,encNat_apply,pow_one,mul_one]
      omega
    · intro q acc v hv
      have hm:v ∈ q.2 := by simpa only [Function.comp_apply,List.mem_reverse] using hv
      have hb:=length_le_encList_of_mem encNat hm
      have hh:=naturalDigitStep_size q.1 acc v
      simp only [encNat_apply] at hb ⊢
      omega
  apply hfold.of_enc_eq
  intro q
  rw [Nat.ofDigits_eq_foldr,List.foldl_reverse]
  simp only [Nat.cast_id]
end APSCounting893.Main
end Component_19

section Component_20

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
end Component_20

section Component_21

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
end Component_21

section Component_22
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
end Component_22

section Component_23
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
end Component_23

section Component_24
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_graph_encodeNat : ComputableTidilyInPolyTime encodeNat encNat encBits := by
  have hbits := natBits
  have hprefix := (bitsReplicate true).comp (length_bits.comp hbits)
  have hh := bitsAppend hprefix (bitsAppend (const [false]) hbits)
  apply hh.of_enc_eq
  intro n
  simp [encodeNat,Function.comp_def,List.append_assoc]

end APSCounting893.Main
end Component_24

section Component_25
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
end Component_25

section Component_26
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
end Component_26

section Component_27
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
end Component_27

section Component_28
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma RationalPair.height_pos (p : RationalPair) (hp : 0 < p.2) : 0 < p.height := by
  exact lt_of_lt_of_le hp (le_max_right _ _)

lemma RationalPair.add_den_pos (p q : RationalPair) (hp : 0 < p.2) (hq : 0 < q.2) : 0 < (p.add q).2 := Nat.mul_pos hp hq
lemma RationalPair.mul_den_pos (p q : RationalPair) (hp : 0 < p.2) (hq : 0 < q.2) : 0 < (p.mul q).2 := Nat.mul_pos hp hq
lemma RationalPair.inv_den_pos (p : RationalPair) : 0 < p.inv.2 := by
  unfold RationalPair.inv
  split_ifs with h
  · decide
  · exact Int.natAbs_pos.mpr h

lemma RationalPair.add_value (p q : RationalPair) (hp : 0 < p.2) (hq : 0 < q.2) :
    (p.add q).value=p.value+q.value := by
  simp only [value,add,Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
  have hp0 : (p.2 : ℚ)≠0 := by exact_mod_cast hp.ne'
  have hq0 : (q.2 : ℚ)≠0 := by exact_mod_cast hq.ne'
  field_simp
  <;> ring

lemma RationalPair.mul_value (p q : RationalPair) : (p.mul q).value=p.value*q.value := by
  simp only [value,mul,Int.cast_mul,Nat.cast_mul,div_mul_div_comm]

lemma RationalPair.neg_value (p : RationalPair) : p.neg.value= -p.value := by simp only [value,neg,Int.cast_neg,neg_div]

lemma RationalPair.inv_value (p : RationalPair) : p.inv.value=p.value⁻¹ := by
  by_cases hn : p.1=0
  · simp [inv,value,hn]
  · have ha : (p.1.natAbs : ℚ)≠0 := by exact_mod_cast (Int.natAbs_pos.mpr hn).ne'
    have hs : p.1.sign*(p.1.natAbs : ℤ)=p.1 := Int.sign_mul_natAbs p.1
    have hsq : (p.1.sign : ℚ)*(p.1.natAbs : ℚ)=(p.1 : ℚ) := by
      simpa only [Int.cast_mul,Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℚ)) hs
    have hsign : (p.1.sign : ℚ)^2=1 := by
      rcases lt_trichotomy p.1 0 with h|h|h
      · simp [Int.sign_eq_neg_one_of_neg h]
      · exact (hn h).elim
      · simp [Int.sign_eq_one_of_pos h]
    simp only [inv,hn,ite_false,value,Int.cast_mul,Int.cast_natCast,inv_div]
    rw [←hsq]
    have hsn : (p.1.sign : ℚ)≠0 := by intro h;rw [h,zero_pow (by decide)] at hsign;norm_num at hsign
    field_simp [ha,hsn]
    nlinarith [hsign]

lemma RationalPair.height_add (p q : RationalPair) : (p.add q).height ≤ 2*p.height*q.height := by
  have hp1:=le_max_left p.1.natAbs p.2
  have hp2:=le_max_right p.1.natAbs p.2
  have hq1:=le_max_left q.1.natAbs q.2
  have hq2:=le_max_right q.1.natAbs q.2
  have hn:=Int.natAbs_add_le (p.1*(q.2 : ℤ)) (q.1*(p.2 : ℤ))
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at hn
  apply max_le
  · change (p.1*(q.2 : ℤ)+q.1*(p.2 : ℤ)).natAbs ≤ _
    apply hn.trans
    change _ ≤ 2*max p.1.natAbs p.2*max q.1.natAbs q.2
    nlinarith [Nat.mul_le_mul hp1 hq2,Nat.mul_le_mul hq1 hp2]
  · change p.2*q.2 ≤ _
    change _ ≤ 2*max p.1.natAbs p.2*max q.1.natAbs q.2
    nlinarith [Nat.mul_le_mul hp2 hq2]

lemma RationalPair.height_mul (p q : RationalPair) : (p.mul q).height ≤ p.height*q.height := by
  change max (p.1*q.1).natAbs (p.2*q.2) ≤ _
  rw [Int.natAbs_mul]
  exact max_le (Nat.mul_le_mul (le_max_left _ _) (le_max_left _ _))
    (Nat.mul_le_mul (le_max_right _ _) (le_max_right _ _))

lemma RationalPair.height_neg (p : RationalPair) : p.neg.height=p.height := by simp [height,neg]

lemma RationalPair.height_inv (p : RationalPair) (hp : 0 < p.2) : p.inv.height ≤ p.height := by
  unfold inv
  split_ifs with hn
  · change max 0 1 ≤ max _ p.2
    simp only [max_eq_right (Nat.zero_le 1)]
    exact le_trans hp (le_max_right _ _)
  · change max (p.1.sign*(p.2 : ℤ)).natAbs p.1.natAbs ≤ _
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    have hs : p.1.sign.natAbs ≤ 1 := by
      rcases lt_trichotomy p.1 0 with h|h|h
      · simp [Int.sign_eq_neg_one_of_neg h]
      · exact (hn h).elim
      · simp [Int.sign_eq_one_of_pos h]
    apply max_le
    · calc
        p.1.sign.natAbs*p.2 ≤ 1*p.2 := Nat.mul_le_mul_right p.2 hs
        _ = p.2 := one_mul _
        _ ≤ p.height := le_max_right _ _
    · exact le_max_left _ _

end APSCounting893.Main
end Component_28

section Component_29

end Component_29

section Component_30

end Component_30

section Component_31

end Component_31

section Component_32
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma rationalInputBitQuery_injective (x i : Word) (part : CoefficientPart) (q : ℕ)
    (x' i' : Word) (part' : CoefficientPart) (q' : ℕ)
    (h : rationalInputBitQuery x i part q=rationalInputBitQuery x' i' part' q') :
    x=x' ∧ i=i' ∧ part=part' ∧ q=q' := by
  have hx := congrArg unframe h
  simp only [rationalInputBitQuery,List.append_assoc,unframe_frame_append] at hx
  subst x'
  have ht := congrArg dropFrame h
  simp only [rationalInputBitQuery,List.append_assoc,dropFrame_frame_append] at ht
  have hi := congrArg unframe ht
  simp only [unframe_frame_append] at hi
  subst i'
  have hp := congrArg dropFrame ht
  simp only [dropFrame_frame_append] at hp
  obtain ⟨he,hq⟩ := coefficientPart_append_injective part part' (encodeNat q) (encodeNat q') hp
  have hqq : q=q' := (encodeNat_append_injective q q' [] [] (by simpa using hq)).1
  exact ⟨rfl,rfl,he,hqq⟩

lemma rationalInputBitLanguage_query_iff (v : Word → Word → RationalPair) (x i : Word)
    (part : CoefficientPart) (q : ℕ) :
    RationalInputBitLanguage v (rationalInputBitQuery x i part q) ↔ representationBit (v x i) part q=true := by
  constructor
  · rintro ⟨x',i',part',q',he,hb⟩
    obtain ⟨hx,hi,hp,hq⟩ := rationalInputBitQuery_injective x i part q x' i' part' q' he
    subst x';subst i';subst part';subst q'
    exact hb
  · intro hb
    exact ⟨x,i,part,q,rfl,hb⟩
end APSCounting893.Main
end Component_32

section Component_33
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def rationalOutputPartCode (t : ℕ) : Word := if t=0 then [false,false] else if t=1 then [false,true] else [true]
def rationalOutputPart (z : Word) : ℕ :=
  let t := dropFrame z
  if t.headD false then 2 else if t.tail.headD false then 1 else 0
def rationalOutputRest (z : Word) : Word :=
  let t := dropFrame z
  if t.headD false then t.tail else t.tail.tail
def rationalOutputIndex (z : Word) : ℕ := ((decodeNat (rationalOutputRest z)).getD (0,[])).1

def rationalOutputCode (x : Word) (t q : ℕ) : Word := frame x++rationalOutputPartCode t++encodeNat q
def rationalOutputValid (z : Word) : Bool :=
  decide (z=rationalOutputCode (unframe z) (rationalOutputPart z) (rationalOutputIndex z))

lemma rationalOutputPartCode_part (p : CoefficientPart) :
    rationalOutputPartCode (match p with | .sign=>0 | .numerator=>1 | .denominator=>2)=p.encode := by
  cases p <;> rfl
lemma rationalOutputPart_le (z : Word) : rationalOutputPart z ≤ 2 := by
  unfold rationalOutputPart
  dsimp only
  split_ifs <;> omega
lemma rationalOutput_parse_code (x : Word) (p : CoefficientPart) (q : ℕ) :
    unframe (rationalOutputBitQuery x p q)=x ∧
    rationalOutputPart (rationalOutputBitQuery x p q)=
      (match p with | .sign=>0 | .numerator=>1 | .denominator=>2) ∧
    rationalOutputIndex (rationalOutputBitQuery x p q)=q ∧
    rationalOutputValid (rationalOutputBitQuery x p q)=true := by
  have hd : decodeNat (encodeNat q)=some (q,[]) := by simpa using decodeNat_code q []
  cases p <;> simp [rationalOutputBitQuery,rationalOutputPart,rationalOutputIndex,rationalOutputRest,
    rationalOutputValid,rationalOutputCode,rationalOutputPartCode,CoefficientPart.encode,List.append_assoc,
    unframe_frame_append,dropFrame_frame_append,hd]

lemma native_rationalOutputPartCode : ComputableTidilyInPolyTime rationalOutputPartCode encNat encBits :=
  ite_decide (decide_eq' (id' (encIn:=encNat)) (const 0)) (const [false,false])
    (ite_decide (decide_eq' (id' (encIn:=encNat)) (const 1)) (const [false,true]) (const [true]))
lemma native_rationalOutputPart : ComputableTidilyInPolyTime rationalOutputPart encBits encNat := by
  have ht := ComputableTidilyInPolyTime.dropFrame
  have hHead := headD (encA:=encBool) (encL:=encBits) false
  exact (hHead.comp ht).cond (const 2) ((hHead.comp (bitsTail.comp ht)).cond (const 1) (const 0))
lemma native_rationalOutputRest : ComputableTidilyInPolyTime rationalOutputRest encBits encBits := by
  have ht := ComputableTidilyInPolyTime.dropFrame
  have hHead := headD (encA:=encBool) (encL:=encBits) false
  exact (hHead.comp ht).cond (bitsTail.comp ht) (bitsTail.comp (bitsTail.comp ht))
lemma native_rationalOutputIndex : ComputableTidilyInPolyTime rationalOutputIndex encBits encNat := by
  have hq := native_decodeNat.comp native_rationalOutputRest
  have hget := optionElimWithInput (body:=fun (_ : Word) (p : ℕ × Word)=>p.1)
    hq (const 0) (snd encBits (encPair encNat encBits)).fst'
  exact hget.of_enc_eq (fun z => by
    unfold rationalOutputIndex
    dsimp only [Function.comp_apply]
    cases decodeNat (rationalOutputRest z) <;> rfl)
lemma native_rationalOutputCode :
    ComputableTidilyInPolyTime (fun p : Word × (ℕ × ℕ)=>rationalOutputCode p.1 p.2.1 p.2.2)
      (encPair encBits (encPair encNat encNat)) encBits := by
  have hi := id' (encIn:=encPair encBits (encPair encNat encNat))
  exact bitsAppend (bitsAppend ((bitsFrame encBits).comp hi.fst')
    (native_rationalOutputPartCode.comp hi.snd'.fst')) (native_graph_encodeNat.comp hi.snd'.snd')
lemma native_rationalOutputValid : ComputableTidilyInPolyTime rationalOutputValid encBits encBool :=
  decide_eq' (id' (encIn:=encBits)) (native_rationalOutputCode.comp
    (ComputableTidilyInPolyTime.unframe.prod (native_rationalOutputPart.prod native_rationalOutputIndex)))

lemma rationalOutputBitQuery_injective (x : Word) (p : CoefficientPart) (q : ℕ)
    (x' : Word) (p' : CoefficientPart) (q' : ℕ)
    (h : rationalOutputBitQuery x p q=rationalOutputBitQuery x' p' q') : x=x' ∧ p=p' ∧ q=q' := by
  have hx := congrArg unframe h
  simp only [rationalOutputBitQuery,List.append_assoc,unframe_frame_append] at hx
  subst x'
  have ht := congrArg dropFrame h
  simp only [rationalOutputBitQuery,List.append_assoc,dropFrame_frame_append] at ht
  obtain ⟨hp,hq⟩ := coefficientPart_append_injective p p' (encodeNat q) (encodeNat q') ht
  exact ⟨rfl,hp,(encodeNat_append_injective q q' [] [] (by simpa using hq)).1⟩
lemma rationalOutputBitLanguage_query_iff (v : Word → RationalPair) (x : Word) (p : CoefficientPart) (q : ℕ) :
    RationalOutputBitLanguage v (rationalOutputBitQuery x p q) ↔ representationBit (v x) p q=true := by
  constructor
  · rintro ⟨x',p',q',he,hb⟩
    obtain ⟨hx,hp,hq⟩ := rationalOutputBitQuery_injective x p q x' p' q' he
    subst x';subst p';subst q'
    exact hb
  · exact fun h => ⟨x,p,q,rfl,h⟩
end APSCounting893.Main
end Component_33

section Component_34
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def packedCoefficientQueryBox (w : Word) : Bool:=
  (coefficientQueryExponentData w).1.all
    (fun e=>decide (e < sampledResultantCoefficientRadix (coefficientQueryHead w)))
def packedCoefficientQueryWord (w : Word) : Word:=
  frame (coefficientQueryHead w)++
    (Nat.ofDigits (sampledResultantCoefficientRadix (coefficientQueryHead w))
      (coefficientQueryExponentData w).1).bits
lemma native_packed_coefficient_query_box :
    ComputableTidilyInPolyTime packedCoefficientQueryBox encBits encBool:=
  allWithInput (test:=fun (w : Word) (v : ℕ)=>decide (v < sampledResultantCoefficientRadix (coefficientQueryHead w)))
    native_coefficient_query_exponent_data.fst'
    (binary_lt' (snd encBits encNat)
      ((native_sampled_resultant_coefficient_radix.comp native_coefficient_query_head_tail.1).comp (fst encBits encNat)))
lemma native_packed_coefficient_query_word :
    ComputableTidilyInPolyTime packedCoefficientQueryWord encBits encBits := by
  have hNat:=native_naturalOfDigits.comp
    ((native_sampled_resultant_coefficient_radix.comp native_coefficient_query_head_tail.1).prod
      native_coefficient_query_exponent_data.fst')
  exact bitsAppend ((bitsFrame encBits).comp native_coefficient_query_head_tail.1) (natBits.comp hNat)
def packedCoefficientBitMap (w : Word) : Word:=
  if coefficientQueryCanonicalValid w then
    if packedCoefficientQueryBox w then
      [false,false]++rationalOutputCode (packedCoefficientQueryWord w)
        (coefficientQueryPartTag w) (coefficientQueryBitPosition w)
    else if coefficientQueryPartTag w=2 ∧ coefficientQueryBitPosition w=0 then [true,true] else [true,false]
  else [true,false]
lemma native_packed_coefficient_bit_map :
    ComputableTidilyInPolyTime packedCoefficientBitMap encBits encBits := by
  have hOutput:=native_rationalOutputCode.comp
    (native_packed_coefficient_query_word.prod
      (native_coefficient_query_part_tag.prod native_coefficient_query_bit_position))
  have hZero:=ite_decide (decide_and
      (decide_eq' native_coefficient_query_part_tag (const 2))
      (decide_eq' native_coefficient_query_bit_position (const 0)))
    (const (encMid:=encBits) [true,true]) (const (encMid:=encBits) [true,false])
  exact native_coefficient_query_canonical_valid.cond
    (native_packed_coefficient_query_box.cond (bitsAppend (const [false,false]) hOutput) hZero)
    (const [true,false])
lemma packed_coefficient_query_box_code (x : Word) (e : Fin 4 →₀ ℕ) (p : CoefficientPart) (q : ℕ) :
    packedCoefficientQueryBox (coefficientQuery x e p q)=true ↔
      ∀ i,e i < sampledResultantCoefficientRadix x := by
  simp only [packedCoefficientQueryBox,coefficient_query_exponent_data_code,
    (coefficient_query_head_tail_code x e p q).1,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h i
    exact h _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  · intro h v hv
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hv
    exact h i
lemma packed_coefficient_query_word_code (x : Word) (e : Fin 4 →₀ ℕ) (p : CoefficientPart) (q : ℕ) :
    packedCoefficientQueryWord (coefficientQuery x e p q)=
      frame x++(Nat.ofDigits (sampledResultantCoefficientRadix x) (List.ofFn (fun i=>e i))).bits := by
  simp only [packedCoefficientQueryWord,(coefficient_query_head_tail_code x e p q).1,
    coefficient_query_exponent_data_code]
end APSCounting893.Main
end Component_34

section Component_35
set_option autoImplicit false
namespace APSCounting893.Main

noncomputable def rationalNodeRepresentation (F : Word → ℕ) (u : Word) : RationalPair :=
  (if (F (rationalNodeSign u)).testBit 0 then -(F (rationalNodeMagnitude u) : ℤ)
    else (F (rationalNodeMagnitude u) : ℤ),F (rationalNodeDenominator u))
lemma rationalNodeRepresentation_value (F : Word → ℕ) (u : Word) :
    (rationalNodeRepresentation F u).value=rationalNodeValue F u := by
  unfold rationalNodeRepresentation RationalPair.value rationalNodeValue
  split_ifs <;> simp
lemma rationalNodeRepresentation_numAbs (F : Word → ℕ) (u : Word) :
    (rationalNodeRepresentation F u).1.natAbs=F (rationalNodeMagnitude u) := by
  unfold rationalNodeRepresentation
  split_ifs <;> simp
lemma rationalNodeRepresentation_negative (F : Word → ℕ) (u : Word) :
    (rationalNodeRepresentation F u).1 < 0 ↔
      (F (rationalNodeSign u)).testBit 0=true ∧ 0 < F (rationalNodeMagnitude u) := by
  unfold rationalNodeRepresentation
  cases h : (F (rationalNodeSign u)).testBit 0 <;> simp [h]
lemma rationalNodeRepresentation_den (F : Word → ℕ) (u : Word) :
    (rationalNodeRepresentation F u).2=F (rationalNodeDenominator u) := rfl
end APSCounting893.Main
end Component_35

section Component_36
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def rationalOutputMap (u : Word → Word) (z : Word) : Word :=
  if rationalOutputValid z then
    rationalOutputCode (u (unframe z)) (rationalOutputPart z) (rationalOutputIndex z) else []
lemma native_rationalOutputMap (u : Word → Word) (hu : ComputableTidilyInPolyTime u encBits encBits) :
    ComputableTidilyInPolyTime (rationalOutputMap u) encBits encBits :=
  native_rationalOutputValid.cond (native_rationalOutputCode.comp
    ((hu.comp ComputableTidilyInPolyTime.unframe).prod (native_rationalOutputPart.prod native_rationalOutputIndex))) (const [])
lemma rationalOutputMap_code (u : Word → Word) (x : Word) (p : CoefficientPart) (q : ℕ) :
    rationalOutputMap u (rationalOutputBitQuery x p q)=rationalOutputBitQuery (u x) p q := by
  obtain ⟨hx,hp,hq,hv⟩ := rationalOutput_parse_code x p q
  simp only [rationalOutputMap,hv,ite_true,hx,hp,hq,rationalOutputCode]
  cases p <;> rfl
lemma rationalOutput_empty (v : Word → RationalPair) : ¬RationalOutputBitLanguage v [] := by
  rintro ⟨x,p,q,he,hb⟩
  have hlen := congrArg List.length he
  cases p <;> simp [rationalOutputBitQuery,CoefficientPart.encode,List.length_append] at hlen
lemma rationalOutputMap_correct (u : Word → Word) (v : Word → RationalPair) (z : Word) :
    RationalOutputBitLanguage v (rationalOutputMap u z) ↔ RationalOutputBitLanguage (v ∘ u) z := by
  by_cases hv : rationalOutputValid z=true
  · have he : z=rationalOutputCode (unframe z) (rationalOutputPart z) (rationalOutputIndex z) := of_decide_eq_true hv
    have ht := rationalOutputPart_le z
    obtain h0|h1|h2 : rationalOutputPart z=0 ∨ rationalOutputPart z=1 ∨ rationalOutputPart z=2 := by omega
    all_goals
      have hh : ∃ p : CoefficientPart,z=rationalOutputBitQuery (unframe z) p (rationalOutputIndex z) := by
        first
        | exact ⟨.sign,by simpa [rationalOutputCode,h0,rationalOutputPartCode,rationalOutputBitQuery,CoefficientPart.encode] using he⟩
        | exact ⟨.numerator,by simpa [rationalOutputCode,h1,rationalOutputPartCode,rationalOutputBitQuery,CoefficientPart.encode] using he⟩
        | exact ⟨.denominator,by simpa [rationalOutputCode,h2,rationalOutputPartCode,rationalOutputBitQuery,CoefficientPart.encode] using he⟩
      obtain ⟨p,hp⟩ := hh
      rw [hp,rationalOutputMap_code,rationalOutputBitLanguage_query_iff,rationalOutputBitLanguage_query_iff]
      rfl
  · have hFalse : ¬RationalOutputBitLanguage (v ∘ u) z := by
      rintro ⟨x,p,q,he,hb⟩
      exact hv (he ▸ (rationalOutput_parse_code x p q).2.2.2)
    simp only [rationalOutputMap,Bool.eq_false_iff.mpr hv,Bool.false_eq_true,ite_false,hFalse,iff_false]
    exact rationalOutput_empty v
lemma AtCHLevel.rational_output_preimage {v : Word → RationalPair} {j : ℕ}
    (hV : AtCHLevel j (RationalOutputBitLanguage v)) (u : Word → Word)
    (hu : ComputableTidilyInPolyTime u encBits encBits) :
    AtCHLevel (j+2) (RationalOutputBitLanguage (v ∘ u)) := by
  have hh := hV.native_tagged_preimage (fun z => [false,false]++rationalOutputMap u z)
    (bitsAppend (const [false,false]) (native_rationalOutputMap u hu)).computableInPolyTime
  convert hh using 1
  funext z
  simpa only [List.cons_append,List.nil_append,taggedOracle] using
    propext (rationalOutputMap_correct u v z).symm
end APSCounting893.Main
end Component_36

section Component_37
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma packed_coefficient_bit_map_query (G : Word → ℕ) (node : Word → Word)
    (x : Word) (e : Fin 4 →₀ ℕ) (p : CoefficientPart) (q : ℕ) :
    taggedOracle (RationalOutputBitLanguage (rationalNodeRepresentation G ∘ node))
      (packedCoefficientBitMap (coefficientQuery x e p q)) ↔
      representationBit (packedCoefficientRepresentation G node sampledResultantCoefficientRadix x e) p q=true := by
  classical
  have hValid:=coefficient_query_canonical_valid_code x e p q
  obtain ⟨hTag,hPosition,hPart⟩:=coefficient_query_parts_code x e p q
  by_cases he : ∀ i,e i < sampledResultantCoefficientRadix x
  · have hBox:=(packed_coefficient_query_box_code x e p q).mpr he
    have hOutput : rationalOutputCode (packedCoefficientQueryWord (coefficientQuery x e p q))
        (coefficientQueryPartTag (coefficientQuery x e p q))
        (coefficientQueryBitPosition (coefficientQuery x e p q))=
        rationalOutputBitQuery
          (frame x++(Nat.ofDigits (sampledResultantCoefficientRadix x) (List.ofFn (fun i=>e i))).bits) p q:=by
      rw [packed_coefficient_query_word_code,hTag,hPosition]
      cases p <;> rfl
    simp only [packedCoefficientBitMap,hValid,if_true,hBox,hOutput,List.cons_append,List.nil_append,
      taggedOracle,rationalOutputBitLanguage_query_iff,packedCoefficientRepresentation,if_pos he]
    rfl
  · have hBox : packedCoefficientQueryBox (coefficientQuery x e p q)=false:=by
      apply Bool.eq_false_iff.mpr
      intro h
      exact he ((packed_coefficient_query_box_code x e p q).mp h)
    cases p <;> simp [packedCoefficientBitMap,hValid,hBox,hTag,hPosition,
      packedCoefficientRepresentation,he,representationBit,taggedOracle,Nat.testBit_one_eq_true_iff_self_eq_zero]
    by_cases hq : q=0 <;> simp [hq]
lemma packed_coefficient_bit_map_correct (G : Word → ℕ) (node : Word → Word) (w : Word) :
    taggedOracle (RationalOutputBitLanguage (rationalNodeRepresentation G ∘ node)) (packedCoefficientBitMap w) ↔
      CoefficientBitLanguage (packedCoefficientRepresentation G node sampledResultantCoefficientRadix) w := by
  by_cases hValid : coefficientQueryCanonicalValid w=true
  · obtain ⟨x,e,p,q,rfl⟩:=(coefficient_query_canonical_valid_iff w).mp hValid
    rw [coefficientBitLanguage_query_iff]
    exact packed_coefficient_bit_map_query G node x e p q
  · have hFalse : ¬CoefficientBitLanguage (packedCoefficientRepresentation G node sampledResultantCoefficientRadix) w:=by
      rintro ⟨x,e,p,q,hWord,hBit⟩
      exact hValid (hWord ▸ coefficient_query_canonical_valid_code x e p q)
    simp only [packedCoefficientBitMap,hValid,if_false,taggedOracle,Bool.false_eq_true,hFalse]
end APSCounting893.Main
end Component_37

section Component_38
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
end Component_38

section Component_39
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
end Component_39

section Component_40
set_option autoImplicit false
namespace APSCounting893.Main
lemma unframe_pairWord (x y : Word) : Turing.MultiTapeTM.unframe (pairWord x y)=x :=
  Turing.MultiTapeTM.unframe_frame_append x y
lemma dropFrame_pairWord (x y : Word) : Turing.MultiTapeTM.dropFrame (pairWord x y)=y :=
  Turing.MultiTapeTM.dropFrame_frame_append x y
end APSCounting893.Main
end Component_40

section Component_41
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
end Component_41

section Component_42
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def muxOracleQuery (cond left right : Word → Word) (z : Word) : Word :=
  let r := unframe z
  let x := unframe r
  let mode := (dropFrame r).headD false
  let sel := (dropFrame z).headD false
  if sel then [false,false]++(if mode then left x else right x)
  else false::(!mode)::cond x

lemma native_muxOracleQuery (cond left right : Word → Word)
    (hC : ComputableTidilyInPolyTime cond encBits encBits)
    (hL : ComputableTidilyInPolyTime left encBits encBits)
    (hR : ComputableTidilyInPolyTime right encBits encBits) :
    ComputableTidilyInPolyTime (muxOracleQuery cond left right) encBits encBits := by
  have hr := ComputableTidilyInPolyTime.unframe
  have hx := ComputableTidilyInPolyTime.unframe.comp hr
  have hm := (headD (encA:=encBool) (encL:=encBits) false).comp (ComputableTidilyInPolyTime.dropFrame.comp hr)
  have hs := (headD (encA:=encBool) (encL:=encBits) false).comp ComputableTidilyInPolyTime.dropFrame
  have hq := bitsAppend (const [false,false]) (hm.cond (hL.comp hx) (hR.comp hx))
  have hcond := bitsCons (const false) (bitsCons (bool_not.comp hm) (hC.comp hx))
  exact (hs.cond hq hcond).of_enc_eq (fun z => by unfold muxOracleQuery;rfl)

lemma muxOracleQuery_pair (A : Language) (cond left right : Word → Word) (x w s : Word) :
    taggedOracle A (muxOracleQuery cond left right (pairWord (pairWord x w) s)) ↔
    if s.headD false then
      if w.headD false then A (left x) else A (right x)
    else if w.headD false then A (cond x) else ¬A (cond x) := by
  simp only [muxOracleQuery,unframe_pairWord,dropFrame_pairWord]
  cases hs : s.headD false <;> cases hw : w.headD false <;> simp only [hs,hw,
    Bool.false_eq_true,ite_false,ite_true,Bool.not_false,Bool.not_true,List.cons_append,List.nil_append,taggedOracle]

lemma AtCHLevel.native_mux_preimages {A : Language} {j : ℕ} (hA : AtCHLevel j A)
    (cond left right : Word → Word)
    (hC : ComputableTidilyInPolyTime cond encBits encBits)
    (hL : ComputableTidilyInPolyTime left encBits encBits)
    (hR : ComputableTidilyInPolyTime right encBits encBits) :
    AtCHLevel (j+4) (fun x => (A (cond x) ∧ A (left x)) ∨ (¬A (cond x) ∧ A (right x))) := by
  let Mat : Language := fun r => ∀ s : Word,s.length=1 →
    taggedOracle A (muxOracleQuery cond left right (pairWord r s))
  have hMat : AtCHLevel (j+3) Mat := by
    simpa only [Mat,polyBound,pow_zero,mul_one] using
      hA.native_tagged_forall (muxOracleQuery cond left right)
        (native_muxOracleQuery cond left right hC hL hR).computableInPolyTime 1 0 (by decide)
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
    · refine ⟨[true],rfl,?_⟩
      intro s hs
      rcases hsingle s hs with rfl|rfl <;>
        simp only [muxOracleQuery_pair,List.headD_cons,Bool.false_eq_true,ite_false,ite_true] <;> tauto
    · refine ⟨[false],rfl,?_⟩
      intro s hs
      rcases hsingle s hs with rfl|rfl <;>
        simp only [muxOracleQuery_pair,List.headD_cons,Bool.false_eq_true,ite_false,ite_true] <;> tauto
  · rintro ⟨w,hw,hm⟩
    have hf := hm [false] rfl
    have ht := hm [true] rfl
    rcases hsingle w hw with rfl|rfl
    · right
      simp only [muxOracleQuery_pair,List.headD_cons,Bool.false_eq_true,ite_false,ite_true] at hf ht
      exact ⟨hf,ht⟩
    · left
      simp only [muxOracleQuery_pair,List.headD_cons,Bool.false_eq_true,ite_false,ite_true] at hf ht
      exact ⟨hf,ht⟩

end APSCounting893.Main
end Component_42

section Component_43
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
end Component_43

section Component_44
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
end Component_44

section Component_45
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def carriedBinaryConstants (F : Word → ℕ) (x : Word) : ℕ :=
  if x.headD false then F x.tail else if x.tail.headD false then 1 else 0

def carriedBinaryConstantsQuery (q : Word × ℕ) : Word :=
  if q.1.headD false then [false,false]++naturalBitQuery q.1.tail q.2
  else [true,(q.1.tail.headD false && decide (q.2=0))]
lemma native_carriedBinaryConstantsQuery :
    ComputableTidilyInPolyTime carriedBinaryConstantsQuery (encPair encBits encNat) encBits := by
  have hi := id' (encIn:=encPair encBits encNat)
  have hx := bitsTail.comp hi.fst'
  have hm := (headD (encA:=encBool) (encL:=encBits) false).comp hi.fst'
  have ht := (headD (encA:=encBool) (encL:=encBits) false).comp hx
  have hb := bool_and.comp (ht.prod (decide_eq' hi.snd' (const 0)))
  have hq := bitsAppend (const [false,false]) (bitsAppend ((bitsFrame encBits).comp hx) (native_graph_encodeNat.comp hi.snd'))
  exact (hm.cond hq (bitsCons (const true) (bitsCons hb (const [])))).of_enc_eq (fun q => rfl)
lemma carriedBinaryConstantsQuery_correct (F : Word → ℕ) (x : Word) (k : ℕ) :
    taggedOracle (NaturalBitLanguage F) (carriedBinaryConstantsQuery (x,k)) ↔
      (carriedBinaryConstants F x).testBit k=true := by
  unfold carriedBinaryConstantsQuery carriedBinaryConstants
  by_cases hm : x.headD false=true
  · simp only [hm,ite_true,List.cons_append,List.nil_append,taggedOracle,naturalBitQuery_correct]
  · simp only [Bool.eq_false_iff.mpr hm,Bool.false_eq_true,ite_false,taggedOracle]
    by_cases ht : x.tail.headD false=true
    · simp only [ht,ite_true,Bool.true_and,decide_eq_true_eq,Nat.testBit_one_eq_true_iff_self_eq_zero]
    · simp only [Bool.eq_false_iff.mpr ht,Bool.false_eq_true,ite_false,Bool.false_and,Nat.zero_testBit]
lemma AtCHLevel.carried_binary_constants {F : Word → ℕ} {j : ℕ}
    (hF : AtCHLevel j (NaturalBitLanguage F)) :
    AtCHLevel (j+2) (NaturalBitLanguage (carriedBinaryConstants F)) :=
  hF.native_bit_oracle_transform carriedBinaryConstantsQuery native_carriedBinaryConstantsQuery
    (carriedBinaryConstantsQuery_correct F)
lemma carriedBinaryConstants_height (F : Word → ℕ) (c d : ℕ)
    (hF : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length) :
    ∀ x,(carriedBinaryConstants F x).bits.length ≤ 2^polyBound c d x.length := by
  intro x
  unfold carriedBinaryConstants
  split_ifs
  · exact (hF x.tail).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left c
      (Nat.pow_le_pow_left (by simp only [List.length_tail];omega) d)))
  · change 1 ≤ 2^polyBound c d x.length
    exact Nat.one_le_pow _ _ (by decide)
  · exact Nat.zero_le _
end APSCounting893.Main
end Component_45

section Component_46
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_rationalNodeMagnitude : ComputableTidilyInPolyTime rationalNodeMagnitude encBits encBits :=
  bitsAppend (const [false,false]) (id' (encIn:=encBits))
lemma native_rationalNodeSign : ComputableTidilyInPolyTime rationalNodeSign encBits encBits :=
  bitsAppend (const [false,true,false]) (id' (encIn:=encBits))
lemma native_rationalNodeDenominator : ComputableTidilyInPolyTime rationalNodeDenominator encBits encBits :=
  bitsAppend (const [false,true,true]) (id' (encIn:=encBits))
lemma native_rationalNodePayload : ComputableTidilyInPolyTime rationalNodePayload encBits encBits :=
  ((headD (encA:=encBool) (encL:=encBits) false).comp bitsTail).cond
    (bitsTail.comp (bitsTail.comp bitsTail)) (bitsTail.comp bitsTail)
end APSCounting893.Main
end Component_46

section Component_47
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def rationalOutputGuardQuery (z : Word) : Word :=
  if rationalOutputValid z then
    if rationalOutputPart z=0 then [false,true,false]++unframe z else [true,true]
  else [true,false]
def rationalOutputValueQuery (z : Word) : Word :=
  let u := unframe z
  if rationalOutputPart z=0 then [false,false,true]++naturalBitQuery (true::rationalNodeSign u) 0
  else if rationalOutputPart z=1 then
    [false,false,true]++naturalBitQuery (true::rationalNodeMagnitude u) (rationalOutputIndex z)
  else [false,false,true]++naturalBitQuery (true::rationalNodeDenominator u) (rationalOutputIndex z)

lemma native_rationalOutputGuardQuery :
    ComputableTidilyInPolyTime rationalOutputGuardQuery encBits encBits :=
  native_rationalOutputValid.cond
    (ite_decide (decide_eq' native_rationalOutputPart (const 0))
      (bitsAppend (const [false,true,false]) ComputableTidilyInPolyTime.unframe) (const [true,true]))
    (const [true,false])
lemma native_rationalOutputValueQuery :
    ComputableTidilyInPolyTime rationalOutputValueQuery encBits encBits := by
  have hu := ComputableTidilyInPolyTime.unframe
  have hquery (slot : Word → Word) (hs : ComputableTidilyInPolyTime slot encBits encBits)
      (idx : Word → ℕ) (hk : ComputableTidilyInPolyTime idx encBits encNat) :
      ComputableTidilyInPolyTime (fun z => [false,false,true]++naturalBitQuery (true::slot (unframe z)) (idx z)) encBits encBits :=
    bitsAppend (const [false,false,true]) (bitsAppend
      ((bitsFrame encBits).comp (bitsCons (const true) (hs.comp hu))) (native_graph_encodeNat.comp hk))
  exact ite_decide (decide_eq' native_rationalOutputPart (const 0))
    (hquery rationalNodeSign native_rationalNodeSign (fun _=>0) (const 0))
    (ite_decide (decide_eq' native_rationalOutputPart (const 1))
      (hquery rationalNodeMagnitude native_rationalNodeMagnitude rationalOutputIndex native_rationalOutputIndex)
      (hquery rationalNodeDenominator native_rationalNodeDenominator rationalOutputIndex native_rationalOutputIndex))

lemma rationalOutputQueries_code (F : Word → ℕ) (A : Language)
    (hBits : ∀ q,A (true::q) ↔ NaturalBitLanguage (carriedBinaryConstants F) q)
    (hZero : ∀ u,A (false::u) ↔ F (rationalNodeMagnitude u)=0)
    (x : Word) (p : CoefficientPart) (q : ℕ) :
    taggedOracle A (rationalOutputGuardQuery (rationalOutputBitQuery x p q)) ∧
      taggedOracle A (rationalOutputValueQuery (rationalOutputBitQuery x p q)) ↔
      representationBit (rationalNodeRepresentation F x) p q=true := by
  obtain ⟨hx,ht,hq,hValid⟩ := rationalOutput_parse_code x p q
  cases p <;> simp [rationalOutputGuardQuery,rationalOutputValueQuery,hx,ht,hq,hValid,
    ite_true,ite_false,List.cons_append,List.nil_append,taggedOracle,hBits,naturalBitQuery_correct,
    carriedBinaryConstants,List.headD_cons,List.tail_cons,Bool.false_eq_true,representationBit,
    rationalNodeRepresentation_numAbs,rationalNodeRepresentation_den,decide_eq_true_eq,true_and]
  rw [hZero,rationalNodeRepresentation_negative]
  dsimp only at *
  rw [Nat.pos_iff_ne_zero]
  simpa [and_comm]

lemma rationalOutputQueries_correct (F : Word → ℕ) (A : Language)
    (hBits : ∀ q,A (true::q) ↔ NaturalBitLanguage (carriedBinaryConstants F) q)
    (hZero : ∀ u,A (false::u) ↔ F (rationalNodeMagnitude u)=0) (z : Word) :
    taggedOracle A (rationalOutputGuardQuery z) ∧ taggedOracle A (rationalOutputValueQuery z) ↔
      RationalOutputBitLanguage (rationalNodeRepresentation F) z := by
  by_cases hv : rationalOutputValid z=true
  · have he : z=rationalOutputCode (unframe z) (rationalOutputPart z) (rationalOutputIndex z) := of_decide_eq_true hv
    have ht := rationalOutputPart_le z
    obtain h0|h1|h2 : rationalOutputPart z=0 ∨ rationalOutputPart z=1 ∨ rationalOutputPart z=2 := by omega
    all_goals
      have hh : ∃ p : CoefficientPart,z=rationalOutputBitQuery (unframe z) p (rationalOutputIndex z) := by
        first
        | exact ⟨.sign,by simpa [rationalOutputCode,h0,rationalOutputPartCode,ite_true,rationalOutputBitQuery,CoefficientPart.encode] using he⟩
        | exact ⟨.numerator,by simpa [rationalOutputCode,h1,rationalOutputPartCode,ite_true,ite_false,rationalOutputBitQuery,CoefficientPart.encode] using he⟩
        | exact ⟨.denominator,by simpa [rationalOutputCode,h2,rationalOutputPartCode,ite_true,ite_false,rationalOutputBitQuery,CoefficientPart.encode] using he⟩
      obtain ⟨p,hp⟩ := hh
      rw [hp,rationalOutputBitLanguage_query_iff]
      exact rationalOutputQueries_code F A hBits hZero _ p _
  · have hFalse : ¬RationalOutputBitLanguage (rationalNodeRepresentation F) z := by
      rintro ⟨x,p,q,he,hb⟩
      exact hv (he ▸ (rationalOutput_parse_code x p q).2.2.2)
    simp only [rationalOutputGuardQuery,hv,ite_false,taggedOracle,Bool.false_eq_true,false_and,hFalse]
end APSCounting893.Main
end Component_47

section Component_48
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma native_precomposition_exponential_height (F : Word → ℕ) (source : Word → Word) (c d : ℕ)
    (hs : ComputableTidilyInPolyTime source encBits encBits)
    (hF : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length) :
    ∃ e f,∀ x,(F (source x)).bits.length ≤ 2^polyBound e f x.length := by
  obtain ⟨u,v,hlen⟩ := hs.polyBounded_length.exists_le
  have hlen' : ∀ x,(source x).length ≤ polyBound u v x.length := by
    simpa only [encBits_apply,polyBound] using hlen
  refine ⟨c*(u+1)^d,v*d,?_⟩
  intro x
  have hslen : (source x).length+1 ≤ (u+1)*(x.length+1)^v := by
    have hh := hlen' x
    have hp : 1 ≤ (x.length+1)^v := Nat.one_le_pow _ _ (by omega)
    simp only [polyBound] at hh
    nlinarith
  have hclock : polyBound c d (source x).length ≤ polyBound (c*(u+1)^d) (v*d) x.length := by
    have hh := Nat.pow_le_pow_left hslen d
    rw [mul_pow,←pow_mul] at hh
    simp only [polyBound]
    nlinarith
  exact (hF _).trans (Nat.pow_le_pow_right (by decide) hclock)
end APSCounting893.Main
end Component_48

section Component_49
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma AtCHLevel.rational_node_representation {F : Word → ℕ} {j : ℕ}
    (hF : AtCHLevel j (NaturalBitLanguage F)) (c d : ℕ)
    (hHeight : ∀ z,(F z).bits.length ≤ 2^polyBound c d z.length) :
    AtCHLevel (j+13) (RationalOutputBitLanguage (rationalNodeRepresentation F)) := by
  let Z := carriedBinaryConstants F
  have hZ : AtCHLevel (j+2) (NaturalBitLanguage Z) := hF.carried_binary_constants
  have hZcarry (x : Word) : Z (true::x)=F x := rfl
  obtain ⟨a,b,hMagHeight⟩ := native_precomposition_exponential_height F rationalNodeMagnitude c d
    native_rationalNodeMagnitude hHeight
  have hleft : ∀ x,(Z (true::rationalNodeMagnitude x)).bits.length ≤ 2^polyBound a b (false::x).length := by
    intro x
    rw [hZcarry]
    exact (hMagHeight x).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left a
      (Nat.pow_le_pow_left (by simp) b)))
  have hright : ∀ x,(Z [false,true]).bits.length ≤ 2^polyBound a b (false::x).length := by
    intro x
    rw [show Z [false,true]=1 by rfl]
    simpa using (Nat.one_le_pow (polyBound a b (false::x).length) 2 (by decide))
  obtain ⟨A,hA,hAbits,hAcmp⟩ := uniform_long_integer_comparison Z (j+2) a b hZ
    (fun x => true::rationalNodeMagnitude x) (fun _ => [false,true])
    (bitsCons (const true) native_rationalNodeMagnitude) (const [false,true]) hleft hright
  have hZero (x : Word) : A (false::x) ↔ F (rationalNodeMagnitude x)=0 := by
    rw [hAcmp]
    change F (rationalNodeMagnitude x) < 1 ↔ F (rationalNodeMagnitude x)=0
    omega
  have hh := hA.tagged.native_mux_preimages rationalOutputGuardQuery rationalOutputValueQuery
    (fun _=>[true,false]) native_rationalOutputGuardQuery native_rationalOutputValueQuery (const [true,false])
  have he : (fun z => (taggedOracle A (rationalOutputGuardQuery z) ∧
      taggedOracle A (rationalOutputValueQuery z)) ∨
      (¬taggedOracle A (rationalOutputGuardQuery z) ∧ taggedOracle A [true,false]))=
      RationalOutputBitLanguage (rationalNodeRepresentation F) := by
    funext z
    apply propext
    simpa only [taggedOracle,Bool.false_eq_true,and_false,or_false] using
      rationalOutputQueries_correct F A hAbits hZero z
  rw [he] at hh
  simpa only [Nat.add_assoc] using hh
end APSCounting893.Main
end Component_49

section Component_50
set_option autoImplicit false
set_option maxRecDepth 4096
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma packed_coefficient_representation_bits_proof (G : Word → ℕ) (node : Word → Word) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage G))
    (hHeight : ∀ z,(G z).bits.length ≤ 2^polyBound c d z.length)
    (hNode : ComputableTidilyInPolyTime node encBits encBits) :
    AtCHLevel (j+17)
      (CoefficientBitLanguage (packedCoefficientRepresentation G node sampledResultantCoefficientRadix)) := by
  have hR:=(hBits.rational_node_representation c d hHeight).rational_output_preimage node hNode
  have hQueries:=hR.native_tagged_preimage packedCoefficientBitMap
    native_packed_coefficient_bit_map.computableInPolyTime
  have hLanguage : (fun w=>taggedOracle
      (RationalOutputBitLanguage (rationalNodeRepresentation G ∘ node)) (packedCoefficientBitMap w))=
      CoefficientBitLanguage (packedCoefficientRepresentation G node sampledResultantCoefficientRadix):=by
    funext w
    exact propext (packed_coefficient_bit_map_correct G node w)
  rw [hLanguage] at hQueries
  simpa only [Nat.add_assoc] using hQueries
end APSCounting893.Main
end Component_50

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution (G : Word → ℕ) (node : Word → Word) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage G))
    (hHeight : ∀ z,(G z).bits.length ≤ 2^polyBound c d z.length)
    (hNode : ComputableTidilyInPolyTime node encBits encBits) :
    AtCHLevel (j+17)
      (CoefficientBitLanguage (packedCoefficientRepresentation G node sampledResultantCoefficientRadix)) := by
  exact packed_coefficient_representation_bits_proof G node j c d hBits hHeight hNode
