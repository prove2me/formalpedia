-- Prove2me | solution 1 for APSCounting893.Main.sampled_trailing_test_in_ch
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T08:33:09.113908+00:00
-- url     : https://prove2.me/submissions/265f586a-0d24-4033-9079-2461d9267827

import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_12.hex_08.Def_APSCounting893_Main_ModularJacobianComputation
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_5b.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Iteration
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Theorems.hex_63.hex_9f.Thm_APSCounting893_Main_bounded_majority_oracle_pp
import Theorems.hex_6d.hex_51.Thm_APSCounting893_Main_counting_hierarchy_intersection
import Theorems.hex_ef.hex_c9.Thm_APSCounting893_Main_final_trailing_test_in_ch
import Theorems.hex_02.hex_a0.Thm_APSCounting893_Main_native_polynomial_oracle_preimage
import Theorems.hex_0d.hex_a2.Thm_APSCounting893_Main_packed_coefficient_representation_bits
import Theorems.hex_5e.hex_1e.Thm_APSCounting893_Main_sampled_resultant_degree_bound
import Theorems.hex_32.hex_3b.Thm_APSCounting893_Main_sampled_resultant_nonzero
import Theorems.hex_ed.hex_b4.Thm_APSCounting893_Main_sampled_resultant_rational_model
import Theorems.hex_35.hex_43.Thm_APSCounting893_Main_sampled_resultant_total_coefficient_representation
import Theorems.hex_3e.hex_ff.Thm_APSCounting893_Main_stack_program_polynomial_simulation
import Theorems.hex_10.hex_0c.Thm_APSCounting893_Main_valid_sample_language_in_ch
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

end Component_15

section Component_16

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
end Component_16

section Component_17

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
end Component_17

section Component_18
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
end Component_18

section Component_19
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
end Component_19

section Component_20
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
end Component_20

section Component_21
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def constantOneRepresentation : CoefficientRepresentation 3 :=
  fun _ e => if e = 0 then (1,1) else (0,1)

def constantOneCoefficientCheck (w : Word) : Bool :=
  coefficientQueryCanonicalValid w &&
    (decide (coefficientQueryBitPosition w = 0) &&
      (decide (coefficientQueryPartTag w = 2) ||
        (decide (coefficientQueryPartTag w = 1) &&
          (coefficientQueryExponentData w).1.all (fun a => decide (a = 0)))))

lemma native_constant_one_coefficient_check :
    ComputableTidilyInPolyTime constantOneCoefficientCheck encBits encBool := by
  have hAll := allWithInput
    (test:=fun (_ : Word) (v : ℕ) => decide (v=0))
    native_coefficient_query_exponent_data.fst'
    (decide_eq' (snd encBits encNat) (const 0))
  have hResult := bool_and' native_coefficient_query_canonical_valid
    (bool_and' (decide_eq' native_coefficient_query_bit_position (const 0))
      ((decide_eq' native_coefficient_query_part_tag (const 2)).cond (const true)
        (bool_and' (decide_eq' native_coefficient_query_part_tag (const 1)) hAll)))
  apply hResult.of_enc_eq
  intro w
  by_cases h : coefficientQueryPartTag w = 2 <;>
    simp [constantOneCoefficientCheck,Function.comp_apply,h]

lemma constant_one_coefficient_check_code (x : Word) (e : Fin 4 →₀ ℕ)
    (p : CoefficientPart) (q : ℕ) :
    constantOneCoefficientCheck (coefficientQuery x e p q) = true ↔
      representationBit (constantOneRepresentation x e) p q = true := by
  classical
  have hAll : (List.ofFn (fun i : Fin 4 => e i)).all (fun a => decide (a=0)) = true ↔ e=0 := by
    simp only [List.all_eq_true,decide_eq_true_eq]
    constructor
    · intro h
      apply Finsupp.ext
      intro i
      exact h _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    · intro he a ha
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
      simp [he]
  obtain ⟨hTag,hBit,hPart⟩ := coefficient_query_parts_code x e p q
  have hA : (List.ofFn (fun i : Fin 4 => e i)).all (fun a => decide (a=0)) =
      decide (e=0) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using hAll
  simp only [constantOneCoefficientCheck,coefficient_query_canonical_valid_code,
    Bool.true_and,coefficient_query_exponent_data_code,hTag,hBit,hA]
  by_cases he : e=0 <;> by_cases hq : q=0 <;> cases p <;>
    simp [constantOneRepresentation,he,representationBit,hq,
      Nat.testBit_one_eq_true_iff_self_eq_zero]

lemma constant_one_coefficient_check_correct (w : Word) :
    constantOneCoefficientCheck w = true ↔ CoefficientBitLanguage constantOneRepresentation w := by
  by_cases h : coefficientQueryCanonicalValid w=true
  · obtain ⟨x,e,p,q,rfl⟩ := (coefficient_query_canonical_valid_iff w).mp h
    rw [coefficientBitLanguage_query_iff]
    exact constant_one_coefficient_check_code x e p q
  · have hf : ¬ CoefficientBitLanguage constantOneRepresentation w := by
      rintro ⟨x,e,p,q,hw,hbit⟩
      exact h (hw ▸ coefficient_query_canonical_valid_code x e p q)
    simp [constantOneCoefficientCheck,h,hf]

lemma constant_one_coefficient_language_in_ch :
    InCountingHierarchy (CoefficientBitLanguage constantOneRepresentation) := by
  have h := native_bool_language_in_ch constantOneCoefficientCheck
    native_constant_one_coefficient_check
  have he : (fun w => constantOneCoefficientCheck w=true) =
      CoefficientBitLanguage constantOneRepresentation := by
    funext w
    exact propext (constant_one_coefficient_check_correct w)
  rw [he] at h
  exact h

end APSCounting893.Main
end Component_21

section Component_22
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace APSCounting893.Main

open Classical in
lemma conditional_coefficient_bit_language (D : Language)
    (rho tau : CoefficientRepresentation 3) (w : Word) :
    CoefficientBitLanguage (fun x e => if D x then rho x e else tau x e) w ↔
      (D (coefficientQueryHead w) ∧ CoefficientBitLanguage rho w) ∨
      (¬D (coefficientQueryHead w) ∧ CoefficientBitLanguage tau w) := by
  constructor
  · rintro ⟨x,e,p,q,rfl,hbit⟩
    rw [(coefficient_query_head_tail_code x e p q).1]
    by_cases hD : D x
    · left
      exact ⟨hD,⟨x,e,p,q,rfl,by simpa only [if_pos hD] using hbit⟩⟩
    · right
      exact ⟨hD,⟨x,e,p,q,rfl,by simpa only [if_neg hD] using hbit⟩⟩
  · rintro (⟨hD,x,e,p,q,rfl,hbit⟩ | ⟨hD,x,e,p,q,rfl,hbit⟩)
    · rw [(coefficient_query_head_tail_code x e p q).1] at hD
      exact ⟨x,e,p,q,rfl,by simpa only [if_pos hD] using hbit⟩
    · rw [(coefficient_query_head_tail_code x e p q).1] at hD
      exact ⟨x,e,p,q,rfl,by simpa only [if_neg hD] using hbit⟩

open Classical in
lemma conditional_coefficient_bits_in_ch (D : Language)
    (rho tau : CoefficientRepresentation 3)
    (hD : InCountingHierarchy D)
    (hrho : InCountingHierarchy (CoefficientBitLanguage rho))
    (htau : InCountingHierarchy (CoefficientBitLanguage tau)) :
    InCountingHierarchy (CoefficientBitLanguage (fun x e =>
      if D x then rho x e else tau x e)) := by
  have hHead := hD.native_preimage_general coefficientQueryHead
    native_coefficient_query_head_tail.1
  have hLeft := counting_hierarchy_intersection _ _ hHead hrho
  have hRight := counting_hierarchy_intersection _ _ hHead.complement_general htau
  have hUnion := hLeft.union_general hRight
  have he : (fun w =>
      (D (coefficientQueryHead w) ∧ CoefficientBitLanguage rho w) ∨
      (¬D (coefficientQueryHead w) ∧ CoefficientBitLanguage tau w)) =
      CoefficientBitLanguage (fun x e => if D x then rho x e else tau x e) := by
    funext w
    exact propext (conditional_coefficient_bit_language D rho tau w).symm
  rw [he] at hUnion
  exact hUnion

end APSCounting893.Main
end Component_22

section Component_23

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma sampled_trailing_test_in_ch_proof :
    ∃ L : Language, InCountingHierarchy L ∧
      ∀ (I : ReducedCircuit) (theta : SampleTuple I),
        L (encodeSample I theta) ↔
          MvPolynomial.eval (fun _ => (0 : ℚ))
            (nestedTrailing [0,1,2] (rationalSampledResultant I theta)) = 0 := by
  classical
  obtain ⟨G,node,c,d,C,D,hBits,hHeight,hPositive,hNode,hDen,hValue,hRepHeight⟩ :=
    sampled_resultant_total_coefficient_representation
  let rho : CoefficientRepresentation 3 :=
    packedCoefficientRepresentation G node sampledResultantCoefficientRadix
  have hRhoBits : InCountingHierarchy (CoefficientBitLanguage rho) :=
    ⟨_,packed_coefficient_representation_bits G node 497866 c d hBits hHeight hNode⟩
  have hRat (I : ReducedCircuit) (theta : SampleTuple I) (e : Fin 4 →₀ ℕ) :
      (rationalSampledResultant I theta).coeff e =
        (rho (encodeSample I theta) e).1 / ((rho (encodeSample I theta) e).2 : ℚ) := by
    apply (algebraMap ℚ ℂ).injective
    have hh := hValue I theta e
    rw [← (sampled_resultant_rational_model I theta).1,MvPolynomial.coeff_map] at hh
    simpa only [eq_ratCast,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast] using hh
  let Dom : Language := fun x => ∃ (I : ReducedCircuit) (theta : SampleTuple I), x=encodeSample I theta
  have hDom : InCountingHierarchy Dom := valid_sample_language_in_ch
  let chosen (x : Word) (h : Dom x) : MvPolynomial (Fin 4) ℚ :=
    rationalSampledResultant (Classical.choose h) (Classical.choose (Classical.choose_spec h))
  have hChosen (x : Word) (h : Dom x) :
      ∃ (I : ReducedCircuit) (theta : SampleTuple I),
        x=encodeSample I theta ∧ chosen x h=rationalSampledResultant I theta :=
    ⟨Classical.choose h,Classical.choose (Classical.choose_spec h),
      Classical.choose_spec (Classical.choose_spec h),rfl⟩
  let R : Word → MvPolynomial (Fin 4) ℚ := fun x => if h : Dom x then chosen x h else 1
  let sigma : CoefficientRepresentation 3 :=
    fun x e => if Dom x then rho x e else constantOneRepresentation x e
  have hNonzero (x : Word) : R x ≠ 0 := by
    by_cases hx : Dom x
    · simp only [R,dif_pos hx]
      obtain ⟨I,theta,hCode,hEq⟩ := hChosen x hx
      rw [hEq]
      exact sampled_resultant_nonzero I theta
    · simp [R,hx]
  have hRep : RepresentsPolynomialFamily R sigma := by
    intro x e
    by_cases hx : Dom x
    · obtain ⟨I,theta,hCode,hEq⟩ := hChosen x hx
      simp only [sigma,if_pos hx,R,dif_pos hx,hEq]
      constructor
      · exact hDen x e
      · rw [hCode]
        exact hRat I theta e
    · simp only [sigma,if_neg hx,R,dif_neg hx,constantOneRepresentation]
      by_cases he : e=0 <;> simp [he,eq_comm,MvPolynomial.coeff_one]
  have hActual (I : ReducedCircuit) (theta : SampleTuple I) :
      R (encodeSample I theta)=rationalSampledResultant I theta := by
    apply MvPolynomial.ext
    intro e
    have hD : Dom (encodeSample I theta) := ⟨I,theta,rfl⟩
    have hh := (hRep (encodeSample I theta) e).2
    simp only [sigma,if_pos hD] at hh
    exact hh.trans (hRat I theta e).symm
  have hBounds : SinglyExponentialFamily R sigma := by
    refine ⟨C+33,max D 2,?_⟩
    intro x
    have hClock : polyBound C D x.length ≤ polyBound (C+33) (max D 2) x.length :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
    have hClock32 : polyBound 32 2 x.length ≤ polyBound (C+33) (max D 2) x.length :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
    have hOne : 1 ≤ 2^polyBound (C+33) (max D 2) x.length :=
      Nat.one_le_pow _ _ (by omega)
    by_cases hx : Dom x
    · obtain ⟨I,theta,hCode,hEq⟩ := hChosen x hx
      have hLen : I.C.encode.length ≤ x.length := by
        rw [hCode]
        simp only [encodeSample,List.length_append]
        omega
      have hDegEq : (rationalSampledResultant I theta).totalDegree =
          (sampledResultant I theta).totalDegree := by
        rw [← (sampled_resultant_rational_model I theta).1]
        simp only [MvPolynomial.totalDegree,
          MvPolynomial.support_map_of_injective _ (algebraMap ℚ ℂ).injective]
      constructor
      · simp only [R,dif_pos hx,hEq,hDegEq]
        exact ((sampled_resultant_degree_bound I theta).1.trans
          (sampled_resultant_degree_bound I theta).2).trans
          (Nat.pow_le_pow_right (by decide)
            ((Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left (by omega : I.C.encode.length+1 ≤ x.length+1) 2)).trans hClock32))
      · intro e
        simp only [sigma,if_pos hx]
        exact ⟨(hRepHeight x e).1.trans (Nat.pow_le_pow_right (by decide) hClock),
          (hRepHeight x e).2.trans (Nat.pow_le_pow_right (by decide) hClock)⟩
    · constructor
      · simp [R,hx]
      · intro e
        simp only [sigma,if_neg hx,constantOneRepresentation]
        by_cases he : e=0 <;> simp [he] <;> exact hOne
  have hSigmaBits : InCountingHierarchy (CoefficientBitLanguage sigma) :=
    conditional_coefficient_bits_in_ch Dom rho constantOneRepresentation
      hDom hRhoBits constant_one_coefficient_language_in_ch
  have hTest := final_trailing_test_in_ch 3 R sigma hNonzero hRep hBounds hSigmaBits
  refine ⟨TrailingZeroLanguage R,hTest,?_⟩
  intro I theta
  change (MvPolynomial.eval (fun _ => (0 : ℚ))
    (nestedTrailing (List.ofFn (fun i : Fin 3 => i.castSucc)) (R (encodeSample I theta))) = 0) ↔ _
  rw [hActual]
  rfl

end APSCounting893.Main
end Component_23

open APSCounting893.Main
theorem solution :
    ∃ L : APSCounting893.Main.Language, APSCounting893.Main.InCountingHierarchy L ∧
      ∀ (I : APSCounting893.Main.ReducedCircuit) (theta : APSCounting893.Main.SampleTuple I),
        L (APSCounting893.Main.encodeSample I theta) ↔
          MvPolynomial.eval (fun _ => (0 : ℚ))
            (APSCounting893.Main.nestedTrailing [0,1,2]
              (APSCounting893.Main.rationalSampledResultant I theta)) = 0 := by
  exact sampled_trailing_test_in_ch_proof
