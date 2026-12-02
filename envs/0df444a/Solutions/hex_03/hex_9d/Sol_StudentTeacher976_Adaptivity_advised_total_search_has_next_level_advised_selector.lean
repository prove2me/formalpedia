-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.advised_total_search_has_next_level_advised_selector
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T13:55:03.234997+00:00
-- url     : https://prove2.me/submissions/61412797-adba-4265-9216-e5ba9ea23cde

import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Theorems.hex_4e.hex_a6.Thm_StudentTeacher976_Adaptivity_delta_uniform_guarded_preimage
import Theorems.hex_e2.hex_49.Thm_StudentTeacher976_Adaptivity_delta_decision_iff_uniform_boolean_function
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
import Theorems.hex_0f.hex_18.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_composition
import Theorems.hex_d5.hex_14.Thm_StudentTeacher976_Adaptivity_advised_verification_has_next_level_bounded_witness_search
import Theorems.hex_98.hex_f5.Thm_StudentTeacher976_Adaptivity_advice_decision_preimage
import Theorems.hex_85.hex_83.Thm_StudentTeacher976_Adaptivity_delta_poly_boolean_closure
import Theorems.hex_00.hex_fc.Thm_StudentTeacher976_Adaptivity_advice_decision_iff_advised_boolean_function
import Theorems.hex_9d.hex_57.Thm_StudentTeacher976_Adaptivity_advised_oracle_function_composition
import Theorems.hex_1f.hex_23.Thm_StudentTeacher976_Adaptivity_advised_oracle_input_retention

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.TupleCodec
open Turing.MultiTapeTM QAdvFew.PoQOracle

 def converter : Transducer Bool (Option Bool) where
   q₀ := none
   step
     | none, b => (some b, [])
     | some true, b => (none, [true,b])
     | some false, _ => (none, [false])
   final _ := []
   length_step_le q b := by cases q with
     | none => simp
     | some a => cases a <;> simp
   length_final_le _ := by simp

 theorem convert_nil : converter.run none [] = [] := rfl
 theorem convert_pair (a b : Bool) (w : List Bool) :
     converter.run none (a::b::w) = (if a then [true,b] else [false]) ++ converter.run none w := by
   cases a <;> rfl

 theorem convert_encoded (w v : List Bool) :
     converter.run none (w.flatMap (fun b => [true,b]) ++ [false,false] ++ v) =
       frame w ++ converter.run none v := by
   induction w with
   | nil => rfl
   | cons b w ih =>
     change true::b::converter.run none (w.flatMap (fun b => [true,b]) ++ [false,false] ++ v) =
       true::b::(frame w ++ converter.run none v)
     rw [ih]

 theorem convert_tup (ws : List (List Bool)) : converter.run none (tup ws) = encList encBits ws := by
   induction ws with
   | nil => rfl
   | cons w ws ih =>
     simp only [tup, List.flatMap_cons] at *
     rw [convert_encoded, ih, encList_cons]
     rfl

 def decodeTuple (w : List Bool) : List (List Bool) := frames (converter.run none w)

 theorem decode_tup (ws : List (List Bool)) : decodeTuple (tup ws) = ws := by
   rw [decodeTuple, convert_tup, frames_encList]
   exact List.map_id ws

 theorem converter_poly : ComputableInPolyTime (converter.run none) encBits encBits := by
   have htm (w : List Bool) := converter.computesInTimeAndSpace_toTM w
   apply ComputableInTimeAndSpace.computableInPolyTime (t := fun n => 2*n+3) (by fun_prop)
   refine ⟨0, _, inferInstance, converter.toTM, fun w => ?_⟩
   exact htm w

 theorem decoder_poly : ComputableInPolyTime decodeTuple encBits (encList encBits) := by
   exact computableInDegree_frames.computableInPolyTime.comp converter_poly

 def encoder : Transducer Bool Bool where
   q₀ := false
   step
     | false, true => (true, [true])
     | false, false => (false, [false,false])
     | true, b => (false, [b])
   final _ := []
   length_step_le q b := by cases q <;> cases b <;> simp
   length_final_le _ := by simp

 theorem encoder_frame (w v : List Bool) : encoder.run false (frame w ++ v) =
     (w.flatMap (fun b => [true,b]) ++ [false,false]) ++ encoder.run false v := by
   induction w with
   | nil => rfl
   | cons b w ih =>
     change true::b::encoder.run false (frame w ++ v) =
       true::b::((w.flatMap (fun b => [true,b]) ++ [false,false]) ++ encoder.run false v)
     rw [ih]

 theorem encoder_list (ws : List (List Bool)) : encoder.run false (encList encBits ws) = tup ws := by
   induction ws with
   | nil => rfl
   | cons w ws ih =>
     rw [encList_cons]
     change encoder.run false (frame w ++ encList encBits ws) = _
     rw [encoder_frame, ih]
     rfl

 theorem encoder_raw_poly : ComputableInPolyTime (encoder.run false) encBits encBits := by
   apply ComputableInTimeAndSpace.computableInPolyTime (t := fun n => 2*n+3) (by fun_prop)
   exact ⟨0, _, inferInstance, encoder.toTM, fun w => encoder.computesInTimeAndSpace_toTM w⟩

 theorem encode_poly : ComputableTidilyInPolyTime tup (encList encBits) encBits := by
   have hh := encoder_raw_poly.tidy.comp (ComputableTidilyInPolyTime.encode (encList encBits))
   exact hh.of_enc_eq fun ws => (encoder_list ws).symm

end StudentTeacher976.Adaptivity.TupleCodec
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.AdviceTeacherData
open QAdvFew.PoQOracle Turing.MultiTapeTM
 def field (s : Word) (j : ℕ) : Word := (TupleCodec.decodeTuple s).getD j []
 theorem field_poly (j : ℕ) : ComputableTidilyInPolyTime (fun s => field s j) encBits encBits :=
   (ComputableTidilyInPolyTime.listGetD (encA := encBits) (encL := encList encBits) []).comp
     (TupleCodec.decoder_poly.tidy.prod (ComputableTidilyInPolyTime.const j))

end StudentTeacher976.Adaptivity.AdviceTeacherData
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.AuxiliaryData
open QAdvFew.PoQOracle Turing.MultiTapeTM
 theorem leading_true_length (w : Word) : (w.takeWhile id).length = w.idxOf false := by
   induction w with
   | nil => rfl
   | cons b w ih => cases b <;> simp [ih]

 theorem first_false_poly : ComputableTidilyInPolyTime (fun w : Word => w.idxOf false) encBits encUnary := by
   have hw := (bits_encList_polyTime encBool).1.tidy
   exact (ComputableTidilyInPolyTime.idxOf encBool).comp (hw.prod (ComputableTidilyInPolyTime.const false))


end StudentTeacher976.Adaptivity.AuxiliaryData
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.CertifiedReply
open QAdvFew.PoQOracle Turing.MultiTapeTM

 noncomputable def width (p b c : Polynomial ℕ) : Polynomial ℕ := p+2*b+c
 def old (p : Polynomial ℕ) (x z : Word) : Word := z.take (p.eval x.length)
 def index (p b : Polynomial ℕ) (x z : Word) : ℕ :=
   (((z.drop (p.eval x.length)).take (b.eval x.length)).takeWhile id).length
 def answer (p b : Polynomial ℕ) (x z : Word) : Word :=
   (z.drop (p.eval x.length+b.eval x.length)).take (index p b x z)
 def cert (p b c : Polynomial ℕ) (x z : Word) : Word :=
   (z.drop (p.eval x.length+2*b.eval x.length)).take (c.eval x.length)
 def code (b : Polynomial ℕ) (x z a v : Word) : Word :=
   z ++ (List.replicate a.length true ++ List.replicate (b.eval x.length-a.length) false) ++
     (a ++ List.replicate (b.eval x.length-a.length) false) ++ v

 theorem index_le (p b : Polynomial ℕ) (x z : Word) : index p b x z≤b.eval x.length := by
   unfold index
   rw [AuxiliaryData.leading_true_length]
   exact le_trans (List.idxOf_le_length) (List.length_take_le _ _)
 theorem answer_le (p b : Polynomial ℕ) (x z : Word) : (answer p b x z).length≤b.eval x.length := by
   exact le_trans (List.length_take_le _ _) (index_le p b x z)
 theorem old_length (p b c : Polynomial ℕ) (x z : Word) (hz : z.length=(width p b c).eval x.length) :
     (old p x z).length=p.eval x.length := by
   simp only [old,List.length_take]
   rw [Nat.min_eq_left]
   simp only [width,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat] at hz
   omega
 theorem code_length (p b c : Polynomial ℕ) (x z a v : Word)
     (hz : z.length=p.eval x.length) (ha : a.length≤b.eval x.length) (hv : v.length=c.eval x.length) :
     (code b x z a v).length=(width p b c).eval x.length := by
   simp only [code,List.length_append,List.length_replicate,hz,hv,width,
     Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat]
   omega
 theorem old_code (p b : Polynomial ℕ) (x z a v : Word) (hz : z.length=p.eval x.length) :
     old p x (code b x z a v)=z := by
   unfold old code
   rw [← hz]
   simp [List.take_append]
 theorem index_code (p b : Polynomial ℕ) (x z a v : Word)
     (hz : z.length=p.eval x.length) (ha : a.length≤b.eval x.length) :
     index p b x (code b x z a v)=a.length := by
   let u := List.replicate a.length true ++ List.replicate (b.eval x.length-a.length) false
   have hu : u.length=b.eval x.length := by simp [u]; omega
   have hcode : code b x z a v=z ++ (u ++ ((a ++ List.replicate (b.eval x.length-a.length) false) ++ v)) := by
     simp [code,u,List.append_assoc]
   unfold index
   rw [hcode,← hz,List.drop_left,← hu,List.take_left]
   have ht : u.takeWhile id=List.replicate a.length true := by
     unfold u
     rw [List.takeWhile_append_of_pos]
     · simp
     · intro t ht
       simp [(List.mem_replicate.mp ht).2]
   rw [ht,List.length_replicate]
 theorem answer_code (p b : Polynomial ℕ) (x z a v : Word)
     (hz : z.length=p.eval x.length) (ha : a.length≤b.eval x.length) :
     answer p b x (code b x z a v)=a := by
   let u := List.replicate a.length true ++ List.replicate (b.eval x.length-a.length) false
   have hu : u.length=b.eval x.length := by simp [u]; omega
   have hcode : code b x z a v=(z ++ u) ++ (a ++ (List.replicate (b.eval x.length-a.length) false ++ v)) := by
     simp [code,u,List.append_assoc]
   unfold answer
   rw [index_code p b x z a v hz ha,hcode,← hz,← hu,← List.length_append,List.drop_left,List.take_left]
 theorem cert_code (p b c : Polynomial ℕ) (x z a v : Word)
     (hz : z.length=p.eval x.length) (ha : a.length≤b.eval x.length) (hv : v.length=c.eval x.length) :
     cert p b c x (code b x z a v)=v := by
   let u := List.replicate a.length true ++ List.replicate (b.eval x.length-a.length) false
   let av := a ++ List.replicate (b.eval x.length-a.length) false
   have hu : u.length=b.eval x.length := by simp [u]; omega
   have hav : av.length=b.eval x.length := by simp [av]; omega
   have hlen : (z ++ u ++ av).length=p.eval x.length+2*b.eval x.length := by
     simp [hz,hu,hav]; omega
   have hcode : code b x z a v=(z ++ u ++ av) ++ v := by simp [code,u,av,List.append_assoc]
   unfold cert
   rw [hcode,← hlen,List.drop_left,← hv,List.take_length]

 theorem old_poly (p : Polynomial ℕ) : ComputableTidilyInPolyTime (fun q : Word × Word => old p q.1 q.2)
     (encPair encBits encBits) encBits := by
   have hp := ComputableTidilyInPolyTime.unary_eval p
   unfold old
   fun_prop
 theorem index_poly (p b : Polynomial ℕ) : ComputableTidilyInPolyTime (fun q : Word × Word => index p b q.1 q.2)
     (encPair encBits encBits) encUnary := by
   have hp := ComputableTidilyInPolyTime.unary_eval p
   have hb := ComputableTidilyInPolyTime.unary_eval b
   change ComputableTidilyInPolyTime (fun q : Word × Word => index p b q.1 q.2) _ _
   unfold index
   simp_rw [AuxiliaryData.leading_true_length]
   apply AuxiliaryData.first_false_poly.comp (g := fun q : Word × Word => (q.2.drop (p.eval q.1.length)).take (b.eval q.1.length))
   fun_prop
 theorem answer_poly (p b : Polynomial ℕ) : ComputableTidilyInPolyTime (fun q : Word × Word => answer p b q.1 q.2)
     (encPair encBits encBits) encBits := by
   have hp := ComputableTidilyInPolyTime.unary_eval p
   have hb := ComputableTidilyInPolyTime.unary_eval b
   have hi := index_poly p b
   unfold answer
   fun_prop
 theorem cert_poly (p b c : Polynomial ℕ) : ComputableTidilyInPolyTime (fun q : Word × Word => cert p b c q.1 q.2)
     (encPair encBits encBits) encBits := by
   have hp := ComputableTidilyInPolyTime.unary_eval p
   have hb := ComputableTidilyInPolyTime.unary_eval b
   have hc := ComputableTidilyInPolyTime.unary_eval c
   unfold cert
   fun_prop

end StudentTeacher976.Adaptivity.CertifiedReply
end

section
set_option autoImplicit false
open QAdvFew.PoQOracle
namespace StudentTeacher976.Adaptivity

private def haltMachine (b : Bool) : OTM where
  k := 0
  g := 0
  δ := fun _ a c => (if b then 1 else 2, a, 1, c, 1)

private theorem haltMachine_result (b : Bool) (O : Oracle) (x : Word) :
    (haltMachine b).result O x 1 = some b := by
  cases b <;> rfl

private theorem altLen_const (lengths : List ℕ) (start : Bool) (P : Prop) :
    AvgPHETH.AltLen lengths start (fun _ => P) ↔ P := by
  induction lengths generalizing start with
  | nil => rfl
  | cons n ns ih =>
    cases start with
    | false =>
      simp only [AvgPHETH.AltLen, ih]
      constructor
      · intro h; exact h (List.replicate n false) (by simp)
      · exact fun h _ _ => h
    | true =>
      simp only [AvgPHETH.AltLen, ih]
      constructor
      · rintro ⟨w, hw, h⟩; exact h
      · intro h; exact ⟨List.replicate n false, by simp, h⟩

 theorem empty_mem_sigma (i : ℕ) : (∅ : Language) ∈ Sigma i := by
  refine ⟨haltMachine false, 1, List.replicate i 0, by simp, ?_, ?_⟩
  · intro s
    simpa using congrArg Option.isSome (haltMachine_result false (fun _ => false) s)
  · intro x
    simp only [Set.mem_empty_iff_false]
    have hres : ∀ ys : List Word,
        (haltMachine false).result (fun _ => false) (tup (x :: ys))
          ((1 : Polynomial ℕ).eval (tup (x :: ys)).length) = some true ↔ False := by
      intro ys
      simp [haltMachine_result]
    simp only [hres]
    exact (altLen_const _ true False).symm

 theorem univ_mem_sigma (i : ℕ) : (Set.univ : Language) ∈ Sigma i := by
  refine ⟨haltMachine true, 1, List.replicate i 0, by simp, ?_, ?_⟩
  · intro s
    simpa using congrArg Option.isSome (haltMachine_result true (fun _ => false) s)
  · intro x
    simp only [Set.mem_univ]
    have hres : ∀ ys : List Word,
        (haltMachine true).result (fun _ => false) (tup (x :: ys))
          ((1 : Polynomial ℕ).eval (tup (x :: ys)).length) = some true ↔ True := by
      intro ys
      simp [haltMachine_result]
    simp only [hres]
    exact (altLen_const _ true True).symm

private theorem bitOf_symOf (g : ℕ) (b : Bool) : OTM.bitOf (OTM.symOf g b) = some b := by
  cases b <;> rfl

theorem init_readBits (M : OTM) (x : Word) :
    OTM.readBits (M.init x).work (M.init x).whi = x := by
  classical
  have hmap : (List.range (x.length + 1)).map (fun j : ℕ => OTM.bitOf ((M.init x).work (j : ℤ))) =
      x.map some ++ [none] := by
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.getElem_map, List.getElem_range]
      by_cases hj : j < x.length
      · rw [List.getElem_append_left (by simpa using hj), List.getElem_map]
        have hji : (j : ℤ) < x.length := by exact_mod_cast hj
        simp only [OTM.init, Int.natCast_nonneg, hji, and_self, if_true, Int.toNat_natCast]
        rw [List.getD_eq_getElem _ _ hj, bitOf_symOf]
      · have heq : j = x.length := by simp only [List.length_map, List.length_range] at hj1; omega
        subst j
        simp [OTM.init, OTM.bitOf, Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < M.g + 3 by omega)]
  unfold OTM.readBits
  change ((List.map (fun j : ℤ => OTM.bitOf ((M.init x).work j))
      ((List.range ((x.length : ℤ) + 1).toNat).flatMap (fun j : ℕ => [(j : ℤ)]))).takeWhile
      (·.isSome)).reduceOption = x
  rw [← List.map_eq_flatMap, List.map_map]
  change (((List.range ((x.length : ℤ) + 1).toNat).map (fun j : ℕ => OTM.bitOf ((M.init x).work (j : ℤ)))).takeWhile
      (·.isSome)).reduceOption = x
  have hnat : ((x.length : ℤ) + 1).toNat = x.length + 1 := by omega
  rw [hnat, hmap]
  clear hmap hnat
  induction x with
  | nil => rfl
  | cons b x ih => simpa using congrArg (List.cons b) ih

private theorem haltMachine_output (b : Bool) (O : Oracle) (x : Word) :
    (haltMachine b).output O x 1 = x := by
  change OTM.readBits (Function.update ((haltMachine b).init x).work 0
      (((haltMachine b).init x).work 0)) (max (x.length : ℤ) 0) = x
  rw [Function.update_eq_self, max_eq_left (by omega)]
  exact init_readBits (haltMachine b) x

 theorem inFP_id (i : ℕ) : InFP i (fun x => x) := by
  refine ⟨fun _ => false, haltMachine true, 1, ?_, ?_⟩
  · simpa using empty_mem_sigma i
  · intro x
    constructor
    · simpa using congrArg Option.isSome (haltMachine_result true (fun _ => false) x)
    · simpa using haltMachine_output true (fun _ => false) x

end StudentTeacher976.Adaptivity
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity
open QAdvFew.PoQOracle Turing.MultiTapeTM

theorem pure_word_machine (f : Word → Word)
    (hf : ComputableTidilyInPolyTime f encBits encBits) (O : Oracle) :
    ∃ (M : OTM) (p : Polynomial ℕ), ∀ x : Word,
      M.result O x (p.eval x.length)=some ((f x).headD false) ∧
      M.output O x (p.eval x.length)=f x := by
  obtain ⟨M,hM⟩ := pure_function_native_realization f hf.computableInPolyTime
  obtain ⟨p,hp⟩ := hM O
  exact ⟨M,p,hp⟩

theorem pure_inFP (i : ℕ) (f : Word → Word)
    (hf : ComputableTidilyInPolyTime f encBits encBits) : InFP i f := by
  obtain ⟨M,p,hM⟩ := pure_word_machine f hf (fun _ => false)
  refine ⟨fun _ => false,M,p,by simpa using empty_mem_sigma i,?_⟩
  intro x
  exact ⟨by rw [(hM x).1]; rfl,(hM x).2⟩

end StudentTeacher976.Adaptivity
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.AdviceEncoding
open QAdvFew.PoQOracle
 theorem tup_cons_length (a : Word) (l : List Word) : (tup (a::l)).length=2*a.length+2+(tup l).length := by
   have he : tup (a::l)=a.flatMap (fun b => [true,b]) ++ [false,false] ++ tup l := rfl
   rw [he]
   simp only [List.length_append,List.length_cons,List.length_nil]
   have hh : (a.flatMap fun b => [true,b]).length=2*a.length := by simp [Nat.mul_comm]
   rw [hh]

 theorem tup_pair_length (a b : Word) : (tup [a,b]).length=2*a.length+2*b.length+4 := by
   rw [tup_cons_length,tup_cons_length]
   change _+2+(2*b.length+2+0)=_
   omega

end StudentTeacher976.Adaptivity.AdviceEncoding
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.AdvisedWitnessSearchData
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)

def crop (b : Polynomial ℕ) (x w : Word) : Word :=
  (w++List.replicate (b.eval x.length) false).take (b.eval x.length)
theorem crop_length (b : Polynomial ℕ) (x w : Word) : (crop b x w).length=b.eval x.length := by
  simp [crop]
theorem crop_append (b : Polynomial ℕ) (x w v : Word) (hw : w.length=b.eval x.length) :
    crop b x (w++v)=w := by
  unfold crop
  rw [←hw,List.append_assoc,List.take_left]
theorem crop_self (b : Polynomial ℕ) (x w : Word) (hw : w.length=b.eval x.length) :
    crop b x w=w := by
  simpa using crop_append b x w [] hw

theorem crop_poly (b : Polynomial ℕ) : ComputableTidilyInPolyTime
    (fun p : Word×Word => crop b p.1 p.2) (encPair encBits encBits) encBits := by
  have hb := ComputableTidilyInPolyTime.unary_eval b
  have hn : ComputableTidilyInPolyTime (fun p : Word×Word => b.eval p.1.length)
      (encPair encBits encBits) encUnary := hb.comp (ComputableTidilyInPolyTime.length_bits.comp (by fun_prop))
  have hz := (ComputableTidilyInPolyTime.bitsReplicate false).comp hn
  have ha := ComputableTidilyInPolyTime.bitsAppend
    (by fun_prop : ComputableTidilyInPolyTime (fun p : Word×Word => p.2) (encPair encBits encBits) encBits) hz
  unfold crop
  fun_prop

noncomputable def pairLength (b : Polynomial ℕ) : Polynomial ℕ := 2*Polynomial.X+2*b+4
theorem pairLength_eval (b : Polynomial ℕ) (n : ℕ) :
    (pairLength b).eval n=2*n+2*b.eval n+4 := by
  simp [pairLength]

def argument (b : Polynomial ℕ) (s : Word) : Word :=
  tup [tup [field (field s 0) 0,crop b (field (field s 0) 0) (field s 1)],field (field s 0) 1]

theorem argument_poly (b : Polynomial ℕ) : ComputableTidilyInPolyTime (argument b) encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have hx := h0.comp h0
  have ha := h1.comp h0
  have hw := (crop_poly b).comp (hx.prod h1)
  have hp : ComputableTidilyInPolyTime
      (fun s : Word => tup [field (field s 0) 0,crop b (field (field s 0) 0) (field s 1)]) encBits encBits := by
    apply TupleCodec.encode_poly.comp
    fun_prop
  unfold argument
  apply TupleCodec.encode_poly.comp
  fun_prop

def pairGuard (s : Word) : Bool := decide (tup [field s 0,field s 1]=s)
theorem pairGuard_poly : ComputableTidilyInPolyTime pairGuard encBits encBool := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have hp : ComputableTidilyInPolyTime (fun s : Word => tup [field s 0,field s 1]) encBits encBits := by
    apply TupleCodec.encode_poly.comp
    fun_prop
  unfold pairGuard
  fun_prop

def predicate (E : Word→Word) (b : Polynomial ℕ) (u w : Word) : Prop :=
  (E (tup [tup [field u 0,crop b (field u 0) w],field u 1])).headD false=true

theorem predicate_graph (i : ℕ) (E : Word→Word) (hE : InFP i E) (b : Polynomial ℕ) :
    {s | ∃ u w,s=tup [u,w] ∧ predicate E b u w}∈Delta i := by
  have hbits : {s | (E s).headD false=true}∈Delta i :=
    (delta_decision_iff_uniform_boolean_function i _).mpr ⟨E,hE,fun _ => Iff.rfl⟩
  have h := delta_uniform_guarded_preimage i _ hbits (argument b)
    (pure_inFP i _ (argument_poly b)) pairGuard pairGuard_poly
  have heq : {s | pairGuard s=true ∧ argument b s∈{t | (E t).headD false=true}}=
      {s | ∃ u w,s=tup [u,w] ∧ predicate E b u w} := by
    ext s
    constructor
    · rintro ⟨hg,hp⟩
      have hs : tup [field s 0,field s 1]=s := by simpa [pairGuard] using hg
      refine ⟨field s 0,field s 1,hs.symm,?_⟩
      exact hp
    · rintro ⟨u,w,rfl,hp⟩
      simpa [pairGuard,argument,predicate,field,TupleCodec.decode_tup] using hp
  rwa [heq] at h

def cropPost (b : Polynomial ℕ) (s : Word) : Word := crop b (field s 0) (field s 1)
theorem cropPost_poly (b : Polynomial ℕ) : ComputableTidilyInPolyTime (cropPost b) encBits encBits :=
  (crop_poly b).comp ((field_poly 0).prod (field_poly 1))
end StudentTeacher976.Adaptivity.AdvisedWitnessSearchData
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.AdviceFunctionEmbedding
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)
open AdviceComputations (InFPAdvice)

theorem uniform (i : ℕ) (F : Word→Word) (hF : InFP i F) : InFPAdvice i F := by
  let G := fun s => F (field s 0)
  have hG : InFP i G := uniform_oracle_function_composition i _ F (pure_inFP i _ (field_poly 0)) hF
  refine ⟨G,0,fun _ => [],hG,by simp,?_⟩
  intro x
  simp only [G,field,TupleCodec.decode_tup,List.getD_cons_zero]
end StudentTeacher976.Adaptivity.AdviceFunctionEmbedding
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.AdvisedTotalSearch
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)
open AdviceComputations (InFPAdvice)
open AdvisedWitnessSearchData (pairGuard pairGuard_poly)

noncomputable def decode (b : Polynomial ℕ) (x v : Word) : Word := CertifiedReply.answer 0 b x v
noncomputable def argument (b : Polynomial ℕ) (s : Word) : Word :=
  tup [field s 0,decode b (field s 0) (field s 1)]
noncomputable def decodePost (b : Polynomial ℕ) (s : Word) : Word := decode b (field s 0) (field s 1)
def guardBit (s : Word) : Word := [pairGuard s]

theorem argument_poly (b : Polynomial ℕ) : ComputableTidilyInPolyTime (argument b) encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have hd := (CertifiedReply.answer_poly 0 b).comp (h0.prod h1)
  unfold argument decode
  apply TupleCodec.encode_poly.comp
  fun_prop
theorem decodePost_poly (b : Polynomial ℕ) : ComputableTidilyInPolyTime (decodePost b) encBits encBits :=
  (CertifiedReply.answer_poly 0 b).comp ((field_poly 0).prod (field_poly 1))
theorem guardBit_poly : ComputableTidilyInPolyTime guardBit encBits encBits := by
  unfold guardBit
  exact pairGuard_poly.bitsCons (ComputableTidilyInPolyTime.const [])

private theorem pair_mem (T : SearchRelation) (x y : Word) :
    (∃ a z,tup [x,y]=tup [a,z] ∧ T a z) ↔ T x y := by
  constructor
  · rintro ⟨a,z,he,hT⟩
    have hd := congrArg TupleCodec.decodeTuple he
    simp only [TupleCodec.decode_tup,List.cons.injEq,and_true] at hd
    obtain ⟨rfl,rfl⟩ := hd
    exact hT
  · exact fun hT => ⟨x,y,rfl,hT⟩

theorem decoded_graph (i : ℕ) (T : SearchRelation)
    (hT : {s | ∃ x y,s=tup [x,y] ∧ T x y}∈DeltaPoly i) (b : Polynomial ℕ) :
    {s | ∃ x v,s=tup [x,v] ∧ T x (decode b x v)}∈DeltaPoly i := by
  have hpre := advice_decision_preimage i _ hT (argument b)
    (AdviceFunctionEmbedding.uniform i _ (pure_inFP i _ (argument_poly b)))
  have hguard : {s | pairGuard s=true}∈DeltaPoly i :=
    (advice_decision_iff_advised_boolean_function i _).mpr
      ⟨guardBit,AdviceFunctionEmbedding.uniform i _ (pure_inFP i _ guardBit_poly),fun _ => Iff.rfl⟩
  have hint := (delta_poly_boolean_closure i _ _ hguard hpre).2.1
  have heq : {s | pairGuard s=true}∩{s | argument b s∈{u | ∃ x y,u=tup [x,y] ∧ T x y}}=
      {s | ∃ x v,s=tup [x,v] ∧ T x (decode b x v)} := by
    ext s
    constructor
    · rintro ⟨hg,hp⟩
      have hs : tup [field s 0,field s 1]=s := by simpa [pairGuard] using hg
      exact ⟨field s 0,field s 1,hs.symm,(pair_mem T _ _).mp hp⟩
    · rintro ⟨x,v,rfl,hTv⟩
      refine ⟨by simp [pairGuard,field,TupleCodec.decode_tup],?_⟩
      change ∃ a z,argument b (tup [x,v])=tup [a,z] ∧ T a z
      exact ⟨x,decode b x v,by simp [argument,field,TupleCodec.decode_tup],hTv⟩
  rwa [heq] at hint

theorem select (i : ℕ) (T : SearchRelation)
    (hT : {s | ∃ x y,s=tup [x,y] ∧ T x y}∈DeltaPoly i) (b : Polynomial ℕ)
    (htotal : ∀ x,∃ y,T x y ∧ y.length≤b.eval x.length) :
    ∃ G : Word→Word,InFPAdvice (i+1) G ∧ ∀ x,T x (G x) ∧ (G x).length≤b.eval x.length := by
  let W := fun x v => T x (decode b x v)
  have ht (x : Word) : ∃ v : Word,v.length=(2*b).eval x.length ∧ W x v := by
    obtain ⟨y,hTy,hy⟩ := htotal x
    let v := CertifiedReply.code b x [] y []
    have hv : v.length=(2*b).eval x.length := by
      simpa [v,CertifiedReply.width] using CertifiedReply.code_length 0 b 0 x [] y [] (by simp) hy (by simp)
    refine ⟨v,hv,?_⟩
    change T x (CertifiedReply.answer 0 b x v)
    rw [CertifiedReply.answer_code 0 b x [] y [] (by simp) hy]
    exact hTy
  obtain ⟨D,G,hD,hG,hGs⟩ := advised_verification_has_next_level_bounded_witness_search i W
    (decoded_graph i T hT b) (2*b)
  let out := fun x => decodePost b (tup [x,G x])
  have hout : InFPAdvice (i+1) out := advised_oracle_function_composition (i+1) _ (decodePost b)
    (advised_oracle_input_retention (i+1) G hG)
    (AdviceFunctionEmbedding.uniform (i+1) _ (pure_inFP (i+1) _ (decodePost_poly b)))
  refine ⟨out,hout,?_⟩
  intro x
  have hw := (hGs x).2.2 ((hGs x).2.1.mpr (ht x))
  have hh : W x (G x) ∧ (decode b x (G x)).length≤b.eval x.length :=
    ⟨hw,CertifiedReply.answer_le 0 b x (G x)⟩
  simpa only [out,decodePost,field,TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ,W] using hh
end StudentTeacher976.Adaptivity.AdvisedTotalSearch
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
theorem solution (i : ℕ) (T : SearchRelation)
    (hT : {s | ∃ x y,s=tup [x,y] ∧ T x y}∈DeltaPoly i) (b : Polynomial ℕ)
    (htotal : ∀ x,∃ y,T x y ∧ y.length≤b.eval x.length) :
    ∃ G : Word→Word,InFPAdvice (i+1) G ∧ ∀ x,T x (G x) ∧ (G x).length≤b.eval x.length := AdvisedTotalSearch.select i T hT b htotal
end
