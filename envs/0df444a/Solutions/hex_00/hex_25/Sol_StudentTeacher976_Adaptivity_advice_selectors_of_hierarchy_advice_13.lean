-- Prove2me | solution 13 for StudentTeacher976.Adaptivity.advice_selectors_of_hierarchy_advice
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T14:03:25.727096+00:00
-- url     : https://prove2.me/submissions/174c402d-1712-48bd-b008-ee600292031c

import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Theorems.hex_4e.hex_a6.Thm_StudentTeacher976_Adaptivity_delta_uniform_guarded_preimage
import Theorems.hex_e2.hex_49.Thm_StudentTeacher976_Adaptivity_delta_decision_iff_uniform_boolean_function
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
import Theorems.hex_0f.hex_18.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_composition
import Theorems.hex_00.hex_fc.Thm_StudentTeacher976_Adaptivity_advice_decision_iff_advised_boolean_function
import Theorems.hex_fa.hex_a7.Thm_StudentTeacher976_Adaptivity_hierarchy_advice_containment_iff_conditional_advised_bounded_search
import Theorems.hex_37.hex_8f.Thm_StudentTeacher976_Adaptivity_total_search_refutation_encoding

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
namespace StudentTeacher976.Adaptivity.AdviceSelectorsViaAdvisedWitnessSearch
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)
open AdviceComputations (InFPAdvice)
open AdvisedWitnessSearchData

def fixedArgument (s : Word) : Word := tup [field s 0,[],field s 1]
def negate (s : Word) : Word := [!s.headD false]
theorem fixedArgument_poly : ComputableTidilyInPolyTime fixedArgument encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  unfold fixedArgument
  apply TupleCodec.encode_poly.comp
  fun_prop
theorem negate_poly : ComputableTidilyInPolyTime negate encBits encBits := by
  unfold negate
  fun_prop

private theorem triple_mem (V : Word→Word→Word→Prop) (x y z : Word) :
    (∃ a b c,tup [x,y,z]=tup [a,b,c] ∧ V a b c) ↔ V x y z := by
  constructor
  · rintro ⟨a,b,c,he,hv⟩
    have hd := congrArg TupleCodec.decodeTuple he
    simp only [TupleCodec.decode_tup,List.cons.injEq,and_true] at hd
    obtain ⟨rfl,rfl,rfl⟩ := hd
    exact hv
  · exact fun hv => ⟨x,y,z,rfl,hv⟩

theorem refutation_graph {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R) :
    {s | ∃ x z,s=tup [x,z] ∧ ¬P.test x [] z}∈Delta i := by
  obtain ⟨E,hE,hEs⟩ := (delta_decision_iff_uniform_boolean_function i _).mp P.efficient
  let F := fun s => negate (E s)
  have hF : InFP i F := uniform_oracle_function_composition i E negate hE (pure_inFP i _ negate_poly)
  have hFmem : {s | (F s).headD false=true}∈Delta i :=
    (delta_decision_iff_uniform_boolean_function i _).mpr ⟨F,hF,fun _ => Iff.rfl⟩
  have hbit (x z : Word) : (F (tup [x,[],z])).headD false=true ↔ ¬P.test x [] z := by
    have he : (E (tup [x,[],z])).headD false=true ↔ P.test x [] z :=
      (hEs _).symm.trans (triple_mem P.test x [] z)
    simpa only [F,negate,List.headD_cons,Bool.not_eq_true',Bool.eq_false_iff,ne_eq] using not_congr he
  have h := delta_uniform_guarded_preimage i _ hFmem fixedArgument
    (pure_inFP i _ fixedArgument_poly) pairGuard pairGuard_poly
  have heq : {s | pairGuard s=true ∧ fixedArgument s∈{u | (F u).headD false=true}}=
      {s | ∃ x z,s=tup [x,z] ∧ ¬P.test x [] z} := by
    ext s
    constructor
    · rintro ⟨hg,hp⟩
      have hs : tup [field s 0,field s 1]=s := by simpa [pairGuard] using hg
      exact ⟨field s 0,field s 1,hs.symm,(hbit _ _).mp hp⟩
    · rintro ⟨x,z,rfl,hp⟩
      refine ⟨by simp [pairGuard,field,TupleCodec.decode_tup],?_⟩
      change (F (fixedArgument (tup [x,z]))).headD false=true
      simpa only [fixedArgument,field,TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ] using (hbit x z).mpr hp
  rwa [heq] at h


end StudentTeacher976.Adaptivity.AdviceSelectorsViaAdvisedWitnessSearch
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.AdviceSelectorsViaBoundedSearchCriterion
open QAdvFew.PoQOracle
open AdviceComputations (InFPAdvice)
theorem collapse (i : ℕ) (hcontain : StudentTeacher976.Adaptivity.Sigma (i+1)⊆DeltaPoly i) :
    AdviceSelectorTranslation.SelectorCollapse i := by
  classical
  intro T hT htotal b hbound
  obtain ⟨P,Q,hP,hPs,hQ,huniform,hadvised⟩ := total_search_refutation_encoding i T hT htotal b hbound
  have hgraph : {s | ∃ x z,s=tup [x,z] ∧ ¬Q.test x [] z}∈DeltaPoly i := by
    obtain ⟨E,hE,hEs⟩ := (delta_decision_iff_uniform_boolean_function i _).mp
      (AdviceSelectorsViaAdvisedWitnessSearch.refutation_graph Q)
    exact (advice_decision_iff_advised_boolean_function i _).mpr
      ⟨E,AdviceFunctionEmbedding.uniform i E hE,hEs⟩
  obtain ⟨D,G,hD,hG,hGs⟩ :=
    (hierarchy_advice_containment_iff_conditional_advised_bounded_search i).mp hcontain
      (fun x z => ¬Q.test x [] z) hgraph Q.refutationLength
  have htotalQ (x : Word) : ∃ z : Word,z.length=Q.refutationLength.eval x.length ∧ ¬Q.test x [] z := by
    have hbad : ¬(∀ z : Word,z.length=Q.refutationLength.eval x.length → Q.test x [] z) := by
      intro hall
      have hn : ([] : Word)=[true] := (Q.represents x []).mpr hall
      simp at hn
    push_neg at hbad
    exact hbad
  apply hadvised.mp
  exact ⟨G,hG,fun x => ⟨(hGs x).1,(hGs x).2.2 ((hGs x).2.1.mpr (htotalQ x))⟩⟩
end StudentTeacher976.Adaptivity.AdviceSelectorsViaBoundedSearchCriterion
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
theorem solution (i : ℕ) (hcontain : StudentTeacher976.Adaptivity.Sigma (i+1)⊆DeltaPoly i) :
    AdviceSelectorTranslation.SelectorCollapse i := AdviceSelectorsViaBoundedSearchCriterion.collapse i hcontain
end
