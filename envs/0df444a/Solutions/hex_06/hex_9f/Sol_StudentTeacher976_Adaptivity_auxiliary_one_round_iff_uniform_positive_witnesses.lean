-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.auxiliary_one_round_iff_uniform_positive_witnesses
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T10:08:20.492851+00:00
-- url     : https://prove2.me/submissions/ba206cb9-5403-4423-81a6-fb9c817d3d3d

import Definitions.hex_d5.hex_d6.Def_StudentTeacher976_Adaptivity_Auxiliary
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Theorems.hex_fe.hex_66.Thm_StudentTeacher976_Adaptivity_base_oracle_elimination
import Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Theorems.hex_16.hex_93.Thm_StudentTeacher976_Adaptivity_one_round_iff_uniform_candidate_pool
import Theorems.hex_d0.hex_be.Thm_StudentTeacher976_Adaptivity_raw_block_decoder_complete_specification
import Theorems.hex_5f.hex_36.Thm_StudentTeacher976_Adaptivity_uniform_choice_from_supplied_witness_pool
import Theorems.hex_0f.hex_18.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_composition
import Theorems.hex_75.hex_39.Thm_StudentTeacher976_Adaptivity_uniform_oracle_input_retention
import Theorems.hex_f8.hex_99.Thm_StudentTeacher976_Adaptivity_uniform_boolean_truth_table_closure
import Theorems.hex_c0.hex_65.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_conditional
import Theorems.hex_e2.hex_49.Thm_StudentTeacher976_Adaptivity_delta_decision_iff_uniform_boolean_function
import Definitions.hex_f4.hex_b9.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Option
import Theorems.hex_3d.hex_6d.Thm_StudentTeacher976_Adaptivity_uniform_raw_block_codec_at_exact_fixed_points
import Theorems.hex_e4.hex_42.Thm_StudentTeacher976_Adaptivity_uniformly_invertible_exact_input_size_conversion
import Theorems.hex_8c.hex_38.Thm_StudentTeacher976_Adaptivity_uniform_oracle_batch_map
import Theorems.hex_55.hex_3e.Thm_StudentTeacher976_Adaptivity_canonical_auxiliary_upper_presentation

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
namespace StudentTeacher976.Adaptivity
open QAdvFew.PoQOracle Turing.MultiTapeTM
 theorem getD_true_iff (o : Option Bool) : o.getD false = true ↔ o = some true := by
   cases o with
   | none => simp
   | some b => cases b <;> simp


 theorem sigma_zero_oracle_pure (O : Oracle) (hO : {x | O x = true} ∈ Sigma 0) :
     ComputableTidilyInPolyTime O encBits encBool :=
   base_oracle_elimination.1 O hO

 theorem inFP_zero_pure {f : Word → Word} (h : InFP 0 f) :
     ComputableTidilyInPolyTime f encBits encBits :=
   base_oracle_elimination.2 f h

 theorem length_function_pure (r : ℕ → ℕ) (hr : PolyTimeLength r) :
     ComputableTidilyInPolyTime (fun x : Word => r x.length) encBits encUnary := by
   have h := ComputableTidilyInPolyTime.length_bits.comp (inFP_zero_pure hr)
   simpa only [Function.comp_def, List.length_replicate] using h

 theorem resource_function_pure (r : ℕ → ℕ) (hr : PolyTimeLength r) :
     ComputableTidilyInPolyTime (fun x : Word => resource r x.length) encBits encUnary := by
   have hpad : ComputableTidilyInPolyTime (fun x : Word => if x.isEmpty then [false] else x) encBits encBits :=
     ComputableTidilyInPolyTime.bitsIsEmpty.cond (ComputableTidilyInPolyTime.const [false]) ComputableTidilyInPolyTime.id'
   have h := (length_function_pure r hr).comp hpad
   convert h using 1
   funext x
   cases x with
   | nil => simp [resource]
   | cons b x => simp [resource, Nat.max_eq_right (show 1 ≤ x.length+1 by omega)]

end StudentTeacher976.Adaptivity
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
namespace StudentTeacher976.Adaptivity.SemanticTupleStaticLower
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)

def repeatInput (p : ℕ→ℕ) (x : Word) : Word := (List.replicate (p x.length) x).flatten

theorem repeatInput_poly (p : ℕ→ℕ) (hp : PolyTimeLength p) :
    ComputableTidilyInPolyTime (repeatInput p) encBits encBits := by
  have hxs := ComputableTidilyInPolyTime.replicate (length_function_pure p hp)
    ComputableTidilyInPolyTime.id'
  exact ComputableTidilyInPolyTime.bitsFlatten hxs

def poolArgument (s : Word) : Word :=
  tup [field s 0,tup ((TupleCodec.decodeTuple (field s 1)).map fun y =>
    (TupleCodec.decodeTuple y).getD 0 []),[]]

theorem poolArgument_poly : ComputableTidilyInPolyTime poolArgument encBits encBits := by
  have h0 := field_poly 0
  have hl := TupleCodec.decoder_poly.tidy.comp (field_poly 1)
  have hd := TupleCodec.decoder_poly.tidy
  have hc : ComputableTidilyInPolyTime (fun y : Word => (TupleCodec.decodeTuple y).getD 0 []) encBits encBits := by
    exact field_poly 0
  have hm := TupleCodec.encode_poly.comp (hc.map.comp hl)
  unfold poolArgument
  apply TupleCodec.encode_poly.comp
  fun_prop

theorem selected_valid {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (x : Word) (Z : List Word) (h : ∃ w∈Z,ValidWitness W x w) :
    ValidWitness W x ((Z.find? fun w => @decide (ValidWitness W x w) (Classical.propDecidable _)).getD []) := by
  classical
  have hs : (Z.find? (fun w => decide (ValidWitness W x w))).isSome := by
    simpa [List.find?_isSome] using h
  obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp hs
  rw [hw]
  simpa using List.find?_some hw

theorem partial_selector {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (r p : ℕ→ℕ) (hp : PolyTimeLength p)
    (hpos : ∀ n,0<n → 0<p n)
    (hfixed : ∀ n,0<n → p n=resource r (n*p n))
    (q : ℕ→ℕ) (hgame : auxiliaryRelation W r∈ST i (fun _ => 1) q) :
    ∃ F : Word→Word,InFP i F ∧ ∀ x,0<x.length → x∈L → ValidWitness W x (F x) := by
  obtain ⟨_,B,b,hB,hpool⟩ := (one_round_iff_uniform_candidate_pool i (auxiliaryRelation W r) q).mp hgame
  obtain ⟨G,hG,hGs⟩ := uniform_choice_from_supplied_witness_pool i L W
  let H := fun x => B (repeatInput p x)
  have hH : InFP i H := uniform_oracle_function_composition i (repeatInput p) B
    (pure_inFP i _ (repeatInput_poly p hp)) hB
  let A := fun x => poolArgument (tup [x,H x])
  have hA : InFP i A := uniform_oracle_function_composition i _ poolArgument
    (uniform_oracle_input_retention i H hH) (pure_inFP i _ poolArgument_poly)
  refine ⟨fun x => G (A x),uniform_oracle_function_composition i A G hA hG,?_⟩
  intro x hx hxL
  obtain ⟨C,hC,hcount,hbound,y,hy,hRy⟩ := hpool (repeatInput p x)
  have hshape : TupleShape x.length (p x.length) (List.replicate (p x.length) x) := by
    refine ⟨by simp,?_⟩
    intro a ha
    rw [(List.mem_replicate.mp ha).2]
  have hblock := ((raw_block_decoder_complete_specification r).1 _ _ hx
    (hpos x.length hx) (hfixed x.length hx) _ hshape).2
  change (match blockInput r (List.replicate (p x.length) x).flatten with
    | none => y=[]
    | some X => ∃ Y,y=tup Y ∧ TupleRelation W X Y) at hRy
  rw [hblock] at hRy
  obtain ⟨Y,hY,hYR⟩ := hRy
  let Z := C.map fun v => (TupleCodec.decodeTuple v).getD 0 []
  have hv : ValidWitness W x (Y.getD 0 []) := by
    have hk : 0<(List.replicate (p x.length) x).length := by simpa using hpos x.length hx
    have hh := hYR.2.2 0 hk
    rw [List.getD_replicate x (hpos x.length hx)] at hh
    exact hh ((W.represents x).mp hxL)
  have hhit : ∃ w∈Z,ValidWitness W x w := by
    refine ⟨Y.getD 0 [],List.mem_map.mpr ⟨y,hy,?_⟩,hv⟩
    rw [hY,TupleCodec.decode_tup]
  have harg : A x=tup [x,tup Z,[]] := by
    change poolArgument (tup [x,B (repeatInput p x)])=_
    rw [hC]
    simp [poolArgument,field,TupleCodec.decode_tup,Z]
  change ValidWitness W x (G (A x))
  rw [harg,hGs]
  exact selected_valid W x Z hhit

def emptyFlag (x : Word) : Word := [x.isEmpty]
theorem emptyFlag_poly : ComputableTidilyInPolyTime emptyFlag encBits encBits := by
  unfold emptyFlag
  apply ComputableTidilyInPolyTime.bitsCons
  · exact ComputableTidilyInPolyTime.bitsIsEmpty
  · exact ComputableTidilyInPolyTime.const []


end StudentTeacher976.Adaptivity.SemanticTupleStaticLower
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.AuxiliaryStaticClassification
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)

def fit (c : Polynomial ℕ) (s : Word) : Word :=
  ((field s 1) ++ List.replicate (c.eval (field s 0).length) false).take (c.eval (field s 0).length)

theorem fit_poly (c : Polynomial ℕ) : ComputableTidilyInPolyTime (fit c) encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have hn := (ComputableTidilyInPolyTime.unary_eval c).comp (ComputableTidilyInPolyTime.length_bits.comp h0)
  have hz : ComputableTidilyInPolyTime
      (fun s : Word => List.replicate (c.eval (field s 0).length) false) encBits encBits := by
    apply (bits_encList_polyTime encBool).2.tidy.comp
    exact ComputableTidilyInPolyTime.replicate hn (ComputableTidilyInPolyTime.const false)
  have ha := ComputableTidilyInPolyTime.bitsAppend h1 hz
  unfold fit
  fun_prop

theorem fit_length (c : Polynomial ℕ) (x y : Word) :
    (fit c (tup [x,y])).length=c.eval x.length := by
  simp only [fit,field,TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ,
    List.length_take,List.length_append,List.length_replicate]
  exact Nat.min_eq_left (by omega)

theorem fit_eq (c : Polynomial ℕ) (x y : Word) (hy : y.length=c.eval x.length) :
    fit c (tup [x,y])=y := by
  simp only [fit,field,TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ]
  rw [←hy,List.take_left]

theorem raw_selector_of_positive (i : ℕ) (L : Language) (W : WitnessPresentation i L)
    (r : ℕ→ℕ) (hr : PolyTimeLength r) (F : Word→Word) (hF : InFP i F)
    (hFs : ∀ x,x∈L → ValidWitness W x (F x)) :
    ∃ G : Word→Word,InFP i G ∧ ∀ x,auxiliaryRelation W r x (G x) := by
  let J := fun x => fit W.length (tup [x,F x])
  have hJ : InFP i J := uniform_oracle_function_composition i _ (fit W.length)
    (uniform_oracle_input_retention i F hF) (pure_inFP i _ (fit_poly W.length))
  have hJl (x : Word) : (J x).length=W.length.eval x.length := fit_length W.length x (F x)
  have hJs (x : Word) (hx : x∈L) : ValidWitness W x (J x) := by
    change ValidWitness W x (fit W.length (tup [x,F x]))
    rw [fit_eq W.length x (F x) (hFs x hx).1]
    exact hFs x hx
  obtain ⟨E,D,hE,hD,hEs,hDs,hforward,hbackward⟩ := uniform_raw_block_codec_at_exact_fixed_points r hr
  let A := fun x => tup ((D x).getD [])
  have hApoly : ComputableTidilyInPolyTime A encBits encBits := by
    unfold A
    apply TupleCodec.encode_poly.comp
    exact ComputableTidilyInPolyTime.optionGetDWithInput hD (ComputableTidilyInPolyTime.const [])
  obtain ⟨M,hM,hMs⟩ := uniform_oracle_batch_map i J hJ
  refine ⟨fun x => M (A x),uniform_oracle_function_composition i A M (pure_inFP i _ hApoly) hM,?_⟩
  intro x
  change auxiliaryRelation W r x (M (tup ((D x).getD [])))
  rw [hMs,hDs]
  cases hx : blockInput r x with
  | none => simp [auxiliaryRelation,hx,tup]
  | some X =>
    simp only [auxiliaryRelation,hx,Option.getD_some]
    change ∃ Y,tup (X.map J)=tup Y ∧ TupleRelation W X Y
    refine ⟨X.map J,rfl,by simp,?_,?_⟩
    · intro j hj
      have hget : (X.map J).getD j []=J (X.getD j []) := by
        rw [List.getD_eq_getElem _ _ (by simpa using hj),List.getElem_map,List.getD_eq_getElem _ _ hj]
      rw [hget]
      exact hJl _
    · intro j hj hw
      have hget : (X.map J).getD j []=J (X.getD j []) := by
        rw [List.getD_eq_getElem _ _ (by simpa using hj),List.getElem_map,List.getD_eq_getElem _ _ hj]
      rw [hget]
      exact hJs _ ((W.represents _).mpr hw)

theorem single_round_of_positive (i : ℕ) (L : Language) (W : WitnessPresentation i L)
    (r : ℕ→ℕ) (hr : AdmissibleRounds r) (F : Word→Word) (hF : InFP i F)
    (hFs : ∀ x,x∈L → ValidWitness W x (F x)) :
    auxiliaryRelation W r∈ST i (fun _ => 1) (fun _ => 1) := by
  obtain ⟨P,htest,hwidth,huniform,hshape,hwin⟩ := canonical_auxiliary_upper_presentation i L W r hr
  obtain ⟨G,hG,hGs⟩ := raw_selector_of_positive i L W r hr.1 F hF hFs
  have hwrap : ComputableTidilyInPolyTime (fun y : Word => tup [y]) encBits encBits := by
    apply TupleCodec.encode_poly.comp
    fun_prop
  apply (one_round_iff_uniform_candidate_pool i (auxiliaryRelation W r) (fun _ => 1)).mpr
  refine ⟨⟨P⟩,fun x => tup [G x],P.answerBound,uniform_oracle_function_composition i G _ hG
    (pure_inFP i _ hwrap),?_⟩
  intro x
  refine ⟨[G x],rfl,by simp [resource],?_,G x,by simp,hGs x⟩
  intro y hy
  have he : y=G x := by simpa using hy
  subst y
  exact P.bounded x (G x) (hGs x)

theorem positive_of_single_round (i : ℕ) (L : Language) (W : WitnessPresentation i L)
    (r : ℕ→ℕ) (hr : AdmissibleRounds r)
    (q : ℕ→ℕ) (hgame : auxiliaryRelation W r∈ST i (fun _ => 1) q) :
    ∃ F : Word→Word,InFP i F ∧ ∀ x,x∈L → ValidWitness W x (F x) := by
  classical
  obtain ⟨ε,hε,hbound⟩ := hr.2.2.2
  obtain ⟨d,p,m,u,hp,hm,hu,hb,hpm,hmm,huf,hinv,hfix,hunb⟩ :=
    uniformly_invertible_exact_input_size_conversion r hr.1 hr.2.1 ε hε hbound
  have hpos (n : ℕ) (hn : 0<n) : 0<p n := Nat.lt_of_lt_of_le Nat.zero_lt_one (hb n).1
  have hfixed (n : ℕ) (hn : 0<n) : p n=resource r (n*p n) := by
    have hnk : 1≤n*p n := Nat.mul_pos hn (hpos n hn)
    calc
      p n=r (m n) := (hfix n hn).2.1
      _=r (n*p n) := congrArg r (hb n).2.2
      _=resource r (n*p n) := by simp only [resource,Nat.max_eq_right hnk]
  obtain ⟨F,hF,hFs⟩ := SemanticTupleStaticLower.partial_selector W r p hp hpos hfixed q hgame
  let e : Word := if h : []∈L then ((W.represents []).mp h).choose else []
  let G := fun x => if (SemanticTupleStaticLower.emptyFlag x).headD false then e else F x
  have hG : InFP i G := uniform_oracle_function_conditional i SemanticTupleStaticLower.emptyFlag
    (fun _ => e) F (pure_inFP i _ SemanticTupleStaticLower.emptyFlag_poly)
    (pure_inFP i _ (ComputableTidilyInPolyTime.const e)) hF
  refine ⟨G,hG,?_⟩
  intro x hxL
  by_cases hx : x=[]
  · subst x
    have he : ValidWitness W [] e := by
      simp only [e,dif_pos hxL]
      exact ((W.represents []).mp hxL).choose_spec
    simpa only [G,SemanticTupleStaticLower.emptyFlag,List.isEmpty_nil,List.headD_cons,↓reduceIte] using he
  · have hne : x.isEmpty=false := by
      cases x with
      | nil => exact (hx rfl).elim
      | cons a l => rfl
    have hv := hFs x (List.length_pos_iff.mpr hx) hxL
    simpa only [G,SemanticTupleStaticLower.emptyFlag,List.headD_cons,hne,Bool.false_eq_true,↓reduceIte] using hv

theorem classification (i : ℕ) (L : Language) (W : WitnessPresentation i L)
    (r : ℕ→ℕ) (hr : AdmissibleRounds r) :
    (∃ q : ℕ→ℕ,auxiliaryRelation W r∈ST i (fun _ => 1) q) ↔
      ∃ F : Word→Word,InFP i F ∧ ∀ x,x∈L → ValidWitness W x (F x) := by
  constructor
  · rintro ⟨q,hq⟩
    exact positive_of_single_round i L W r hr q hq
  · rintro ⟨F,hF,hFs⟩
    exact ⟨fun _ => 1,single_round_of_positive i L W r hr F hF hFs⟩
end StudentTeacher976.Adaptivity.AuxiliaryStaticClassification
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) (L : Language) (W : WitnessPresentation i L)
    (r : ℕ→ℕ) (hr : AdmissibleRounds r) :
    (∃ q : ℕ→ℕ,auxiliaryRelation W r∈ST i (fun _ => 1) q) ↔
      ∃ F : Word→Word,InFP i F ∧ ∀ x,x∈L → ValidWitness W x (F x) := AuxiliaryStaticClassification.classification i L W r hr
end
