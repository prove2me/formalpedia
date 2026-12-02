-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.two_round_games_force_superpolynomial_answer_pool_failures
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T13:30:13.147649+00:00
-- url     : https://prove2.me/submissions/4c27a345-7728-415f-af51-a165a7e80452

import Definitions.hex_82.hex_3c.Def_StudentTeacher976_Adaptivity_Witness
import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Theorems.hex_e2.hex_49.Thm_StudentTeacher976_Adaptivity_delta_decision_iff_uniform_boolean_function
import Theorems.hex_0f.hex_18.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_composition
import Theorems.hex_79.hex_6b.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_pairing
import Theorems.hex_75.hex_39.Thm_StudentTeacher976_Adaptivity_uniform_oracle_input_retention
import Theorems.hex_4e.hex_a6.Thm_StudentTeacher976_Adaptivity_delta_uniform_guarded_preimage
import Theorems.hex_5c.hex_ed.Thm_StudentTeacher976_Adaptivity_two_round_refinement_characterization
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
import Theorems.hex_00.hex_fc.Thm_StudentTeacher976_Adaptivity_advice_decision_iff_advised_boolean_function
import Theorems.hex_9d.hex_57.Thm_StudentTeacher976_Adaptivity_advised_oracle_function_composition
import Theorems.hex_78.hex_f9.Thm_StudentTeacher976_Adaptivity_advised_oracle_function_pairing
import Theorems.hex_d4.hex_ea.Thm_StudentTeacher976_Adaptivity_sigma_witness_presentation
import Theorems.hex_1f.hex_23.Thm_StudentTeacher976_Adaptivity_advised_oracle_input_retention
import Theorems.hex_ca.hex_ca.Thm_StudentTeacher976_Adaptivity_delta_poly_advised_list_quantification
import Theorems.hex_ec.hex_88.Thm_StudentTeacher976_Adaptivity_advice_decision_nonmembership_iff_superpolynomial_errors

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
namespace StudentTeacher976.Adaptivity.SingleWitnessRefutableTask
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)

def relation {i : ℕ} {L : Language} (W : WitnessPresentation i L) (x y : Word) : Prop :=
  y.length=W.length.eval x.length ∧ (x∈L → W.test x y)
def predicate {i : ℕ} {L : Language} (W : WitnessPresentation i L) (x y z : Word) : Prop :=
  y.length=W.length.eval x.length ∧ (W.test x z → W.test x y)
def triple (s : Word) : Word := tup [field s 0,field s 1,field s 2]
def pairArgument (j : ℕ) (s : Word) : Word := tup [field s 0,field s j]
def post (c : Polynomial ℕ) (u : Word) : Word :=
  [decide (triple (field u 0)=field u 0) &&
    decide ((field (field u 0) 1).length=c.eval (field (field u 0) 0).length) &&
    (!(field (field u 1) 1).headD false || (field (field u 1) 0).headD false)]

theorem pair_mem (V : Word→Word→Prop) (x y : Word) :
    (∃ a b,tup [x,y]=tup [a,b] ∧ V a b) ↔ V x y := by
  constructor
  · rintro ⟨a,b,he,hv⟩
    have hd := congrArg TupleCodec.decodeTuple he
    simp only [TupleCodec.decode_tup,List.cons.injEq,and_true] at hd
    obtain ⟨rfl,rfl⟩ := hd
    exact hv
  · exact fun hv => ⟨x,y,rfl,hv⟩

theorem pairArgument_poly (j : ℕ) : ComputableTidilyInPolyTime (pairArgument j) encBits encBits := by
  have h0 := field_poly 0
  have hj := field_poly j
  unfold pairArgument
  apply TupleCodec.encode_poly.comp
  fun_prop

theorem post_poly (c : Polynomial ℕ) : ComputableTidilyInPolyTime (post c) encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have h2 := field_poly 2
  have ht : ComputableTidilyInPolyTime triple encBits encBits := by
    unfold triple
    apply TupleCodec.encode_poly.comp
    fun_prop
  have hx := h0.comp h0
  have hy := h1.comp h0
  have hc := (ComputableTidilyInPolyTime.unary_eval c).comp
    (ComputableTidilyInPolyTime.length_bits.comp hx)
  have hb : ComputableTidilyInPolyTime (fun w : Word => w.headD false) encBits encBool := by fun_prop
  unfold post
  fun_prop

theorem efficient (i : ℕ) (L : Language) (W : WitnessPresentation i L) :
    {s | ∃ x y z,s=tup [x,y,z] ∧ predicate W x y z}∈Delta i := by
  obtain ⟨D,hD,hDs⟩ := (delta_decision_iff_uniform_boolean_function i _).mp W.efficient
  have hbit (x y : Word) : (D (tup [x,y])).headD false=true ↔ W.test x y :=
    (hDs _).symm.trans (pair_mem W.test x y)
  let A := fun s => D (pairArgument 1 s)
  let B := fun s => D (pairArgument 2 s)
  have hA : InFP i A := uniform_oracle_function_composition i _ D
    (pure_inFP i _ (pairArgument_poly 1)) hD
  have hB : InFP i B := uniform_oracle_function_composition i _ D
    (pure_inFP i _ (pairArgument_poly 2)) hD
  let bits := fun s => tup [A s,B s]
  have hbits : InFP i bits := uniform_oracle_function_pairing i A B hA hB
  let F := fun s => post W.length (tup [s,bits s])
  have hF : InFP i F := uniform_oracle_function_composition i _ (post W.length)
    (uniform_oracle_input_retention i bits hbits) (pure_inFP i _ (post_poly W.length))
  have hFe (x y z : Word) : (F (tup [x,y,z])).headD false=true ↔ predicate W x y z := by
    simp only [F,post,bits,A,B,pairArgument,triple,field,TupleCodec.decode_tup,
      List.getD_cons_zero,List.getD_cons_succ,List.headD_cons,Bool.and_eq_true_iff,
      Bool.or_eq_true_iff,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,decide_eq_true_eq,hbit,predicate]
    tauto
  have hcanon (s : Word) (h : (F s).headD false=true) : triple s=s := by
    simp only [F,post,field,TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ,
      List.headD_cons,Bool.and_eq_true_iff,decide_eq_true_eq] at h
    exact h.1.1
  apply (delta_decision_iff_uniform_boolean_function i _).mpr
  refine ⟨F,hF,?_⟩
  intro s
  constructor
  · rintro ⟨x,y,z,rfl,h⟩
    exact (hFe x y z).mpr h
  · intro h
    have hc := hcanon s h
    refine ⟨field s 0,field s 1,field s 2,hc.symm,?_⟩
    apply (hFe _ _ _).mp
    change (F (triple s)).headD false=true
    rwa [hc]

def default (c : Polynomial ℕ) (x : Word) : Word := List.replicate (c.eval x.length) true

theorem default_length (c : Polynomial ℕ) (x : Word) : (default c x).length=c.eval x.length := by
  simp only [default,List.length_replicate]

theorem default_poly (c : Polynomial ℕ) : ComputableTidilyInPolyTime (default c) encBits encBits := by
  convert (ComputableTidilyInPolyTime.encode encUnary).comp
    ((ComputableTidilyInPolyTime.unary_eval c).comp ComputableTidilyInPolyTime.length_bits) using 1
  funext x
  exact (encUnary_apply _).symm

theorem presentation (i : ℕ) (L : Language) (W : WitnessPresentation i L) :
    ∃ P : RefutablePresentation i (relation W),P.refutationLength=W.length := by
  classical
  have htotal : ∀ x,∃ y,relation W x y := by
    intro x
    by_cases hx : x∈L
    · obtain ⟨y,hy,htest⟩ := (W.represents x).mp hx
      exact ⟨y,hy,fun _ => htest⟩
    · exact ⟨default W.length x,default_length _ _,fun hp => False.elim (hx hp)⟩
  let P : RefutablePresentation i (relation W) :=
    { answerBound := W.length
      refutationLength := W.length
      test := predicate W
      efficient := efficient i L W
      total := htotal
      bounded := fun x y h => h.1.le
      represents := by
        intro x y
        constructor
        · rintro ⟨hy,hxy⟩ z hz
          exact ⟨hy,fun htest => hxy ((W.represents x).mpr ⟨z,hz,htest⟩)⟩
        · intro hall
          refine ⟨(hall (default W.length x) (default_length _ _)).1,?_⟩
          intro hx
          obtain ⟨z,hz,htest⟩ := (W.represents x).mp hx
          exact (hall z hz).2 htest }
  exact ⟨P,rfl⟩
end StudentTeacher976.Adaptivity.SingleWitnessRefutableTask
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.SingleWitnessTwoRoundRefinement
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)
open SingleWitnessRefutableTask

def positiveGuard (c : Polynomial ℕ) (s : Word) : Bool :=
  decide (triple s=s) && decide ((field s 1).length=c.eval (field s 0).length)

theorem positiveGuard_poly (c : Polynomial ℕ) :
    ComputableTidilyInPolyTime (positiveGuard c) encBits encBool := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have h2 := field_poly 2
  have ht : ComputableTidilyInPolyTime triple encBits encBits := by
    unfold triple
    apply TupleCodec.encode_poly.comp
    fun_prop
  have hc := (ComputableTidilyInPolyTime.unary_eval c).comp
    (ComputableTidilyInPolyTime.length_bits.comp h0)
  unfold positiveGuard
  fun_prop

theorem positive_graph (i : ℕ) (L : Language) (W : WitnessPresentation i L) :
    {s | ∃ x y z,s=tup [x,y,z] ∧ ValidWitness W x y}∈Delta i := by
  have h := delta_uniform_guarded_preimage i _ W.efficient (pairArgument 1)
    (pure_inFP i _ (pairArgument_poly 1)) (positiveGuard W.length) (positiveGuard_poly W.length)
  have heq : {s | positiveGuard W.length s=true ∧ pairArgument 1 s∈
        {u | ∃ x y,u=tup [x,y] ∧ W.test x y}}=
      {s | ∃ x y z,s=tup [x,y,z] ∧ ValidWitness W x y} := by
    ext s
    constructor
    · rintro ⟨hg,hw⟩
      have hh : triple s=s ∧ (field s 1).length=W.length.eval (field s 0).length := by
        simpa only [positiveGuard,Bool.and_eq_true_iff,decide_eq_true_eq] using hg
      have htest : W.test (field s 0) (field s 1) := (pair_mem W.test _ _).mp hw
      exact ⟨field s 0,field s 1,field s 2,hh.1.symm,hh.2,htest⟩
    · rintro ⟨x,y,z,rfl,hy,hw⟩
      refine ⟨?_,?_⟩
      · simp only [positiveGuard,triple,field,TupleCodec.decode_tup,List.getD_cons_zero,
          List.getD_cons_succ,hy,decide_true,Bool.true_and]
      · change ∃ a b,pairArgument 1 (tup [x,y,z])=tup [a,b] ∧ W.test a b
        exact ⟨x,y,by simp only [pairArgument,field,TupleCodec.decode_tup,
          List.getD_cons_zero,List.getD_cons_succ],hw⟩
  rwa [heq] at h

theorem upper (i : ℕ) (L : Language) (W : WitnessPresentation i L) :
    relation W∈ST i (fun _ => 2) (fun _ => 1) := by
  obtain ⟨P,hP⟩ := presentation i L W
  apply (two_round_refinement_characterization i (relation W)).mpr
  refine ⟨P,0,(fun x y (_ : Word) => ValidWitness W x y),default W.length,
    pure_inFP i _ (default_poly W.length),positive_graph i L W,?_,?_⟩
  · intro x y z hz hv
    exact ⟨hv.1,fun _ => hv.2⟩
  · intro x hbad
    have hx : x∈L := by
      by_contra hn
      exact hbad ⟨default_length _ _,fun hp => False.elim (hn hp)⟩
    obtain ⟨y,hy,hw⟩ := (W.represents x).mp hx
    exact ⟨y,[],by simp,hy,hw⟩
end StudentTeacher976.Adaptivity.SingleWitnessTwoRoundRefinement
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
namespace StudentTeacher976.Adaptivity.UniversalHonestRefuterContainment
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)
open AdviceComputations (InFPAdvice)
open SingleWitnessRefutableTask

def pairDefault (c : Polynomial ℕ) (x : Word) : Word := tup [x,default c x]
def decisionPost (u : Word) : Word := [(field u 0).headD false || !(field u 1).headD false]

theorem pairDefault_poly (c : Polynomial ℕ) : ComputableTidilyInPolyTime (pairDefault c) encBits encBits := by
  have hd := default_poly c
  have hid : ComputableTidilyInPolyTime (fun x : Word => x) encBits encBits := by fun_prop
  unfold pairDefault
  exact TupleCodec.encode_poly.comp (hid.cons' (hd.cons' (ComputableTidilyInPolyTime.const [])))

theorem decisionPost_poly : ComputableTidilyInPolyTime decisionPost encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have hh : ComputableTidilyInPolyTime (fun w : Word => w.headD false) encBits encBool := by fun_prop
  unfold decisionPost
  fun_prop

theorem witness_language_decidable (i : ℕ) (L : Language) (W : WitnessPresentation i L)
    (hR : {s | ∃ x y,s=tup [x,y] ∧ relation W x y}∈DeltaPoly i) : L∈DeltaPoly i := by
  obtain ⟨A,hA,hAs⟩ := (delta_decision_iff_uniform_boolean_function i _).mp W.efficient
  obtain ⟨B,hB,hBs⟩ := (advice_decision_iff_advised_boolean_function i _).mp hR
  let A' := fun x => A (pairDefault W.length x)
  have hA' : InFP i A' := uniform_oracle_function_composition i _ A
    (pure_inFP i _ (pairDefault_poly W.length)) hA
  let B' := fun x => B (pairDefault W.length x)
  have hB' : InFPAdvice i B' := advised_oracle_function_composition i _ B
    (AdviceFunctionEmbedding.uniform i _ (pure_inFP i _ (pairDefault_poly W.length))) hB
  let bits := fun x => tup [A' x,B' x]
  have hbits : InFPAdvice i bits := advised_oracle_function_pairing i A' B'
    (AdviceFunctionEmbedding.uniform i A' hA') hB'
  let F := fun x => decisionPost (bits x)
  have hF : InFPAdvice i F := advised_oracle_function_composition i bits decisionPost hbits
    (AdviceFunctionEmbedding.uniform i _ (pure_inFP i _ decisionPost_poly))
  have hAe (x : Word) : (A' x).headD false=true ↔ W.test x (default W.length x) :=
    (hAs _).symm.trans (pair_mem W.test x _)
  have hBe (x : Word) : (B' x).headD false=true ↔ relation W x (default W.length x) :=
    (hBs _).symm.trans (pair_mem (relation W) x _)
  apply (advice_decision_iff_advised_boolean_function i L).mpr
  refine ⟨F,hF,?_⟩
  intro x
  have hlogic : ((A' x).headD false || !(B' x).headD false)=true ↔ x∈L := by
    by_cases hx : x∈L
    · by_cases hw : W.test x (default W.length x)
      · have ha := (hAe x).mpr hw
        simp only [ha,Bool.true_or]
        exact iff_of_true True.intro hx
      · have hnr : ¬relation W x (default W.length x) := fun h => hw (h.2 hx)
        have hb : (B' x).headD false=false := Bool.eq_false_iff.mpr (fun h => hnr ((hBe x).mp h))
        simp only [hb,Bool.not_false,Bool.or_true]
        exact iff_of_true True.intro hx
    · have hnw : ¬W.test x (default W.length x) :=
        fun hw => hx ((W.represents x).mpr ⟨_,default_length _ _,hw⟩)
      have ha : (A' x).headD false=false := Bool.eq_false_iff.mpr (fun h => hnw ((hAe x).mp h))
      have hr : relation W x (default W.length x) :=
        ⟨default_length _ _,fun hp => False.elim (hx hp)⟩
      have hb := (hBe x).mpr hr
      simp only [ha,hb,Bool.not_true,Bool.false_or,Bool.false_eq_true]
      exact iff_of_false (by simp) hx
  simpa only [F,decisionPost,bits,field,TupleCodec.decode_tup,List.getD_cons_zero,
    List.getD_cons_succ,List.headD_cons] using hlogic.symm


end StudentTeacher976.Adaptivity.UniversalHonestRefuterContainment
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.TwoRoundPoolHardness
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)
open AdviceComputations (InFPAdvice)
open SingleWitnessRefutableTask

def records (s : Word) : Word :=
  tup ((TupleCodec.decodeTuple (field s 1)).map (fun y => tup [field s 0,y,[]]))

theorem records_poly : ComputableTidilyInPolyTime records encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  unfold records
  apply TupleCodec.encode_poly.comp
  apply ComputableTidilyInPolyTime.mapWithInput
  · exact TupleCodec.decoder_poly.tidy.comp h1
  · apply TupleCodec.encode_poly.comp
    have hx : ComputableTidilyInPolyTime (fun p : Word×Word => field p.1 0)
        (encPair encBits encBits) encBits := h0.comp (by fun_prop)
    fun_prop


end StudentTeacher976.Adaptivity.TwoRoundPoolHardness
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.TwoRoundPoolFailureDensity
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)
open AdviceComputations (InFPAdvice)
open SingleWitnessRefutableTask

theorem recognizer (i : ℕ) (L : Language) (W : WitnessPresentation i L)
    (B : Word→List Word) (hB : InFPAdvice i (fun x => tup (B x))) :
    ∃ D : Word→Word,InFPAdvice i D ∧
      (∀ x,(D x).headD false=true ↔ ∃ y∈B x,ValidWitness W x y) := by
  let A := fun x => (B x).map (fun y => tup [x,y,([] : Word)])
  have hret := advised_oracle_input_retention i (fun x => tup (B x)) hB
  have hmap := advised_oracle_function_composition i _ TwoRoundPoolHardness.records hret
    (AdviceFunctionEmbedding.uniform i _ (pure_inFP i _ TwoRoundPoolHardness.records_poly))
  have hA : InFPAdvice i (fun x => tup (A x)) := by
    simpa only [TwoRoundPoolHardness.records,A,field,TupleCodec.decode_tup,List.getD_cons_zero,
      List.getD_cons_succ] using hmap
  let V : Language := {s | ∃ x y z,s=tup [x,y,z] ∧ ValidWitness W x y}
  have hV : V∈DeltaPoly i := by
    obtain ⟨E,hE,hEs⟩ := (delta_decision_iff_uniform_boolean_function i V).mp
      (SingleWitnessTwoRoundRefinement.positive_graph i L W)
    exact (advice_decision_iff_advised_boolean_function i V).mpr
      ⟨E,AdviceFunctionEmbedding.uniform i E hE,hEs⟩
  have hquant := (delta_poly_advised_list_quantification i V hV A hA).1
  obtain ⟨D,hD,hDs⟩ := (advice_decision_iff_advised_boolean_function i _).mp hquant
  refine ⟨D,hD,?_⟩
  intro x
  rw [←hDs x]
  constructor
  · rintro ⟨s,hs,a,b,c,he,hvalid⟩
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hs
    have hd := congrArg TupleCodec.decodeTuple he
    simp only [TupleCodec.decode_tup,List.cons.injEq,and_true] at hd
    obtain ⟨rfl,rfl,rfl⟩ := hd
    exact ⟨y,hy,hvalid⟩
  · rintro ⟨y,hy,hvalid⟩
    exact ⟨tup [x,y,[]],List.mem_map.mpr ⟨y,hy,rfl⟩,x,y,[],rfl,hvalid⟩

theorem obstruction (i : ℕ) (hardness : ¬StudentTeacher976.Adaptivity.Sigma (i+1)⊆DeltaPoly i) :
    ∃ R : SearchRelation,R∈ST i (fun _ => 2) (fun _ => 1) ∧
      {s | ∃ x y,s=tup [x,y] ∧ R x y}∉DeltaPoly i ∧
      ∀ B : Word→List Word,InFPAdvice i (fun x => tup (B x)) →
        ∀ (p : Polynomial ℕ) (N : ℕ),∃ (n : ℕ) (V : Finset Word),
          0<n ∧ N≤n ∧
          (∀ x∈V,x.length=n ∧ ∀ y∈B x,¬R x y) ∧ p.eval n<V.card := by
  classical
  have hn := hardness
  change ¬(∀ L : Language,L∈StudentTeacher976.Adaptivity.Sigma (i+1) → L∈DeltaPoly i) at hn
  push_neg at hn
  obtain ⟨L,hL,hN⟩ := hn
  obtain ⟨W⟩ := sigma_witness_presentation i L hL
  refine ⟨relation W,SingleWitnessTwoRoundRefinement.upper i L W,?_,?_⟩
  · exact fun h => hN (UniversalHonestRefuterContainment.witness_language_decidable i L W h)
  · intro B hB p N
    obtain ⟨D,hD,hDs⟩ := recognizer i L W B hB
    obtain ⟨n,V,hn,hNn,herrors,hcard⟩ :=
      (advice_decision_nonmembership_iff_superpolynomial_errors i L).mp hN D hD p N
    refine ⟨n,V,hn,hNn,?_,hcard⟩
    intro x hx
    obtain ⟨hlen,herr⟩ := herrors x hx
    have hsound : (D x).headD false=true → x∈L := by
      intro hd
      obtain ⟨y,hy,hw⟩ := (hDs x).mp hd
      exact (W.represents x).mpr ⟨y,hw.1,hw.2⟩
    have hxL : x∈L := by
      by_contra hnL
      apply herr
      exact iff_of_false hnL (fun hd => hnL (hsound hd))
    have hfalse : ¬(D x).headD false=true := by
      intro hd
      exact herr (iff_of_true hxL hd)
    refine ⟨hlen,?_⟩
    intro y hy hR
    exact hfalse ((hDs x).mpr ⟨y,hy,hR.1,hR.2 hxL⟩)
end StudentTeacher976.Adaptivity.TwoRoundPoolFailureDensity
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
theorem solution (i : ℕ) (hardness : ¬StudentTeacher976.Adaptivity.Sigma (i+1)⊆DeltaPoly i) :
    ∃ R : SearchRelation,R∈ST i (fun _ => 2) (fun _ => 1) ∧
      {s | ∃ x y,s=tup [x,y] ∧ R x y}∉DeltaPoly i ∧
      ∀ B : Word→List Word,InFPAdvice i (fun x => tup (B x)) →
        ∀ (p : Polynomial ℕ) (N : ℕ),∃ (n : ℕ) (V : Finset Word),
          0<n ∧ N≤n ∧
          (∀ x∈V,x.length=n ∧ ∀ y∈B x,¬R x y) ∧ p.eval n<V.card  := TwoRoundPoolFailureDensity.obstruction i hardness
end
