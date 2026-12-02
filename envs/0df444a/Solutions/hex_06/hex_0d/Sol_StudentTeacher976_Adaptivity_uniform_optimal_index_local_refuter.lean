-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.uniform_optimal_index_local_refuter
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T12:16:56.765886+00:00
-- url     : https://prove2.me/submissions/6cbb1171-2ae8-4ee6-b5af-77bff1512d64

import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Theorems.hex_fe.hex_66.Thm_StudentTeacher976_Adaptivity_base_oracle_elimination
import Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Theorems.hex_e2.hex_49.Thm_StudentTeacher976_Adaptivity_delta_decision_iff_uniform_boolean_function
import Theorems.hex_0f.hex_18.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_composition
import Theorems.hex_fd.hex_c9.Thm_StudentTeacher976_Adaptivity_clocked_oracle_language_in_next_level
import Theorems.hex_8f.hex_06.Thm_StudentTeacher976_Adaptivity_oracle_false_mem_delta
import Theorems.hex_75.hex_39.Thm_StudentTeacher976_Adaptivity_uniform_oracle_input_retention
import Theorems.hex_79.hex_6b.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_pairing
import Theorems.hex_c0.hex_65.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_conditional
import Theorems.hex_a9.hex_c7.Thm_StudentTeacher976_Adaptivity_next_level_honest_teacher
import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Theorems.hex_4c.hex_3c.Thm_StudentTeacher976_Adaptivity_uniform_fully_refuted_history_certificate_search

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
namespace StudentTeacher976.Adaptivity.OptimalRefuterProgramData
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)

def number (s : Word) (j : ℕ) : ℕ := (field s j).length-1
def decodedHistory (s : Word) : List (List Word) :=
  (TupleCodec.decodeTuple s).map TupleCodec.decodeTuple

def studentCall (u : Word) : Word :=
  tup [field (field u 0) 0,field (field u 0) 1,
    tup ((TupleCodec.decodeTuple (field u 1)).take (number (field u 0) 1))]

def forcedReply (u : Word) : Word :=
  ((decodedHistory (field u 1)).getD (number (field u 0) 1) []).getD (number (field u 0) 2) []

def candidate (u : Word) : Word :=
  (TupleCodec.decodeTuple (field u 1)).getD (number (field u 0) 2) []

def fallbackArgument (s : Word) : Word := tup [field s 0,field s 3]

def gate (r q : ℕ→ℕ) (u : Word) : Word :=
  [((field (field u 1) 0).headD false) &&
    decide (number (field u 0) 1<resource r (field (field u 0) 0).length) &&
    decide (number (field u 0) 2<resource q (field (field u 0) 0).length) &&
    decide (field (field u 0) 3=field (field u 1) 1)]

theorem number_poly (j : ℕ) : ComputableTidilyInPolyTime (fun s : Word => number s j) encBits encUnary := by
  have hl := ComputableTidilyInPolyTime.length_bits.comp (field_poly j)
  unfold number
  exact ComputableTidilyInPolyTime.unary_sub.comp (hl.prod (ComputableTidilyInPolyTime.const 1))

theorem decodedHistory_poly : ComputableTidilyInPolyTime decodedHistory encBits (encList (encList encBits)) := by
  unfold decodedHistory
  exact TupleCodec.decoder_poly.tidy.map.comp TupleCodec.decoder_poly.tidy

theorem studentCall_poly : ComputableTidilyInPolyTime studentCall encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have hx := h0.comp h0
  have ht := h1.comp h0
  have hn := (number_poly 1).comp h0
  have hd := TupleCodec.decoder_poly.tidy.comp h1
  have hp : ComputableTidilyInPolyTime (fun u : Word =>
      (TupleCodec.decodeTuple (field u 1)).take (number (field u 0) 1)) encBits (encList encBits) := by
    fun_prop
  have hh := TupleCodec.encode_poly.comp hp
  unfold studentCall
  exact TupleCodec.encode_poly.comp (hx.cons' (ht.cons' (hh.cons' (ComputableTidilyInPolyTime.const []))))

theorem forcedReply_poly : ComputableTidilyInPolyTime forcedReply encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have hH := decodedHistory_poly.comp h1
  have hrow := (ComputableTidilyInPolyTime.listGetD (encA := encList encBits)
    (encL := encList (encList encBits)) ([] : List Word)).comp (hH.prod ((number_poly 1).comp h0))
  unfold forcedReply
  exact (ComputableTidilyInPolyTime.listGetD (encA := encBits) (encL := encList encBits) ([] : Word)).comp
    (hrow.prod ((number_poly 2).comp h0))

theorem candidate_poly : ComputableTidilyInPolyTime candidate encBits encBits := by
  unfold candidate
  exact (ComputableTidilyInPolyTime.listGetD (encA := encBits) (encL := encList encBits) ([] : Word)).comp
    ((TupleCodec.decoder_poly.tidy.comp (field_poly 1)).prod ((number_poly 2).comp (field_poly 0)))

theorem fallbackArgument_poly : ComputableTidilyInPolyTime fallbackArgument encBits encBits := by
  have h0 := field_poly 0
  have h3 := field_poly 3
  unfold fallbackArgument
  apply TupleCodec.encode_poly.comp
  fun_prop

theorem gate_poly (r q : ℕ→ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q) :
    ComputableTidilyInPolyTime (gate r q) encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have h3 := field_poly 3
  have hx := h0.comp h0
  have ht := (number_poly 1).comp h0
  have hj := (number_poly 2).comp h0
  have hR := (resource_function_pure r hr).comp hx
  have hQ := (resource_function_pure q hq).comp hx
  have hbit := (ComputableTidilyInPolyTime.headD (encA := encBool) (encL := encBits) false).comp (h0.comp h1)
  unfold gate
  fun_prop

theorem number_encoded (x : Word) (t j : ℕ) (y : Word) :
    number (tup [x,List.replicate (t+1) true,List.replicate (j+1) true,y]) 1=t ∧
    number (tup [x,List.replicate (t+1) true,List.replicate (j+1) true,y]) 2=j := by
  simp only [number,field,TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ,
    List.length_replicate,Nat.add_sub_cancel,and_self]

theorem decodedHistory_encoded (H : List (List Word)) : decodedHistory (tup (H.map tup))=H := by
  simp [decodedHistory,TupleCodec.decode_tup,List.map_map,Function.comp_def]
end StudentTeacher976.Adaptivity.OptimalRefuterProgramData
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.SequentialNextLevelLift
open QAdvFew.PoQOracle Turing.MultiTapeTM

theorem sigma_lift (i : ℕ) {L : Language} (hL : L∈Sigma i) : L∈Sigma (i+1) := by
  classical
  let O : Oracle := fun x => decide (x∈L)
  have hO : {x | O x=true}∈Sigma i := by simpa [O] using hL
  obtain ⟨F,hF,hFs⟩ := (delta_decision_iff_uniform_boolean_function i _).mp (oracle_false_mem_delta i O hO)
  let G := fun s => [!(F s).headD false]
  have hg : ComputableTidilyInPolyTime (fun s : Word => [!s.headD false]) encBits encBits := by fun_prop
  have hG : InFP i G := uniform_oracle_function_composition i F _ hF (pure_inFP i _ hg)
  have hd : L∈Delta i := by
    apply (delta_decision_iff_uniform_boolean_function i _).mpr
    refine ⟨G,hG,?_⟩
    intro x
    have hx : (F x).headD false=true ↔ x∉L := by simpa [O] using (hFs x).symm
    simp only [G,List.headD_cons,Bool.not_eq_true',Bool.eq_false_iff,ne_eq]
    exact not_not.symm.trans (not_congr hx).symm
  obtain ⟨A,M,p,hA,ht,he⟩ := hd
  have hh := clocked_oracle_language_in_next_level i A hA M p
  have heq : L={x : Word | M.result A x (p.eval x.length)=some true} := Set.ext he
  rwa [←heq] at hh

theorem inFP_lift (i : ℕ) {F : Word → Word} (hF : InFP i F) : InFP (i+1) F := by
  obtain ⟨O,M,p,hO,hm⟩ := hF
  exact ⟨O,M,p,sigma_lift i hO,hm⟩

theorem delta_lift (i : ℕ) {L : Language} (hL : L∈Delta i) : L∈Delta (i+1) := by
  obtain ⟨O,M,p,hO,ht,he⟩ := hL
  exact ⟨O,M,p,sigma_lift i hO,ht,he⟩
end StudentTeacher976.Adaptivity.SequentialNextLevelLift
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.OptimalRefuterUniform
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)
open OptimalRefuterProgramData

theorem program (i : ℕ) (r q : ℕ→ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : UniformStudent i f)
    (E : Word→List (List Word)) (D G F0 : Word→Word)
    (hE : InFP 0 (fun z => tup ((E z).map tup)))
    (hD : InFP (i+1) D) (hG : InFP (i+1) G) (hF0 : InFP (i+1) F0) :
    ∃ (Z : Word→ℕ→ℕ→Word→Word) (T : Word→Word),InFP (i+1) T ∧
      (∀ x t j y,T (tup [x,List.replicate (t+1) true,List.replicate (j+1) true,y])=Z x t j y) ∧
      ∀ x t j y,Z x t j y=
        if (D x).headD false=true ∧ t<resource r x.length ∧ j<resource q x.length ∧
          y=(f x t ((E (G x)).take t)).getD j []
        then (((E (G x)).getD t []).getD j []) else F0 (tup [x,y]) := by
  obtain ⟨S,hS,hSs⟩ := hf
  have hS' := SequentialNextLevelLift.inFP_lift i hS
  let J := fun x => tup ((E (G x)).map tup)
  have hJ : InFP (i+1) J := uniform_oracle_function_composition (i+1) G _ hG
    (pure_inFP (i+1) _ (inFP_zero_pure hE))
  let Jx := fun s => J (field s 0)
  have hJx : InFP (i+1) Jx := uniform_oracle_function_composition (i+1) _ J
    (pure_inFP (i+1) _ (field_poly 0)) hJ
  let context := fun s => tup [s,Jx s]
  have hcontext : InFP (i+1) context := uniform_oracle_input_retention (i+1) Jx hJx
  let calls := fun s => S (studentCall (context s))
  have hcalls : InFP (i+1) calls := uniform_oracle_function_composition (i+1) _ S
    (uniform_oracle_function_composition (i+1) context studentCall hcontext
      (pure_inFP (i+1) _ studentCall_poly)) hS'
  let Y := fun s => candidate (tup [s,calls s])
  have hY : InFP (i+1) Y := uniform_oracle_function_composition (i+1) _ candidate
    (uniform_oracle_input_retention (i+1) calls hcalls) (pure_inFP (i+1) _ candidate_poly)
  let A := fun s => forcedReply (context s)
  have hA : InFP (i+1) A := uniform_oracle_function_composition (i+1) context forcedReply
    hcontext (pure_inFP (i+1) _ forcedReply_poly)
  let Dx := fun s => D (field s 0)
  have hDx : InFP (i+1) Dx := uniform_oracle_function_composition (i+1) _ D
    (pure_inFP (i+1) _ (field_poly 0)) hD
  let bits := fun s => tup [Dx s,Y s]
  have hbits : InFP (i+1) bits := uniform_oracle_function_pairing (i+1) Dx Y hDx hY
  let C := fun s => gate r q (tup [s,bits s])
  have hC : InFP (i+1) C := uniform_oracle_function_composition (i+1) _ (gate r q)
    (uniform_oracle_input_retention (i+1) bits hbits) (pure_inFP (i+1) _ (gate_poly r q hr hq))
  let B := fun s => F0 (fallbackArgument s)
  have hB : InFP (i+1) B := uniform_oracle_function_composition (i+1) fallbackArgument F0
    (pure_inFP (i+1) _ fallbackArgument_poly) hF0
  let T := fun s => if (C s).headD false then A s else B s
  have hT : InFP (i+1) T := uniform_oracle_function_conditional (i+1) C A B hC hA hB
  let Z := fun x t j y => T (tup [x,List.replicate (t+1) true,List.replicate (j+1) true,y])
  have hcall (x : Word) (t j : ℕ) (y : Word) :
      studentCall (context (tup [x,List.replicate (t+1) true,List.replicate (j+1) true,y]))=
      tup [x,List.replicate (t+1) true,tup (((E (G x)).take t).map tup)] := by
    simp only [studentCall,context,Jx,J,field,TupleCodec.decode_tup,List.getD_cons_zero,
      List.getD_cons_succ,number,List.length_replicate,Nat.add_sub_cancel]
    rw [←List.map_take]
  have hYe (x : Word) (t j : ℕ) (y : Word) :
      Y (tup [x,List.replicate (t+1) true,List.replicate (j+1) true,y])=
      (f x t ((E (G x)).take t)).getD j [] := by
    dsimp only [Y,calls]
    rw [hcall,hSs]
    simp only [candidate,number,field,TupleCodec.decode_tup,List.getD_cons_zero,
      List.getD_cons_succ,List.length_replicate,Nat.add_sub_cancel]
  have hAe (x : Word) (t j : ℕ) (y : Word) :
      A (tup [x,List.replicate (t+1) true,List.replicate (j+1) true,y])=
      ((E (G x)).getD t []).getD j [] := by
    simp only [A,forcedReply,context,Jx,J,field,TupleCodec.decode_tup,List.getD_cons_zero,
      List.getD_cons_succ,number,List.length_replicate,Nat.add_sub_cancel,decodedHistory_encoded]
  have hCe (x : Word) (t j : ℕ) (y : Word) :
      (C (tup [x,List.replicate (t+1) true,List.replicate (j+1) true,y])).headD false=
      ((D x).headD false && decide (t<resource r x.length) &&
        decide (j<resource q x.length) && decide (y=(f x t ((E (G x)).take t)).getD j [])) := by
    simp only [C,gate,bits,Dx,hYe,field,TupleCodec.decode_tup,List.getD_cons_zero,
      List.getD_cons_succ,List.headD_cons,number,List.length_replicate,Nat.add_sub_cancel]
  refine ⟨Z,T,hT,fun _ _ _ _ => rfl,?_⟩
  intro x t j y
  change (if (C (tup [x,List.replicate (t+1) true,List.replicate (j+1) true,y])).headD false then
    A (tup [x,List.replicate (t+1) true,List.replicate (j+1) true,y]) else
    B (tup [x,List.replicate (t+1) true,List.replicate (j+1) true,y]))=_
  rw [hCe,hAe]
  simp only [B,fallbackArgument,field,TupleCodec.decode_tup,List.getD_cons_zero,
    List.getD_cons_succ,Bool.and_eq_true_iff,decide_eq_true_eq,and_assoc]
end StudentTeacher976.Adaptivity.OptimalRefuterUniform
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.FiniteHonestTeacherExtension
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)

def singletonArgument (s : Word) : Word := tup [field s 0,tup [field s 1]]
theorem singletonArgument_poly : ComputableTidilyInPolyTime singletonArgument encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have hs : ComputableTidilyInPolyTime (fun s : Word => tup [field s 1]) encBits encBits :=
    TupleCodec.encode_poly.comp (h1.cons' (ComputableTidilyInPolyTime.const []))
  unfold singletonArgument
  exact TupleCodec.encode_poly.comp (h0.cons' (hs.cons' (ComputableTidilyInPolyTime.const [])))

theorem pointwise_refuter (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R) :
    ∃ F : Word→Word,InFP (i+1) F ∧ ∀ x y,
      (F (tup [x,y])).length=P.refutationLength.eval x.length ∧
      (P.test x y (F (tup [x,y])) → R x y) := by
  obtain ⟨teacher,T,hT,hTs,hlegal,hhonest⟩ := next_level_honest_teacher i R P
  let F := fun s => field (T (singletonArgument s)) 0
  have hF : InFP (i+1) F := uniform_oracle_function_composition (i+1) _ _
    (uniform_oracle_function_composition (i+1) singletonArgument T
      (pure_inFP (i+1) _ singletonArgument_poly) hT)
    (pure_inFP (i+1) _ (field_poly 0))
  have he (x y : Word) : F (tup [x,y])=(teacher x [y]).getD 0 [] := by
    simp only [F,singletonArgument,field,TupleCodec.decode_tup,List.getD_cons_zero,
      List.getD_cons_succ,hTs]
  refine ⟨F,hF,?_⟩
  intro x y
  rw [he]
  have hlen := (hlegal x [y]).1
  refine ⟨(hlegal x [y]).2 _ ?_,?_⟩
  · rw [List.getD_eq_getElem _ _ (by rw [hlen];simp)]
    exact List.getElem_mem _
  · intro hp
    obtain ⟨v,hv,hR⟩ := hhonest x [y] ⟨0,by simp,by simpa only [List.getD_cons_zero] using hp⟩
    simpa only [List.mem_singleton.mp hv] using hR


end StudentTeacher976.Adaptivity.FiniteHonestTeacherExtension
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.FiniteTeacherConstraintData
open QAdvFew.PoQOracle
open AdviceTeacherData (field)

def argument (x : Word) (t : ℕ) (H : List (List Word)) (C : List Word) : Word :=
  tup [x,List.replicate (t+1) true,tup (H.map tup),tup C]

theorem argument_inj (x a : Word) (t u : ℕ) (H K : List (List Word)) (C D : List Word)
    (h : argument x t H C=argument a u K D) : x=a ∧ t=u ∧ H=K ∧ C=D := by
  have hd := congrArg TupleCodec.decodeTuple h
  simp only [argument,TupleCodec.decode_tup,List.cons.injEq,and_true] at hd
  obtain ⟨hx,hn,hH,hC⟩ := hd
  have ht := congrArg List.length hn
  simp only [List.length_replicate] at ht
  have hh := congrArg (fun w => (TupleCodec.decodeTuple w).map TupleCodec.decodeTuple) hH
  simp only [TupleCodec.decode_tup,List.map_map,Function.comp_def,List.map_id_fun] at hh
  have hc := congrArg TupleCodec.decodeTuple hC
  simp only [TupleCodec.decode_tup] at hc
  exact ⟨hx,by omega,by simpa using hh,hc⟩

def indexed (f : Student) (q : ℕ→ℕ) (x : Word) (t : ℕ) (H : List (List Word)) : List Word :=
  (List.range (resource q x.length)).map fun j => (f x t H).getD j []

theorem indexed_length (f : Student) (q : ℕ→ℕ) (x : Word) (t : ℕ) (H : List (List Word)) :
    (indexed f q x t H).length=resource q x.length := by simp [indexed]

theorem indexed_get (f : Student) (q : ℕ→ℕ) (x : Word) (t : ℕ) (H : List (List Word))
    (j : ℕ) (hj : j<resource q x.length) :
    (indexed f q x t H).getD j []=(f x t H).getD j [] := by
  rw [List.getD_eq_getElem _ _ (by simpa only [indexed_length] using hj)]
  simp only [indexed,List.getElem_map,List.getElem_range]

def tableValue (H : List (List Word)) (s : Word) : List Word :=
  H.getD ((field s 1).length-1) []

theorem tableValue_argument (H : List (List Word)) (x : Word) (t : ℕ)
    (K : List (List Word)) (C : List Word) : tableValue H (argument x t K C)=H.getD t [] := by
  simp only [tableValue,argument,field,TupleCodec.decode_tup,List.getD_cons_succ,
    List.getD_cons_zero,List.length_replicate,Nat.add_sub_cancel]
end StudentTeacher976.Adaptivity.FiniteTeacherConstraintData
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.CausalUniversalCharacterization

abbrev Teacher := Word → ℕ → List (List Word) → List Word

def run (teacher : Teacher) (x : Word) : ℕ → List (List Word)
  | 0 => []
  | t+1 => let H := run teacher x t; H ++ [teacher x t H]

theorem run_length (teacher : Teacher) (x : Word) (t : ℕ) :
    (run teacher x t).length=t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [run,List.length_append,List.length_cons,List.length_nil,ih]

theorem run_take (teacher : Teacher) (x : Word) (s t : ℕ) (hst : s≤t) :
    (run teacher x t).take s=run teacher x s := by
  induction t with
  | zero =>
    have hs : s=0 := by omega
    subst s
    rfl
  | succ t ih =>
    by_cases hs : s=t+1
    · subst s
      exact List.take_of_length_le (by rw [run_length])
    · rw [run,List.take_append_of_le_length (by rw [run_length];omega)]
      exact ih (by omega)

theorem run_get (teacher : Teacher) (x : Word) (s t : ℕ) (hst : s<t) :
    (run teacher x t).getD s []=teacher x s (run teacher x s) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hs : s=t
    · subst s
      rw [run,List.getD_append_right _ _ _ _ (by rw [run_length])]
      simp only [run_length,Nat.sub_self,List.getD_cons_zero]
    · rw [run,List.getD_append _ _ _ _ (by rw [run_length];omega)]
      exact ih (by omega)

theorem run_eq_rec (teacher : Teacher) (x : Word) :
    run teacher x=Nat.rec [] (fun t past => past ++ [teacher x t past]) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simpa only [run,ih]

theorem run_shape {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (q : ℕ→ℕ) (teacher : Teacher)
    (hlegal : ∀ x t H,(teacher x t H).length=resource q x.length ∧
      ∀ z∈teacher x t H,z.length=P.refutationLength.eval x.length)
    (x : Word) (t : ℕ) :
    HistoryShape t (resource q x.length) (P.refutationLength.eval x.length) (run teacher x t) := by
  induction t with
  | zero => exact ⟨rfl,by simp [run]⟩
  | succ t ih =>
    refine ⟨run_length teacher x _,?_⟩
    intro B hB
    rcases List.mem_append.mp hB with hp | hn
    · exact ih.2 B hp
    · have he : B=teacher x t (run teacher x t) := by simpa only [List.mem_singleton] using hn
      rw [he]
      exact hlegal x t _

end StudentTeacher976.Adaptivity.CausalUniversalCharacterization
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.IndexLocalTeacherData
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)
open FiniteTeacherConstraintData

abbrev Refuter := Word→ℕ→ℕ→Word→Word
def indexHistory (j : ℕ) : List (List Word) := [[List.replicate (j+1) true]]
def record (x : Word) (t j : ℕ) (y : Word) : Word := argument x t (indexHistory j) [y]
def value (H : List (List Word)) (s : Word) : List Word :=
  [((H.getD ((field s 1).length-1) []).getD
    ((field (field (field s 2) 0) 0).length-1) [])]

theorem value_record (H : List (List Word)) (x : Word) (t j : ℕ) (y : Word) :
    value H (record x t j y)=[(H.getD t []).getD j []] := by
  simp only [value,record,argument,indexHistory,List.map_cons,List.map_nil,field,
    TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ,List.length_replicate,
    Nat.add_sub_cancel]

def adapt (s : Word) : Word :=
  tup [field s 0,field s 1,tup [tup [field s 2]],tup [field s 3]]
theorem adapt_poly : ComputableTidilyInPolyTime adapt encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have h2 := field_poly 2
  have h3 := field_poly 3
  have hinner : ComputableTidilyInPolyTime (fun s : Word => tup [field s 2]) encBits encBits :=
    TupleCodec.encode_poly.comp (h2.cons' (ComputableTidilyInPolyTime.const []))
  have hindex : ComputableTidilyInPolyTime (fun s : Word => tup [tup [field s 2]]) encBits encBits :=
    TupleCodec.encode_poly.comp (hinner.cons' (ComputableTidilyInPolyTime.const []))
  have hC : ComputableTidilyInPolyTime (fun s : Word => tup [field s 3]) encBits encBits :=
    TupleCodec.encode_poly.comp (h3.cons' (ComputableTidilyInPolyTime.const []))
  unfold adapt
  exact TupleCodec.encode_poly.comp (h0.cons' (h1.cons' (hindex.cons' (hC.cons'
    (ComputableTidilyInPolyTime.const [])))))

theorem adapt_encoded (x : Word) (t j : ℕ) (y : Word) :
    adapt (tup [x,List.replicate (t+1) true,List.replicate (j+1) true,y])=record x t j y := by
  simp only [adapt,record,argument,indexHistory,List.map_cons,List.map_nil,field,
    TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ]

def batch (Z : Refuter) (f : Student) (q : ℕ→ℕ)
    (x : Word) (t : ℕ) (H : List (List Word)) : List Word :=
  (List.range (resource q x.length)).map fun j => Z x t j ((f x t H).getD j [])

theorem batch_length (Z : Refuter) (f : Student) (q : ℕ→ℕ)
    (x : Word) (t : ℕ) (H : List (List Word)) :
    (batch Z f q x t H).length=resource q x.length := by simp only [batch,List.length_map,List.length_range]

theorem batch_get (Z : Refuter) (f : Student) (q : ℕ→ℕ)
    (x : Word) (t : ℕ) (H : List (List Word)) (j : ℕ) (hj : j<resource q x.length) :
    (batch Z f q x t H).getD j []=Z x t j ((f x t H).getD j []) := by
  rw [List.getD_eq_getElem _ _ (by simpa only [batch_length] using hj)]
  simp only [batch,List.getElem_map,List.getElem_range]

theorem batch_legal {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (Z : Refuter) (hZ : ∀ x t j y,(Z x t j y).length=P.refutationLength.eval x.length)
    (f : Student) (q : ℕ→ℕ) (x : Word) (t : ℕ) (H : List (List Word)) :
    (batch Z f q x t H).length=resource q x.length ∧
      ∀ z∈batch Z f q x t H,z.length=P.refutationLength.eval x.length := by
  refine ⟨batch_length Z f q x t H,?_⟩
  intro z hz
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
  exact hZ x t j _
end StudentTeacher976.Adaptivity.IndexLocalTeacherData
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.GlobalOptimalRefuter
open QAdvFew.PoQOracle
open CausalUniversalCharacterization IndexLocalTeacherData

theorem optimal (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ→ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : UniformStudent i f)
    (hcount : ∀ (x : Word) (t : ℕ) (H : List (List Word)),t<resource r x.length →
      HistoryShape t (resource q x.length) (P.refutationLength.eval x.length) H →
      (f x t H).length=resource q x.length) :
    ∃ (Z : Word→ℕ→ℕ→Word→Word) (T : Word→Word),InFP (i+1) T ∧
      (∀ x t j y,T (tup [x,List.replicate (t+1) true,List.replicate (j+1) true,y])=Z x t j y) ∧
      (∀ x t j y,(Z x t j y).length=P.refutationLength.eval x.length ∧
        (P.test x y (Z x t j y) → R x y)) ∧
      ∀ x,
        (∀ H : List (List Word),
          HistoryShape (resource r x.length) (resource q x.length) (P.refutationLength.eval x.length) H →
          ∃ t,t<resource r x.length ∧ ∃ j,j<resource q x.length ∧
            P.test x ((f x t (H.take t)).getD j []) ((H.getD t []).getD j [])) ↔
        (let H : ℕ→List (List Word) := Nat.rec []
          (fun t past => past ++ [(List.range (resource q x.length)).map
            (fun j => Z x t j ((f x t past).getD j []))])
        ∃ t,t<resource r x.length ∧ ∃ j,j<resource q x.length ∧
          R x ((f x t (H t)).getD j [])) := by
  classical
  obtain ⟨b,E,V,D,G,hE,hV,hD,hG,hVs,hcomplete,hDG⟩ :=
    uniform_fully_refuted_history_certificate_search i P.test P.efficient P.refutationLength
      r q hr hq f hf hcount
  obtain ⟨F0,hF0,hF0s⟩ := FiniteHonestTeacherExtension.pointwise_refuter i P
  obtain ⟨Z,T,hT,hTs,hpolicy⟩ := OptimalRefuterUniform.program i r q hr hq f hf E D G F0 hE hD hG hF0
  have hgood (x : Word) (hx : (D x).headD false=true) :
      HistoryShape (resource r x.length) (resource q x.length) (P.refutationLength.eval x.length) (E (G x)) ∧
      ∀ t,t<resource r x.length → ∀ j,j<resource q x.length →
        ¬P.test x ((f x t ((E (G x)).take t)).getD j []) (((E (G x)).getD t []).getD j []) :=
    (hVs x (G x)).mp ((hDG x).2.2 hx)
  have hZ : ∀ x t j y,(Z x t j y).length=P.refutationLength.eval x.length ∧
      (P.test x y (Z x t j y) → R x y) := by
    intro x t j y
    rw [hpolicy]
    by_cases hc : (D x).headD false=true ∧ t<resource r x.length ∧ j<resource q x.length ∧
        y=(f x t ((E (G x)).take t)).getD j []
    · rw [if_pos hc]
      obtain ⟨hH,hbad⟩ := hgood x hc.1
      have htH : t<(E (G x)).length := by rw [hH.1];exact hc.2.1
      have hs := hH.2 ((E (G x)).getD t []) (by
        rw [List.getD_eq_getElem _ _ htH]
        exact List.getElem_mem _)
      refine ⟨hs.2 _ ?_,?_⟩
      · rw [List.getD_eq_getElem ((E (G x)).getD t []) [] (by rw [hs.1];exact hc.2.2.1)]
        exact List.getElem_mem _
      · intro hp
        rw [hc.2.2.2] at hp
        exact False.elim (hbad t hc.2.1 j hc.2.2.1 hp)
    · rw [if_neg hc]
      exact hF0s x y
  have hrec (x : Word) (t : ℕ) : run (batch Z f q) x t=Nat.rec []
      (fun u past => past ++ [batch Z f q x u past]) t := congrFun (run_eq_rec (batch Z f q) x) t
  refine ⟨Z,T,hT,hTs,hZ,?_⟩
  intro x
  constructor
  · intro hlocal
    change ∃ t,t<resource r x.length ∧ ∃ j,j<resource q x.length ∧
      R x ((f x t (Nat.rec (motive := fun _ : ℕ => List (List Word)) []
        (fun u past => past ++ [batch Z f q x u past]) t)).getD j [])
    simp only [←hrec]
    obtain ⟨t,ht,j,hj,hp⟩ := hlocal (run (batch Z f q) x (resource r x.length))
      (run_shape P q (batch Z f q) (batch_legal P Z (fun a t j y => (hZ a t j y).1) f q) x _)
    rw [run_take _ x t _ ht.le,run_get _ x t _ ht,batch_get Z f q x t _ j hj] at hp
    exact ⟨t,ht,j,hj,(hZ x t j _).2 hp⟩
  · intro hsuccess
    by_contra hfail
    have hex : ∃ H : List (List Word),
        HistoryShape (resource r x.length) (resource q x.length) (P.refutationLength.eval x.length) H ∧
        ∀ t,t<resource r x.length → ∀ j,j<resource q x.length →
          ¬P.test x ((f x t (H.take t)).getD j []) ((H.getD t []).getD j []) := by
      push_neg at hfail
      exact hfail
    have hDx : (D x).headD false=true := (hDG x).2.1.mpr hex
    obtain ⟨hH,hbad⟩ := hgood x hDx
    have hforced (t j : ℕ) (ht : t<resource r x.length) (hj : j<resource q x.length) :
        Z x t j ((f x t ((E (G x)).take t)).getD j [])=((E (G x)).getD t []).getD j [] := by
      rw [hpolicy,if_pos ⟨hDx,ht,hj,rfl⟩]
    have hbatch (t : ℕ) (ht : t<resource r x.length) :
        batch Z f q x t ((E (G x)).take t)=(E (G x)).getD t [] := by
      have htH : t<(E (G x)).length := by rwa [hH.1]
      have hs := hH.2 ((E (G x)).getD t []) (by
        rw [List.getD_eq_getElem _ _ htH]
        exact List.getElem_mem _)
      apply List.ext_getElem
      · rw [batch_length,hs.1]
      · intro j hj1 hj2
        have hj : j<resource q x.length := by rwa [batch_length] at hj1
        have he : (batch Z f q x t ((E (G x)).take t)).getD j []=((E (G x)).getD t []).getD j [] :=
          (batch_get Z f q x t _ j hj).trans (hforced t j ht hj)
        simpa only [List.getD_eq_getElem _ _ hj1,List.getD_eq_getElem _ _ hj2] using he
    have hrun : ∀ t,t≤resource r x.length → run (batch Z f q) x t=(E (G x)).take t := by
      intro t ht
      induction t with
      | zero => rfl
      | succ t ih =>
        have hlt : t<resource r x.length := by omega
        have htH : t<(E (G x)).length := by rwa [hH.1]
        rw [run,ih (by omega),hbatch t hlt,List.take_succ_eq_append_getElem htH,
          List.getD_eq_getElem _ _ htH]
    obtain ⟨t,ht,j,hj,hR⟩ := hsuccess
    change R x ((f x t (Nat.rec (motive := fun _ : ℕ => List (List Word)) []
      (fun u past => past ++ [batch Z f q x u past]) t)).getD j []) at hR
    rw [←hrec x t,hrun t ht.le] at hR
    have htH : t<(E (G x)).length := by rwa [hH.1]
    have hs := hH.2 ((E (G x)).getD t []) (by
      rw [List.getD_eq_getElem _ _ htH]
      exact List.getElem_mem _)
    have hz : (((E (G x)).getD t []).getD j []).length=P.refutationLength.eval x.length := by
      apply hs.2
      rw [List.getD_eq_getElem ((E (G x)).getD t []) [] (by rw [hs.1];exact hj)]
      exact List.getElem_mem _
    exact hbad t ht j hj ((P.represents x _).mp hR _ hz)
end StudentTeacher976.Adaptivity.GlobalOptimalRefuter
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ→ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : UniformStudent i f)
    (hcount : ∀ (x : Word) (t : ℕ) (H : List (List Word)),t<resource r x.length →
      HistoryShape t (resource q x.length) (P.refutationLength.eval x.length) H →
      (f x t H).length=resource q x.length) :
    ∃ (Z : Word→ℕ→ℕ→Word→Word) (T : Word→Word),InFP (i+1) T ∧
      (∀ x t j y,T (tup [x,List.replicate (t+1) true,List.replicate (j+1) true,y])=Z x t j y) ∧
      (∀ x t j y,(Z x t j y).length=P.refutationLength.eval x.length ∧
        (P.test x y (Z x t j y) → R x y)) ∧
      ∀ x,
        (∀ H : List (List Word),
          HistoryShape (resource r x.length) (resource q x.length) (P.refutationLength.eval x.length) H →
          ∃ t,t<resource r x.length ∧ ∃ j,j<resource q x.length ∧
            P.test x ((f x t (H.take t)).getD j []) ((H.getD t []).getD j [])) ↔
        (let H : ℕ→List (List Word) := Nat.rec []
          (fun t past => past ++ [(List.range (resource q x.length)).map
            (fun j => Z x t j ((f x t past).getD j []))])
        ∃ t,t<resource r x.length ∧ ∃ j,j<resource q x.length ∧
          R x ((f x t (H t)).getD j [])) := GlobalOptimalRefuter.optimal i P r q hr hq f hf hcount
end
