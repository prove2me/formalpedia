-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.bounded_prefix_language_sigma
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T20:05:35.432525+00:00
-- url     : https://prove2.me/submissions/c6e0fb12-24d2-4cea-a71e-85b3c9c6a365

import Definitions.hex_82.hex_3c.Def_StudentTeacher976_Adaptivity_Witness
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Theorems.hex_8a.hex_20.Thm_StudentTeacher976_Adaptivity_witness_presentation_characterization
import Theorems.hex_e2.hex_49.Thm_StudentTeacher976_Adaptivity_delta_decision_iff_uniform_boolean_function
import Theorems.hex_0f.hex_18.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_composition
import Theorems.hex_75.hex_39.Thm_StudentTeacher976_Adaptivity_uniform_oracle_input_retention
import Theorems.hex_9f.hex_56.Thm_StudentTeacher976_Adaptivity_sigma_preimage_under_uniform_function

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
 theorem tup_bound (l : List Word) (B : ℕ) (h : ∀ w ∈ l, w.length ≤ B) :
     (tup l).length ≤ 2*l.length*(B+1) := by
   induction l with
   | nil => simp [tup]
   | cons a l ih =>
     have ha := h a List.mem_cons_self
     have hl := ih (fun w hw => h w (List.mem_cons_of_mem a hw))
     rw [tup_cons_length,List.length_cons]
     nlinarith

end StudentTeacher976.Adaptivity.AdviceEncoding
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
namespace StudentTeacher976.Adaptivity.PrefixViaSigmaPreimage
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)

def Graph (W : Word → Word → Prop) : Language := {s | ∃ x w,s=tup [x,w] ∧ W x w}
private theorem pair_mem (W : Word → Word → Prop) (x w : Word) : tup [x,w]∈Graph W ↔ W x w := by
  constructor
  · rintro ⟨a,b,he,h⟩
    have hd := congrArg TupleCodec.decodeTuple he
    simp only [TupleCodec.decode_tup,List.cons.injEq,and_true] at hd
    obtain ⟨rfl,rfl⟩ := hd
    exact h
  · exact fun h => ⟨x,w,rfl,h⟩

def pairCode (s : Word) : Word := tup [field s 0,field s 1]
def tripleCode (s : Word) : Word := tup [field s 0,field s 1,field s 2]
def payload (u : Word) : Word := (field u 1).take (field (field u 0) 2).length
def argument (u : Word) : Word := tup [field (field u 0) 0,payload u]
def matrix (W : Word → Word → Prop) (s z : Word) : Prop :=
  tripleCode s=s ∧ field s 1=(z.take (field s 2).length).take (field s 1).length ∧
    W (field s 0) (z.take (field s 2).length)
def language (W : Word → Word → Prop) : Language :=
  {s | ∃ z : Word,z.length=s.length ∧ matrix W s z}
def post (v : Word) : Word :=
  [decide (pairCode (field v 0)=field v 0) &&
    decide (tripleCode (field (field v 0) 0)=field (field v 0) 0) &&
    decide (field (field (field v 0) 0) 1=(payload (field v 0)).take
      (field (field (field v 0) 0) 1).length) && (field v 1).headD false]

theorem pairCode_poly : ComputableTidilyInPolyTime pairCode encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  unfold pairCode
  apply TupleCodec.encode_poly.comp
  fun_prop
theorem tripleCode_poly : ComputableTidilyInPolyTime tripleCode encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have h2 := field_poly 2
  unfold tripleCode
  apply TupleCodec.encode_poly.comp
  fun_prop
theorem argument_poly : ComputableTidilyInPolyTime argument encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have h2 := field_poly 2
  unfold argument payload
  apply TupleCodec.encode_poly.comp
  fun_prop
theorem post_poly : ComputableTidilyInPolyTime post encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have h2 := field_poly 2
  have hp := pairCode_poly
  have ht := tripleCode_poly
  unfold post payload
  fun_prop

theorem matrix_efficient (i : ℕ) (W : Word → Word → Prop) (hW : Graph W∈Delta i) :
    Graph (matrix W)∈Delta i := by
  obtain ⟨D,hD,hDs⟩ := (delta_decision_iff_uniform_boolean_function i _).mp hW
  have hDtest (x w : Word) : (D (tup [x,w])).headD false=true ↔ W x w :=
    (hDs _).symm.trans (pair_mem W x w)
  let A := fun s => D (argument s)
  have hA : InFP i A := uniform_oracle_function_composition i argument D (pure_inFP i _ argument_poly) hD
  let C := fun s => post (tup [s,A s])
  have hC : InFP i C := uniform_oracle_function_composition i _ post
    (uniform_oracle_input_retention i A hA) (pure_inFP i _ post_poly)
  apply (delta_decision_iff_uniform_boolean_function i _).mpr
  refine ⟨C,hC,?_⟩
  intro u
  have hs : (C u).headD false=true ↔ pairCode u=u ∧ matrix W (field u 0) (field u 1) := by
    simp only [C,post,A,argument,payload,field,TupleCodec.decode_tup,List.getD_cons_zero,
      List.getD_cons_succ,List.headD_cons,Bool.and_eq_true_iff,decide_eq_true_eq,
      hDtest,matrix,pairCode,tripleCode]
    tauto
  rw [hs]
  constructor
  · rintro ⟨s,z,rfl,h⟩
    simpa [pairCode,field,TupleCodec.decode_tup] using h
  · rintro ⟨he,h⟩
    exact ⟨field u 0,field u 1,he.symm,h⟩

theorem language_sigma (i : ℕ) (W : Word → Word → Prop) (hW : Graph W∈Delta i) :
    language W∈Sigma (i+1) := by
  apply (witness_presentation_characterization i _).mp
  refine ⟨{ length := Polynomial.X
            test := matrix W
            efficient := matrix_efficient i W hW
            represents := ?_ }⟩
  intro s
  simp only [language,Set.mem_setOf_eq,Polynomial.eval_X]

theorem point (W : Word → Word → Prop) (x p : Word) (c : ℕ) :
    tup [x,p,List.replicate c true]∈language W ↔
      ∃ w : Word,w.length=c ∧ p=w.take p.length ∧ W x w := by
  have hlen : c≤(tup [x,p,List.replicate c true]).length := by
    rw [AdviceEncoding.tup_cons_length,AdviceEncoding.tup_cons_length,AdviceEncoding.tup_cons_length]
    simp only [List.length_replicate,tup,List.flatMap_nil,List.length_nil]
    omega
  constructor
  · rintro ⟨z,hz,hm⟩
    let w := z.take c
    have hw : w.length=c := by
      simp only [w,List.length_take,hz]
      exact Nat.min_eq_left hlen
    refine ⟨w,hw,?_⟩
    simpa [matrix,tripleCode,field,TupleCodec.decode_tup,w] using hm.2
  · rintro ⟨w,hw,hp,hW⟩
    let z := w ++ List.replicate ((tup [x,p,List.replicate c true]).length-w.length) false
    have hz : z.length=(tup [x,p,List.replicate c true]).length := by
      simp only [z,List.length_append,List.length_replicate]
      omega
    have ht : z.take c=w := by rw [←hw];exact List.take_left
    refine ⟨z,hz,?_⟩
    simpa [matrix,tripleCode,field,TupleCodec.decode_tup,ht] using And.intro hp hW

def prep (b : Polynomial ℕ) (s : Word) : Word :=
  if pairCode s=s then tup [field s 0,field s 1,List.replicate (b.eval (field s 0).length) true] else [true]

theorem prep_poly (b : Polynomial ℕ) : ComputableTidilyInPolyTime (prep b) encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have hp := pairCode_poly
  have hn := ComputableTidilyInPolyTime.length_bits.comp h0
  have hb := (ComputableTidilyInPolyTime.unary_eval b).comp hn
  have ht := (ComputableTidilyInPolyTime.bitsReplicate true).comp hb
  unfold prep
  apply ComputableTidilyInPolyTime.ite_decide
  · fun_prop
  · exact TupleCodec.encode_poly.comp (h0.cons' (h1.cons' (ht.cons' (ComputableTidilyInPolyTime.const []))))
  · exact ComputableTidilyInPolyTime.const [true]

theorem membership (i : ℕ) (W : Word → Word → Prop) (hW : Graph W∈Delta i)
    (b : Polynomial ℕ) :
    {s | ∃ x p,s=tup [x,p] ∧ ∃ w : Word,w.length=b.eval x.length ∧
      p=w.take p.length ∧ W x w}∈Sigma (i+1) := by
  have hS := sigma_preimage_under_uniform_function i (language W) (language_sigma i W hW)
    (prep b) (pure_inFP i _ (prep_poly b))
  have hbad : [true]∉language W := by
    rintro ⟨z,hz,hm⟩
    have hn : tripleCode [true]≠[true] := by
      intro he
      have hmin : 6≤(tripleCode [true]).length := by
        unfold tripleCode
        rw [AdviceEncoding.tup_cons_length,AdviceEncoding.tup_cons_length,AdviceEncoding.tup_cons_length]
        simp only [tup,List.flatMap_nil,List.length_nil]
        omega
      have hl := congrArg List.length he
      simp only [List.length_cons,List.length_nil] at hl
      omega
    exact hn hm.1
  have heq : (prep b) ⁻¹' language W=
      {s | ∃ x p,s=tup [x,p] ∧ ∃ w : Word,w.length=b.eval x.length ∧
        p=w.take p.length ∧ W x w} := by
    ext s
    constructor
    · intro hs
      change prep b s∈language W at hs
      by_cases hc : pairCode s=s
      · have hp : prep b s=tup [field s 0,field s 1,List.replicate (b.eval (field s 0).length) true] := if_pos hc
        rw [hp] at hs
        exact ⟨field s 0,field s 1,hc.symm,(point W _ _ _).mp hs⟩
      · have hp : prep b s=[true] := if_neg hc
        rw [hp] at hs
        exact False.elim (hbad hs)
    · rintro ⟨x,p,rfl,hw⟩
      change prep b (tup [x,p])∈language W
      have hc : pairCode (tup [x,p])=tup [x,p] := by simp [pairCode,field,TupleCodec.decode_tup]
      rw [prep,if_pos hc]
      simpa only [field,TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ] using
        (point W x p (b.eval x.length)).mpr hw
  rwa [heq] at hS
end StudentTeacher976.Adaptivity.PrefixViaSigmaPreimage
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) (W : Word → Word → Prop)
    (hW : {s | ∃ x w,s=tup [x,w] ∧ W x w}∈Delta i) (b : Polynomial ℕ) :
    {s | ∃ x p,s=tup [x,p] ∧
      ∃ w : Word,w.length=b.eval x.length ∧ p=w.take p.length ∧ W x w}∈StudentTeacher976.Adaptivity.Sigma (i+1) := PrefixViaSigmaPreimage.membership i W hW b
end
