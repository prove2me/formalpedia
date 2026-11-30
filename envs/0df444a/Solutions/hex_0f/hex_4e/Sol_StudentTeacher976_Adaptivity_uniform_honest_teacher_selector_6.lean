-- Prove2me | solution 6 for StudentTeacher976.Adaptivity.uniform_honest_teacher_selector
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T16:59:52.971583+00:00
-- url     : https://prove2.me/submissions/34e88bad-658e-4147-a164-3622d991d014

import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Theorems.hex_17.hex_b0.Thm_StudentTeacher976_Adaptivity_uniform_causal_teachers_have_unbounded_contract_failure_lengths
import Theorems.hex_0f.hex_18.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_composition
import Theorems.hex_8c.hex_38.Thm_StudentTeacher976_Adaptivity_uniform_oracle_batch_map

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
namespace StudentTeacher976.Adaptivity.UniformBatchTeacherViaObstruction
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)
def singletonArgument (s : Word) : Word := tup [field s 0,tup [field s 1]]
theorem singletonArgument_poly : ComputableTidilyInPolyTime singletonArgument encBits encBits := by
  unfold singletonArgument
  exact TupleCodec.encode_poly.comp ((field_poly 0).cons'
    ((TupleCodec.encode_poly.comp ((field_poly 1).cons' (ComputableTidilyInPolyTime.const []))).cons'
      (ComputableTidilyInPolyTime.const [])))
def batchInput (s : Word) : Word :=
  tup ((TupleCodec.decodeTuple (field s 3)).map fun y => tup [field s 0,y])
theorem batchInput_poly : ComputableTidilyInPolyTime batchInput encBits encBits := by
  have hc := TupleCodec.decoder_poly.tidy.comp (field_poly 3)
  have hxy : ComputableTidilyInPolyTime (fun p : Word × Word => tup [field p.1 0,p.2])
      (encPair encBits encBits) encBits := by
    apply TupleCodec.encode_poly.comp
    exact ((field_poly 0).comp (ComputableTidilyInPolyTime.fst encBits encBits)).cons'
      ((ComputableTidilyInPolyTime.snd encBits encBits).cons' (ComputableTidilyInPolyTime.const []))
  unfold batchInput
  exact TupleCodec.encode_poly.comp (ComputableTidilyInPolyTime.mapWithInput
    (f := fun (s : Word) y => tup [field s 0,y]) hc hxy)
theorem selector (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : UniformStudent i f) (hshape : StudentShape P r q f)
    (hwin : StudentWins P r q f) (teacher : Word → List Word → List Word)
    (hTeacher : ∃ T : Word → Word,InFP i T ∧ ∀ x C,T (tup [x,tup C])=tup (teacher x C))
    (hwidth : ∀ x C,(teacher x C).length=C.length ∧
      ∀ z∈teacher x C,z.length=P.refutationLength.eval x.length)
    (hsound : ∀ x C,(∃ j,j<C.length ∧ P.test x (C.getD j []) ((teacher x C).getD j [])) →
      ∃ y∈C,R x y) :
    ∃ F : Word → Word,InFP i F ∧ ∀ x,R x (F x) := by
  classical
  by_contra hNo
  obtain ⟨T,hT,hTs⟩ := hTeacher
  let F := fun s => field (T (singletonArgument s)) 0
  have hF : InFP i F := uniform_oracle_function_composition i _ (fun s => field s 0)
    (uniform_oracle_function_composition i singletonArgument T (pure_inFP i _ singletonArgument_poly) hT)
    (pure_inFP i _ (field_poly 0))
  have hFs (x y : Word) : F (tup [x,y])=(teacher x [y]).getD 0 [] := by
    have ha : singletonArgument (tup [x,y])=tup [x,tup [y]] := by
      simp [singletonArgument,field,TupleCodec.decode_tup]
    change field (T (singletonArgument (tup [x,y]))) 0 = _
    rw [ha,hTs]
    simp only [field,TupleCodec.decode_tup]
  have hprops (x y : Word) : (F (tup [x,y])).length=P.refutationLength.eval x.length ∧
      (P.test x y (F (tup [x,y])) → R x y) := by
    have hlen : (teacher x [y]).length=1 := by simpa using (hwidth x [y]).1
    have hm : (teacher x [y]).getD 0 []∈teacher x [y] := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem _
    refine ⟨by rw [hFs];exact (hwidth x [y]).2 _ hm,?_⟩
    intro hp
    have hp' : P.test x (([y] : List Word).getD 0 []) ((teacher x [y]).getD 0 []) := by
      simpa only [List.getD_cons_zero,hFs] using hp
    obtain ⟨v,hv,hRv⟩ := hsound x [y] ⟨0,by simp,hp'⟩
    have he : v=y := by simpa using hv
    simpa only [he] using hRv
  let theta : Word → ℕ → List (List Word) → List Word → List Word :=
    fun x _ _ C => C.map fun y => F (tup [x,y])
  obtain ⟨M,hM,hMs⟩ := uniform_oracle_batch_map i F hF
  let Tau := fun s => M (batchInput s)
  have hTau : InFP i Tau := uniform_oracle_function_composition i batchInput M
    (pure_inFP i _ batchInput_poly) hM
  have hTaus : ∀ x t H C,Tau (tup [x,List.replicate (t+1) true,tup (H.map tup),tup C])=
      tup (theta x t H C) := by
    intro x t H C
    have hp : batchInput (tup [x,List.replicate (t+1) true,tup (H.map tup),tup C])=
        tup (C.map fun y => tup [x,y]) := by
      simp [batchInput,field,TupleCodec.decode_tup]
    change M (batchInput _) = _
    rw [hp,hMs]
    simp only [theta,List.map_map,Function.comp_def]
  have hw (x : Word) (C : List Word) : (C.map fun y => F (tup [x,y])).length=C.length ∧
      ∀ z∈C.map (fun y => F (tup [x,y])),z.length=P.refutationLength.eval x.length := by
    refine ⟨by simp,?_⟩
    intro z hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    exact (hprops x y).1
  have hh (x : Word) (C : List Word) (j : ℕ) (hj : j<C.length) :
      P.test x (C.getD j []) ((C.map fun y => F (tup [x,y])).getD j []) → R x (C.getD j []) := by
    have he : (C.map fun y => F (tup [x,y])).getD j []=F (tup [x,C.getD j []]) := by
      rw [List.getD_eq_getElem _ _ (by simpa using hj),List.getElem_map,List.getD_eq_getElem _ _ hj]
    rw [he]
    exact (hprops x (C.getD j [])).2
  obtain ⟨x,hpos,hlarge,hbad⟩ := uniform_causal_teachers_have_unbounded_contract_failure_lengths
    i P hNo r q hr hq f hf hshape hwin theta ⟨Tau,hTau,hTaus⟩ 0
  apply hbad
  constructor
  · intro t ht
    exact hw x _
  · intro t ht j hj
    exact hh x _ j hj
end StudentTeacher976.Adaptivity.UniformBatchTeacherViaObstruction
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : UniformStudent i f) (hshape : StudentShape P r q f)
    (hwin : StudentWins P r q f) (teacher : Word → List Word → List Word)
    (hTeacher : ∃ T : Word → Word,InFP i T ∧ ∀ x C,T (tup [x,tup C])=tup (teacher x C))
    (hwidth : ∀ x C,(teacher x C).length=C.length ∧
      ∀ z∈teacher x C,z.length=P.refutationLength.eval x.length)
    (hsound : ∀ x C,(∃ j,j<C.length ∧ P.test x (C.getD j []) ((teacher x C).getD j [])) →
      ∃ y∈C,R x y) :
    ∃ F : Word → Word,InFP i F ∧ ∀ x,R x (F x)  := UniformBatchTeacherViaObstruction.selector i P r q hr hq f hf hshape hwin teacher hTeacher hwidth hsound
end
