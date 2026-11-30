-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.advised_refuters_have_superpolynomial_contract_failures
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T17:06:58.76816+00:00
-- url     : https://prove2.me/submissions/a6d08b05-26ae-4ee6-95e8-03084b6b7070

import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Theorems.hex_e2.hex_49.Thm_StudentTeacher976_Adaptivity_delta_decision_iff_uniform_boolean_function
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
import Theorems.hex_9d.hex_57.Thm_StudentTeacher976_Adaptivity_advised_oracle_function_composition
import Theorems.hex_0f.hex_18.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_composition
import Theorems.hex_1f.hex_23.Thm_StudentTeacher976_Adaptivity_advised_oracle_input_retention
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
namespace StudentTeacher976.Adaptivity.VerifiableSearch
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)
 def argument (s : Word) : Word := tup [field s 0,field s 1]
 theorem argument_poly : ComputableTidilyInPolyTime argument encBits encBits := by
   have h0 := field_poly 0
   have h1 := field_poly 1
   unfold argument
   apply TupleCodec.encode_poly.comp
   fun_prop

end StudentTeacher976.Adaptivity.VerifiableSearch
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.CertifiedGame
open QAdvFew.PoQOracle
 theorem triple_mem (T : Word → Word → Word → Prop) (x y z : Word) :
     (∃ a b c, tup [x,y,z]=tup [a,b,c] ∧ T a b c) ↔ T x y z := by
   constructor
   · rintro ⟨a,b,c,he,h⟩
     have hd := congrArg TupleCodec.decodeTuple he
     simp only [TupleCodec.decode_tup,List.cons.injEq,and_true] at hd
     obtain ⟨rfl,rfl,rfl⟩ := hd
     exact h
   · exact fun h => ⟨x,y,z,rfl,h⟩


end StudentTeacher976.Adaptivity.CertifiedGame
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
namespace StudentTeacher976.Adaptivity
open QAdvFew.PoQOracle Turing.MultiTapeTM
theorem delta_iff_uniform_boolean (i : ℕ) (L : Language) :
    L ∈ Delta i ↔ ∃ F : Word → Word,InFP i F ∧ ∀ x,x∈L ↔ (F x).headD false=true :=
  delta_decision_iff_uniform_boolean_function i L
namespace HonestTeacher
open AdviceTeacherData (field field_poly)
def pairGate (s : Word) : Word :=
  [decide (VerifiableSearch.argument (field s 0)=field s 0) && (field s 1).headD false]

theorem pairGate_poly : ComputableTidilyInPolyTime pairGate encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have hp := VerifiableSearch.argument_poly
  unfold pairGate
  apply ComputableTidilyInPolyTime.bitsCons
  · fun_prop
  · exact ComputableTidilyInPolyTime.const []


end HonestTeacher
end StudentTeacher976.Adaptivity
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.AdviceComputations
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)
theorem uniform (i : ℕ) (f : Word → Word) (hf : InFP i f) : InFPAdvice i f := by
  refine ⟨fun s => f (field s 0),0,fun _ => [],?_,by simp,?_⟩
  · exact uniform_oracle_function_composition i _ f (pure_inFP i _ (field_poly 0)) hf
  · intro x
    simp [field,TupleCodec.decode_tup]
theorem compose (i : ℕ) (f g : Word → Word) (hf : InFPAdvice i f) (hg : InFPAdvice i g) :
    InFPAdvice i (fun x => g (f x)) := advised_oracle_function_composition i f g hf hg
theorem post (i : ℕ) (f h : Word → Word) (hf : InFPAdvice i f) (hh : InFP i h) :
    InFPAdvice i (fun x => h (f x)) := compose i f h hf (uniform i h hh)
theorem retain (i : ℕ) (f : Word → Word) (hf : InFPAdvice i f) :
    InFPAdvice i (fun x => tup [x,f x]) := advised_oracle_input_retention i f hf
end StudentTeacher976.Adaptivity.AdviceComputations
end

section

set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.AdvisedRefuterDecision
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceComputations (InFPAdvice)
open AdviceTeacherData (field field_poly)

def probe (u : Word) : Word := tup [field (field u 0) 0,field (field u 0) 1,field u 1]
theorem probe_poly : ComputableTidilyInPolyTime probe encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have hx := h0.comp h0
  have hy := h1.comp h0
  unfold probe
  apply TupleCodec.encode_poly.comp
  fun_prop


end StudentTeacher976.Adaptivity.AdvisedRefuterDecision
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.RobustRefuterDecision
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceComputations (InFPAdvice)
open AdviceTeacherData (field field_poly)

theorem obstruction (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (hhard : {s | ∃ x y,s=tup [x,y] ∧ R x y}∉DeltaPoly i)
    (refuter : Word → Word → Word)
    (hRefuter : ∃ T : Word → Word,InFPAdvice i T ∧ ∀ x y,T (tup [x,y])=refuter x y) :
    ∀ (p : Polynomial ℕ) (N : ℕ),∃ (n : ℕ) (V : Finset Word),
      0<n ∧ N≤n ∧
      (∀ s∈V,s.length=n ∧ ∃ x y,s=tup [x,y] ∧
        ¬((refuter x y).length=P.refutationLength.eval x.length ∧
          (P.test x y (refuter x y) → R x y))) ∧ p.eval n<V.card := by
  classical
  obtain ⟨T,hT,hTs⟩ := hRefuter
  obtain ⟨E,hE,hEs⟩ := (delta_iff_uniform_boolean i _).mp P.efficient
  let call := fun s => T (VerifiableSearch.argument s)
  have hc : InFPAdvice i call := AdviceComputations.compose i _ T
    (AdviceComputations.uniform i _ (pure_inFP i _ VerifiableSearch.argument_poly)) hT
  let eval := fun s => E (AdvisedRefuterDecision.probe (tup [s,call s]))
  have he : InFPAdvice i eval := AdviceComputations.post i _ E
    (AdviceComputations.post i _ AdvisedRefuterDecision.probe (AdviceComputations.retain i call hc)
      (pure_inFP i _ AdvisedRefuterDecision.probe_poly)) hE
  have hb (s : Word) : (eval s).headD false=true ↔
      P.test (field s 0) (field s 1) (refuter (field s 0) (field s 1)) := by
    have heq : AdvisedRefuterDecision.probe (tup [s,call s])=
        tup [field s 0,field s 1,refuter (field s 0) (field s 1)] := by
      simp [AdvisedRefuterDecision.probe,call,VerifiableSearch.argument,hTs,field,TupleCodec.decode_tup]
    change (E (AdvisedRefuterDecision.probe (tup [s,call s]))).headD false=true ↔ _
    rw [heq]
    exact (hEs _).symm.trans (CertifiedGame.triple_mem P.test _ _ _)
  let F := fun s => HonestTeacher.pairGate (tup [s,eval s])
  have hF : InFPAdvice i F := AdviceComputations.post i _ HonestTeacher.pairGate
    (AdviceComputations.retain i eval he) (pure_inFP i _ HonestTeacher.pairGate_poly)
  have hh (s : Word) : (F s).headD false=true ↔ VerifiableSearch.argument s=s ∧
      P.test (field s 0) (field s 1) (refuter (field s 0) (field s 1)) := by
    simp only [F,HonestTeacher.pairGate,field,TupleCodec.decode_tup,List.getD_cons_zero,
      List.getD_cons_succ,List.headD_cons,Bool.and_eq_true_iff,decide_eq_true_eq]
    exact and_congr Iff.rfl (hb s)
  have hgraph (s : Word) : (∃ x y,s=tup [x,y] ∧ R x y) ↔
      VerifiableSearch.argument s=s ∧ R (field s 0) (field s 1) := by
    constructor
    · rintro ⟨x,y,rfl,h⟩
      simpa [VerifiableSearch.argument,field,TupleCodec.decode_tup] using h
    · rintro ⟨heq,h⟩
      exact ⟨field s 0,field s 1,heq.symm,h⟩
  intro p N
  obtain ⟨n,V,hn,hN,hV,hlarge⟩ :=
    (advice_decision_nonmembership_iff_superpolynomial_errors i _).mp hhard F hF p N
  refine ⟨n,V,hn,hN,?_,hlarge⟩
  intro s hs
  have herr := (hV s hs).2
  have hcan : VerifiableSearch.argument s=s := by
    by_contra hc
    apply herr
    change (∃ x y,s=tup [x,y] ∧ R x y) ↔ _
    rw [hgraph,hh]
    simp only [hc,false_and]
  refine ⟨(hV s hs).1,field s 0,field s 1,hcan.symm,?_⟩
  intro hg
  apply herr
  change (∃ x y,s=tup [x,y] ∧ R x y) ↔ _
  rw [hgraph,hh]
  apply and_congr Iff.rfl
  exact ⟨fun h => (P.represents _ _).mp h _ hg.1,hg.2⟩
end StudentTeacher976.Adaptivity.RobustRefuterDecision
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
theorem solution (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (hhard : {s | ∃ x y,s=tup [x,y] ∧ R x y}∉DeltaPoly i)
    (refuter : Word → Word → Word)
    (hRefuter : ∃ T : Word → Word,InFPAdvice i T ∧ ∀ x y,T (tup [x,y])=refuter x y) :
    ∀ (p : Polynomial ℕ) (N : ℕ),∃ (n : ℕ) (V : Finset Word),
      0<n ∧ N≤n ∧
      (∀ s∈V,s.length=n ∧ ∃ x y,s=tup [x,y] ∧
        ¬((refuter x y).length=P.refutationLength.eval x.length ∧
          (P.test x y (refuter x y) → R x y))) ∧ p.eval n<V.card := RobustRefuterDecision.obstruction i P hhard refuter hRefuter
end
