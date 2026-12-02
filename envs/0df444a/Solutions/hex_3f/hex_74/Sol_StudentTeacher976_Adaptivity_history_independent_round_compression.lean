-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.history_independent_round_compression
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T09:54:20.914893+00:00
-- url     : https://prove2.me/submissions/6991a658-7d20-4531-bb3e-7d229aeb7708

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Theorems.hex_fe.hex_66.Thm_StudentTeacher976_Adaptivity_base_oracle_elimination
import Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Theorems.hex_8c.hex_38.Thm_StudentTeacher976_Adaptivity_uniform_oracle_batch_map
import Theorems.hex_0f.hex_18.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_composition
import Theorems.hex_c0.hex_65.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_conditional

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
namespace StudentTeacher976.Adaptivity.HistoryIndependentRoundCompression
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)

def nullBatch (c : Polynomial ℕ) (q : ℕ→ℕ) (x : Word) : List Word := List.replicate (resource q x.length) (List.replicate (c.eval x.length) false)
def history (c : Polynomial ℕ) (r q : ℕ→ℕ) (x : Word) : List (List Word) :=
  List.replicate (resource r x.length) (nullBatch c q x)
def roundArgument (c : Polynomial ℕ) (q : ℕ→ℕ) (x : Word) (t : ℕ) : Word :=
  tup [x,List.replicate (t+1) true,tup (List.replicate t (tup (nullBatch c q x)))]
def inputs (c : Polynomial ℕ) (r q : ℕ→ℕ) (x : Word) : Word :=
  tup ((List.range (resource r x.length)).map (roundArgument c q x))
def flatten (s : Word) : Word := tup ((TupleCodec.decodeTuple s).flatMap TupleCodec.decodeTuple)
def pool (f : Student) (c : Polynomial ℕ) (r q : ℕ→ℕ) (x : Word) : List Word :=
  (List.range (resource r x.length)).flatMap fun t => f x t ((history c r q x).take t)
def staticStudent (f : Student) (c : Polynomial ℕ) (r q : ℕ→ℕ) : Student :=
  fun x t _ => if t=0 then pool f c r q x else []

theorem roundArgument_poly (c : Polynomial ℕ) (q : ℕ→ℕ) (hq : PolyTimeLength q) :
    ComputableTidilyInPolyTime (fun a : Word × ℕ => roundArgument c q a.1 a.2)
      (encPair encBits encUnary) encBits := by
  have hx := ComputableTidilyInPolyTime.fst encBits encUnary
  have ht := ComputableTidilyInPolyTime.snd encBits encUnary
  have hq' := (resource_function_pure q hq).comp hx
  have hb : ComputableTidilyInPolyTime (fun a : Word × ℕ => tup (nullBatch c q a.1))
      (encPair encBits encUnary) encBits := by
    unfold nullBatch
    apply TupleCodec.encode_poly.comp
    have hw : ComputableTidilyInPolyTime (fun a : Word × ℕ => List.replicate (c.eval a.1.length) false)
        (encPair encBits encUnary) encBits := by
      apply (bits_encList_polyTime encBool).2.tidy.comp
      exact ComputableTidilyInPolyTime.replicate
        ((ComputableTidilyInPolyTime.unary_eval c).comp (ComputableTidilyInPolyTime.length_bits.comp hx))
        (ComputableTidilyInPolyTime.const false)
    exact ComputableTidilyInPolyTime.replicate hq' hw
  have hh := TupleCodec.encode_poly.comp (ComputableTidilyInPolyTime.replicate ht hb)
  have hn : ComputableTidilyInPolyTime (fun a : Word × ℕ => List.replicate (a.2+1) true)
      (encPair encBits encUnary) encBits := by
    simpa only [Function.comp_def,encUnary_apply] using
      (ComputableTidilyInPolyTime.encode encUnary).comp
        (ComputableTidilyInPolyTime.unary_add.comp (ht.prod (ComputableTidilyInPolyTime.const 1)))
  unfold roundArgument
  apply TupleCodec.encode_poly.comp
  fun_prop

theorem inputs_poly (c : Polynomial ℕ) (r q : ℕ→ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q) :
    ComputableTidilyInPolyTime (inputs c r q) encBits encBits := by
  have hl := ComputableTidilyInPolyTime.range.comp (resource_function_pure r hr)
  unfold inputs
  exact TupleCodec.encode_poly.comp (ComputableTidilyInPolyTime.mapWithInput hl (roundArgument_poly c q hq))

theorem flatten_poly : ComputableTidilyInPolyTime flatten encBits encBits := by
  unfold flatten
  apply TupleCodec.encode_poly.comp
  exact ComputableTidilyInPolyTime.flatMapWithInput TupleCodec.decoder_poly.tidy
    (TupleCodec.decoder_poly.tidy.comp (ComputableTidilyInPolyTime.snd encBits encBits))

theorem history_shape {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (c : Polynomial ℕ) (hwidth : P.refutationLength=c) (r q : ℕ→ℕ) (x : Word) :
    HistoryShape (resource r x.length) (resource q x.length)
      (P.refutationLength.eval x.length) (history c r q x) := by
  refine ⟨by simp [history],?_⟩
  intro B hB
  have he : B=nullBatch c q x := (List.mem_replicate.mp hB).2
  subst B
  refine ⟨by simp [nullBatch],?_⟩
  intro z hz
  have he : z=List.replicate (c.eval x.length) false := (List.mem_replicate.mp hz).2
  rw [he,hwidth,List.length_replicate]

theorem prefix_shape {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (c : Polynomial ℕ) (hwidth : P.refutationLength=c) (r q : ℕ→ℕ) (x : Word) (t : ℕ)
    (ht : t ≤ resource r x.length) :
    HistoryShape t (resource q x.length) (P.refutationLength.eval x.length) ((history c r q x).take t) := by
  refine ⟨by simp [history,Nat.min_eq_left ht],?_⟩
  exact fun B hB => (history_shape P c hwidth r q x).2 B (List.mem_of_mem_take hB)

theorem pool_uniform (i : ℕ) (c : Polynomial ℕ) (r q : ℕ→ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : UniformStudent i f) :
    ∃ G : Word→Word,InFP i G ∧ ∀ x,G x=tup (pool f c r q x) := by
  obtain ⟨U,hU,hUs⟩ := hf
  obtain ⟨M,hM,hMs⟩ := uniform_oracle_batch_map i U hU
  let G := fun x => flatten (M (inputs c r q x))
  have hMcall := uniform_oracle_function_composition i (inputs c r q) M
    (pure_inFP i _ (inputs_poly c r q hr hq)) hM
  have hG := uniform_oracle_function_composition i _ flatten hMcall (pure_inFP i _ flatten_poly)
  refine ⟨G,hG,?_⟩
  intro x
  have hmap : ((List.range (resource r x.length)).map (roundArgument c q x)).map U=
      (List.range (resource r x.length)).map fun t => tup (f x t ((history c r q x).take t)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro t ht
    have ht' := List.mem_range.mp ht
    have hp : (history c r q x).take t=List.replicate t (nullBatch c q x) := by
      simp [history,List.take_replicate,Nat.min_eq_left ht'.le]
    have ha : roundArgument c q x t=tup [x,List.replicate (t+1) true,tup (((history c r q x).take t).map tup)] := by
      rw [hp]
      simp [roundArgument,List.map_replicate]
    change U (roundArgument c q x t)=_
    rw [ha,hUs]
  change flatten (M (tup ((List.range (resource r x.length)).map (roundArgument c q x))))=_
  rw [hMs,hmap]
  simp [flatten,pool,TupleCodec.decode_tup,List.flatMap_map,Function.comp_def]

theorem pool_shape {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (c : Polynomial ℕ) (hwidth : P.refutationLength=c) (r q : ℕ→ℕ) (f : Student)
    (hshape : StudentShape P r q f) :
    ∃ b : Polynomial ℕ,∀ x,(pool f c r q x).length=resource r x.length*resource q x.length ∧
      ∀ y∈pool f c r q x,y.length ≤ b.eval x.length := by
  obtain ⟨b,hb⟩ := hshape.1
  refine ⟨b,?_⟩
  intro x
  have hc (t : ℕ) (ht : t∈List.range (resource r x.length)) :
      (f x t ((history c r q x).take t)).length=resource q x.length :=
    (hb x t _ (List.mem_range.mp ht) (prefix_shape P c hwidth r q x t (List.mem_range.mp ht).le)).1
  constructor
  · have he : (List.range (resource r x.length)).map
        (fun t => (f x t ((history c r q x).take t)).length)=List.replicate (resource r x.length) (resource q x.length) := by
      calc
        _=(List.range (resource r x.length)).map (fun _ => resource q x.length) :=
          List.map_congr_left (fun t ht => hc t ht)
        _=_ := by simp
    have hs := congrArg List.sum he
    simpa only [pool,List.length_flatMap,List.sum_replicate,smul_eq_mul] using hs
  · intro y hy
    obtain ⟨t,ht,hy⟩ := List.mem_flatMap.mp hy
    exact (hb x t _ (List.mem_range.mp ht) (prefix_shape P c hwidth r q x t (List.mem_range.mp ht).le)).2 y hy

theorem pool_valid {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (c : Polynomial ℕ) (hwidth : P.refutationLength=c) (r q : ℕ→ℕ) (f : Student)
    (hshape : StudentShape P r q f) (hwin : StudentWins P r q f)
    (hdep : ∀ x t H K,t<resource r x.length →
      HistoryShape t (resource q x.length) (P.refutationLength.eval x.length) H →
      HistoryShape t (resource q x.length) (P.refutationLength.eval x.length) K →
      f x t H=f x t K) (x : Word) :
    ∃ y∈pool f c r q x,R x y := by
  classical
  by_contra hn
  have hbad (y : Word) (hy : y∈pool f c r q x) : ¬R x y := by
    intro hh
    exact hn ⟨y,hy,hh⟩
  have hex (y : Word) (hy : y∈pool f c r q x) :
      ∃ z : Word,z.length=P.refutationLength.eval x.length ∧ ¬P.test x y z := by
    have hh := hbad y hy
    rw [P.represents x y] at hh
    push_neg at hh
    exact hh
  let zFor := fun y : Word => if hy : y∈pool f c r q x then (hex y hy).choose else
    List.replicate (P.refutationLength.eval x.length) false
  have hzlen (y : Word) : (zFor y).length=P.refutationLength.eval x.length := by
    by_cases hy : y∈pool f c r q x
    · simp only [zFor,dif_pos hy]
      exact (hex y hy).choose_spec.1
    · simp [zFor,hy]
  have hzbad (y : Word) (hy : y∈pool f c r q x) : ¬P.test x y (zFor y) := by
    simpa only [zFor,dif_pos hy] using (hex y hy).choose_spec.2
  let batches := fun t => (f x t ((history c r q x).take t)).map zFor
  let H := (List.range (resource r x.length)).map batches
  obtain ⟨b,hb⟩ := hshape.1
  have hH : HistoryShape (resource r x.length) (resource q x.length)
      (P.refutationLength.eval x.length) H := by
    refine ⟨by simp [H],?_⟩
    intro B hB
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hB
    have hs := hb x t _ (List.mem_range.mp ht)
      (prefix_shape P c hwidth r q x t (List.mem_range.mp ht).le)
    refine ⟨by simpa [batches] using hs.1,?_⟩
    intro z hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    exact hzlen y
  obtain ⟨t,ht,j,hj,hpass⟩ := hwin x H hH
  have hprefix : HistoryShape t (resource q x.length) (P.refutationLength.eval x.length) (H.take t) := by
    refine ⟨by simp [List.length_take,hH.1,Nat.min_eq_left ht.le],?_⟩
    exact fun B hB => hH.2 B (List.mem_of_mem_take hB)
  have hsame := hdep x t (H.take t) ((history c r q x).take t) ht hprefix
    (prefix_shape P c hwidth r q x t ht.le)
  rw [hsame] at hpass
  have hcount := (hb x t _ ht (prefix_shape P c hwidth r q x t ht.le)).1
  have hjf : j<(f x t ((history c r q x).take t)).length := by rw [hcount];exact hj
  let y := (f x t ((history c r q x).take t)).getD j []
  have hymem : y∈pool f c r q x := by
    apply List.mem_flatMap.mpr
    refine ⟨t,List.mem_range.mpr ht,?_⟩
    change (f x t ((history c r q x).take t)).getD j []∈_
    rw [List.getD_eq_getElem _ _ hjf]
    exact List.getElem_mem _
  have hrow : H.getD t []=batches t := by
    change ((List.range (resource r x.length)).map batches).getD t []=_
    rw [List.getD_eq_getElem _ _ (by simpa using ht),List.getElem_map,List.getElem_range]
  have hz : ((H.getD t []).getD j [])=zFor y := by
    rw [hrow]
    change ((f x t ((history c r q x).take t)).map zFor).getD j []=_
    rw [List.getD_eq_getElem _ _ (by simpa using hjf),List.getElem_map]
    simp only [y,List.getD_eq_getElem _ _ hjf]
  rw [hz] at hpass
  exact hzbad y hymem hpass

def gate (s : Word) : Word := [decide ((field s 1).length=1)]
theorem gate_poly : ComputableTidilyInPolyTime gate encBits encBits := by
  have h1 := field_poly 1
  unfold gate
  apply ComputableTidilyInPolyTime.bitsCons
  · fun_prop
  · exact ComputableTidilyInPolyTime.const []

theorem static_uniform (i : ℕ) (c : Polynomial ℕ) (r q : ℕ→ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : UniformStudent i f) : UniformStudent i (staticStudent f c r q) := by
  obtain ⟨G,hG,hGs⟩ := pool_uniform i c r q hr hq f hf
  let T := fun s : Word => if (field s 1).length=1 then G (field s 0) else []
  have hcall := uniform_oracle_function_composition i (fun s => field s 0) G
    (pure_inFP i _ (field_poly 0)) hG
  have hcond := uniform_oracle_function_conditional i gate (fun s => G (field s 0)) (fun _ => [])
    (pure_inFP i _ gate_poly) hcall (pure_inFP i _ (ComputableTidilyInPolyTime.const []))
  have he : (fun s => if (gate s).headD false then G (field s 0) else [])=T := by
    funext s
    by_cases h : (field s 1).length=1 <;> simp [gate,T,h]
  have hT : InFP i T := by rwa [he] at hcond
  refine ⟨T,hT,?_⟩
  intro x t H
  change (if (field (tup [x,List.replicate (t+1) true,tup (H.map tup)]) 1).length=1 then
    G (field (tup [x,List.replicate (t+1) true,tup (H.map tup)]) 0) else [])=_
  simp only [field,TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ,List.length_replicate]
  by_cases ht : t=0
  · subst t
    simpa [staticStudent] using hGs x
  · have hn : t+1≠1 := by omega
    simp [staticStudent,ht,hn,tup]

theorem compress {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (c : Polynomial ℕ) (hwidth : P.refutationLength=c) (r q : ℕ→ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : UniformStudent i f) (hshape : StudentShape P r q f)
    (hwin : StudentWins P r q f)
    (hdep : ∀ x t H K,t<resource r x.length →
      HistoryShape t (resource q x.length) (P.refutationLength.eval x.length) H →
      HistoryShape t (resource q x.length) (P.refutationLength.eval x.length) K →
      f x t H=f x t K) :
    ∃ g : Student,UniformStudent i g ∧ StudentShape P (fun _ => 1) (fun n => r n*q n) g ∧
      StudentWins P (fun _ => 1) (fun n => r n*q n) g := by
  obtain ⟨b,hb⟩ := pool_shape P c hwidth r q f hshape
  refine ⟨staticStudent f c r q,static_uniform i c r q hr hq f hf,?_,?_⟩
  · refine ⟨⟨b,?_⟩,?_⟩
    · intro x t H ht hH
      have ht0 : t=0 := by
        have hh : t<1 := by simpa [resource] using ht
        omega
      subst t
      simpa [staticStudent,resource] using hb x
    · intro x t H ht
      have ht0 : t≠0 := by
        have hh : 1 ≤ t := by simpa [resource] using ht
        omega
      simp [staticStudent,ht0]
  · intro x H hH
    obtain ⟨y,hy,hRy⟩ := pool_valid P c hwidth r q f hshape hwin hdep x
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hy
    have hjQ : j<resource (fun n => r n*q n) x.length := by
      simpa only [(hb x).1,resource] using hj
    have htH : 0<H.length := by rw [hH.1];simp [resource]
    have hBmem : H.getD 0 []∈H := by rw [List.getD_eq_getElem _ _ htH];exact List.getElem_mem _
    have hB := hH.2 _ hBmem
    have hjB : j<(H.getD 0 []).length := by rw [hB.1];exact hjQ
    have hz : ((H.getD 0 []).getD j []).length=P.refutationLength.eval x.length :=
      hB.2 _ (by rw [List.getD_eq_getElem _ _ hjB];exact List.getElem_mem _)
    refine ⟨0,by simp [resource],j,hjQ,?_⟩
    have hyget : (pool f c r q x).getD j []=y := by rw [List.getD_eq_getElem _ _ hj];exact he
    change P.test x ((pool f c r q x).getD j []) ((H.getD 0 []).getD j [])
    rw [hyget]
    exact (P.represents x y).mp hRy _ hz
end StudentTeacher976.Adaptivity.HistoryIndependentRoundCompression
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ→ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : UniformStudent i f) (hshape : StudentShape P r q f)
    (hwin : StudentWins P r q f)
    (hdep : ∀ x t H K,t<resource r x.length →
      HistoryShape t (resource q x.length) (P.refutationLength.eval x.length) H →
      HistoryShape t (resource q x.length) (P.refutationLength.eval x.length) K →
      f x t H=f x t K) :
    ∃ g : Student,UniformStudent i g ∧ StudentShape P (fun _ => 1) (fun n => r n*q n) g ∧
      StudentWins P (fun _ => 1) (fun n => r n*q n) g := HistoryIndependentRoundCompression.compress P P.refutationLength rfl r q hr hq f hf hshape hwin hdep
end
