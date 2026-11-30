-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.uniform_witness_batch_normalization_processor
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T14:02:53.49274+00:00
-- url     : https://prove2.me/submissions/1579f4a5-47b4-47da-8eb7-db4fe8daa7ce

import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Definitions.hex_82.hex_3c.Def_StudentTeacher976_Adaptivity_Witness
import Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Theorems.hex_5f.hex_36.Thm_StudentTeacher976_Adaptivity_uniform_choice_from_supplied_witness_pool
import Theorems.hex_8c.hex_38.Thm_StudentTeacher976_Adaptivity_uniform_oracle_batch_map
import Theorems.hex_0f.hex_18.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_composition
import Theorems.hex_75.hex_39.Thm_StudentTeacher976_Adaptivity_uniform_oracle_input_retention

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
namespace StudentTeacher976.Adaptivity.AuxiliaryTestData
open QAdvFew.PoQOracle Turing.MultiTapeTM
 def parts (s : Word) : Word × Word × Word :=
   let l := TupleCodec.decodeTuple s
   (l.headD [], l.tail.headD [], l.tail.tail.headD [])
 theorem parts_tup (x y z : Word) : parts (tup [x,y,z]) = (x,y,z) := by simp [parts, TupleCodec.decode_tup]
 theorem parts_poly : ComputableTidilyInPolyTime parts encBits (encPair encBits (encPair encBits encBits)) := by
   have hd := TupleCodec.decoder_poly.tidy
   unfold parts
   fun_prop


end StudentTeacher976.Adaptivity.AuxiliaryTestData
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.NormalizationData
open QAdvFew.PoQOracle Turing.MultiTapeTM
 def original (s : Word) : Word := (TupleCodec.decodeTuple s).headD []
 def guesses (s : Word) : List (List Word) :=
   (TupleCodec.decodeTuple ((TupleCodec.decodeTuple s).tail.headD [])).map TupleCodec.decodeTuple
 def inputs (s : Word) : List Word := TupleCodec.decodeTuple (AuxiliaryTestData.parts (original s)).1
 def replies (s : Word) : List Word :=
   (TupleCodec.decodeTuple (AuxiliaryTestData.parts (original s)).2.2).flatMap TupleCodec.decodeTuple
 def replyWords (z : Word) : List Word := TupleCodec.decodeTuple ((TupleCodec.decodeTuple z).tail.headD [])
 def pool (s : Word) (j : ℕ) : List Word :=
   (replies s).map (fun z => (replyWords z).getD j []) ++ (guesses s).map (fun Y => Y.getD j [])
 def cap (s : Word) : ℕ := (guesses s).flatten.length
 def count (s : Word) : ℕ := (replies s).length+(guesses s).length
 def coordinate (s : Word) (j : ℕ) : Word := (inputs s).getD j []

 theorem original_poly : ComputableTidilyInPolyTime original encBits encBits :=
   (ComputableTidilyInPolyTime.headD []).comp TupleCodec.decoder_poly.tidy
 theorem guesses_poly : ComputableTidilyInPolyTime guesses encBits (encList (encList encBits)) := by
   have hd := TupleCodec.decoder_poly.tidy
   unfold guesses
   apply (ComputableTidilyInPolyTime.map hd).comp
   fun_prop
 theorem inputs_poly : ComputableTidilyInPolyTime inputs encBits (encList encBits) :=
   TupleCodec.decoder_poly.tidy.comp ((AuxiliaryTestData.parts_poly.comp original_poly).fst')
 theorem replies_poly : ComputableTidilyInPolyTime replies encBits (encList encBits) := by
   have hd := TupleCodec.decoder_poly.tidy
   have hp := AuxiliaryTestData.parts_poly.comp original_poly
   unfold replies
   apply ComputableTidilyInPolyTime.flatMapWithInput
   · exact hd.comp hp.snd'.snd'
   · exact hd.comp (ComputableTidilyInPolyTime.snd encBits encBits)
 theorem replyWords_poly : ComputableTidilyInPolyTime replyWords encBits (encList encBits) := by
   have hd := TupleCodec.decoder_poly.tidy
   unfold replyWords
   apply hd.comp
   fun_prop
 theorem pool_poly : ComputableTidilyInPolyTime (fun p : Word × ℕ => pool p.1 p.2)
     (encPair encBits encUnary) (encList encBits) := by
   have hr := replies_poly
   have hg := guesses_poly
   have hw := replyWords_poly
   have hget := ComputableTidilyInPolyTime.listGetD (encA := encBits) (encL := encList encBits) []
   have hleft : ComputableTidilyInPolyTime (fun p : Word × ℕ => (replies p.1).map fun z => (replyWords z).getD p.2 [])
       (encPair encBits encUnary) (encList encBits) := by
     apply ComputableTidilyInPolyTime.mapWithInput (hr.comp (ComputableTidilyInPolyTime.fst encBits encUnary))
     apply hget.comp (g := fun p : (Word × ℕ) × Word => (replyWords p.2,p.1.2))
     fun_prop
   have hright : ComputableTidilyInPolyTime (fun p : Word × ℕ => (guesses p.1).map fun Y => Y.getD p.2 [])
       (encPair encBits encUnary) (encList encBits) := by
     apply ComputableTidilyInPolyTime.mapWithInput (hg.comp (ComputableTidilyInPolyTime.fst encBits encUnary))
     apply hget.comp (g := fun p : (Word × ℕ) × List Word => (p.2,p.1.2))
     fun_prop
   exact ComputableTidilyInPolyTime.listAppend' hleft hright
 theorem cap_poly : ComputableTidilyInPolyTime cap encBits encUnary := by
   have hg := guesses_poly
   unfold cap
   fun_prop
 theorem count_poly : ComputableTidilyInPolyTime count encBits encUnary := by
   have hr := (ComputableTidilyInPolyTime.length_list encBits).comp replies_poly
   have hg := (ComputableTidilyInPolyTime.length_list (encList encBits)).comp guesses_poly
   unfold count
   fun_prop
 theorem coordinate_poly : ComputableTidilyInPolyTime (fun p : Word × ℕ => coordinate p.1 p.2)
     (encPair encBits encUnary) encBits :=
   (ComputableTidilyInPolyTime.listGetD (encA := encBits) (encL := encList encBits) []).comp
     ((inputs_poly.comp (ComputableTidilyInPolyTime.fst encBits encUnary)).prod (ComputableTidilyInPolyTime.snd encBits encUnary))

 def studentInput (X : List Word) (t : ℕ) (H : List (List TupleReply)) : Word :=
   tup [tup X,List.replicate (t+1) true,tup (H.map fun B => tup (B.map encodeReply))]
 theorem original_encoded (s v : Word) : original (tup [s,v]) = s := by simp [original,TupleCodec.decode_tup]
 theorem guesses_encoded (s : Word) (G : List (List Word)) : guesses (tup [s,tup (G.map tup)]) = G := by
   simp [guesses,TupleCodec.decode_tup,List.map_map,Function.comp_def]
 theorem inputs_encoded (X : List Word) (t : ℕ) (H : List (List TupleReply)) (v : Word) :
     inputs (tup [studentInput X t H,v]) = X := by
   simp [inputs,original_encoded,studentInput,AuxiliaryTestData.parts_tup,TupleCodec.decode_tup]
 theorem replies_encoded (X : List Word) (t : ℕ) (H : List (List TupleReply)) (v : Word) :
     replies (tup [studentInput X t H,v]) = H.flatten.map encodeReply := by
   simp [replies,original_encoded,studentInput,AuxiliaryTestData.parts_tup,TupleCodec.decode_tup,
     List.flatMap_map,List.map_flatMap,Function.comp_def,List.flatMap_def]
 theorem replyWords_encoded (z : TupleReply) : replyWords (encodeReply z) = z.2 := by
   simp [replyWords,encodeReply,TupleCodec.decode_tup]


end StudentTeacher976.Adaptivity.NormalizationData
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
namespace StudentTeacher976.Adaptivity.UniformNormalizationViaChoice
open QAdvFew.PoQOracle Turing.MultiTapeTM
open NormalizationData (guesses guesses_poly pool pool_poly coordinate coordinate_poly)
def requests (s : Word) : Word :=
  tup ((guesses s).map fun Y => tup (Y.zipIdx.map fun yj =>
    tup [coordinate s yj.2,tup (pool s yj.2),yj.1]))
theorem requests_poly : ComputableTidilyInPolyTime requests encBits encBits := by
  have hp := pool_poly
  have hc := coordinate_poly
  have hz := ComputableTidilyInPolyTime.zipIdx encBits
  have hrow : ComputableTidilyInPolyTime (fun p : Word × List Word => tup (p.2.zipIdx.map fun yj =>
      tup [coordinate p.1 yj.2,tup (pool p.1 yj.2),yj.1]))
      (encPair encBits (encList encBits)) encBits := by
    apply TupleCodec.encode_poly.comp
    apply ComputableTidilyInPolyTime.mapWithInput
      (hz.comp (ComputableTidilyInPolyTime.snd encBits (encList encBits)))
    apply TupleCodec.encode_poly.comp
    have hargs : ComputableTidilyInPolyTime
        (fun p : (Word × List Word) × (Word × ℕ) => (p.1.1,p.2.2))
        (encPair (encPair encBits (encList encBits)) (encPair encBits encUnary))
        (encPair encBits encUnary) := by fun_prop
    have hcoord := hc.comp hargs
    have hpool := TupleCodec.encode_poly.comp (hp.comp hargs)
    have hfallback : ComputableTidilyInPolyTime (fun p : (Word × List Word) × (Word × ℕ) => p.2.1)
        (encPair (encPair encBits (encList encBits)) (encPair encBits encUnary)) encBits := by fun_prop
    exact hcoord.cons' (hpool.cons' (hfallback.cons' (ComputableTidilyInPolyTime.const [])))
  unfold requests
  exact TupleCodec.encode_poly.comp (ComputableTidilyInPolyTime.mapWithInput guesses_poly hrow)

end StudentTeacher976.Adaptivity.UniformNormalizationViaChoice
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
namespace StudentTeacher976.Adaptivity.NormalizationBatchProcessor
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)
open NormalizationData (guesses pool coordinate)
def frame (s : Word) : Word :=
  tup [tup [field s 0,[true],field s 2],field s 1]
theorem frame_poly : ComputableTidilyInPolyTime frame encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have h2 := field_poly 2
  unfold frame
  apply TupleCodec.encode_poly.comp
  exact (TupleCodec.encode_poly.comp (h0.cons' ((ComputableTidilyInPolyTime.const [true]).cons'
    (h2.cons' (ComputableTidilyInPolyTime.const []))))).cons'
    (h1.cons' (ComputableTidilyInPolyTime.const []))
theorem processor (i : ℕ) (L : Language) (W : WitnessPresentation i L) :
    ∃ N : Word → Word, InFP i N ∧ ∀ (X : List Word) (V : List (List Word))
      (H : List (List TupleReply)),
      N (tup [tup X,tup (V.map tup),tup (H.map fun B => tup (B.map encodeReply))]) =
        tup ((normalize W (fun _ _ _ => V) X 0 H).map tup) := by
  classical
  obtain ⟨C,hC,hCs⟩ := uniform_choice_from_supplied_witness_pool i L W
  obtain ⟨M,hM,hMs⟩ := uniform_oracle_batch_map i C hC
  obtain ⟨K,hK,hKs⟩ := uniform_oracle_batch_map i M hM
  let A := fun s => UniformNormalizationViaChoice.requests (frame s)
  have hA : InFP i A := pure_inFP i _ (UniformNormalizationViaChoice.requests_poly.comp frame_poly)
  let N := fun s => K (A s)
  have hN : InFP i N := uniform_oracle_function_composition i A K hA hK
  have hcalc (s : Word) : K (UniformNormalizationViaChoice.requests s)=
      tup ((guesses s).map fun Y => tup (Y.zipIdx.map fun yj =>
        ((pool s yj.2).find? fun w => decide (ValidWitness W (coordinate s yj.2) w)).getD yj.1)) := by
    unfold UniformNormalizationViaChoice.requests
    rw [hKs]
    congr 1
    simp only [List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro Y hY
    rw [hMs]
    congr 1
    simp only [List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro yj hyj
    exact hCs (coordinate s yj.2) (pool s yj.2) yj.1
  refine ⟨N,hN,?_⟩
  intro X V H
  let s := tup [NormalizationData.studentInput X 0 H,tup (V.map tup)]
  have hframe : frame (tup [tup X,tup (V.map tup),tup (H.map fun B => tup (B.map encodeReply))])=s := by
    simp [frame,field,TupleCodec.decode_tup,s,NormalizationData.studentInput]
  change K (UniformNormalizationViaChoice.requests (frame _)) = _
  rw [hframe,hcalc]
  have hg : guesses s=V := NormalizationData.guesses_encoded _ _
  have hi : NormalizationData.inputs s=X := NormalizationData.inputs_encoded X 0 H _
  have hr : NormalizationData.replies s=H.flatten.map encodeReply := NormalizationData.replies_encoded X 0 H _
  simp only [hg,normalize,List.map_map,Function.comp_def,List.mapIdx_eq_zipIdx_map]
  congr 1
  apply List.map_congr_left
  intro Y hY
  congr 1
  apply List.map_congr_left
  intro yj hyj
  simp only [pool,coordinate,hr,hg,hi,List.map_map,Function.comp_def,NormalizationData.replyWords_encoded]
end StudentTeacher976.Adaptivity.NormalizationBatchProcessor
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) (L : Language) (W : WitnessPresentation i L) :
    ∃ N : Word → Word, InFP i N ∧ ∀ (X : List Word) (V : List (List Word))
      (H : List (List TupleReply)),
      N (tup [tup X,tup (V.map tup),tup (H.map fun B => tup (B.map encodeReply))]) =
        tup ((normalize W (fun _ _ _ => V) X 0 H).map tup) := NormalizationBatchProcessor.processor i L W
end
