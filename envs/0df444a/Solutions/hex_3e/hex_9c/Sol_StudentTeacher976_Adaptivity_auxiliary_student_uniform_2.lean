-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.auxiliary_student_uniform
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T13:55:47.029165+00:00
-- url     : https://prove2.me/submissions/9d0e9ffe-6ae0-4dac-8ea1-c0696402a655

import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Theorems.hex_fe.hex_66.Thm_StudentTeacher976_Adaptivity_base_oracle_elimination
import Definitions.hex_d5.hex_d6.Def_StudentTeacher976_Adaptivity_Auxiliary
import Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Theorems.hex_5f.hex_36.Thm_StudentTeacher976_Adaptivity_uniform_choice_from_supplied_witness_pool
import Theorems.hex_8c.hex_38.Thm_StudentTeacher976_Adaptivity_uniform_oracle_batch_map
import Theorems.hex_75.hex_39.Thm_StudentTeacher976_Adaptivity_uniform_oracle_input_retention
import Theorems.hex_0f.hex_18.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_composition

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
namespace StudentTeacher976.Adaptivity.UnaryDivision
open Turing.MultiTapeTM

 def step (d : ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
   if s.2+1=d then (s.1+1,0) else (s.1,s.2+1)

 theorem step_poly : ComputableTidilyInPolyTime (fun p : ℕ × (ℕ × ℕ) => step p.1 p.2)
     (encPair encUnary (encPair encUnary encUnary)) (encPair encUnary encUnary) := by
   unfold step
   apply ComputableTidilyInPolyTime.ite_decide <;> fun_prop

 def Inv (d n : ℕ) (s : ℕ × ℕ) : Prop :=
   d*s.1+s.2=n ∧ (d=0 ∨ s.2<d) ∧ s.1≤n ∧ s.2≤n ∧ (d=0 → s.1=0)

 theorem preserve (d n : ℕ) (s : ℕ × ℕ) (h : Inv d n s) : Inv d (n+1) (step d s) := by
   rcases s with ⟨q,r⟩
   unfold Inv at *
   dsimp only at h
   unfold step
   split
   · rename_i he
     dsimp only
     refine ⟨by nlinarith [h.1], by omega, by omega, by omega, by omega⟩
   · rename_i he
     dsimp only
     refine ⟨by omega, by omega, by omega, by omega, h.2.2.2.2⟩

 theorem invariant (d n : ℕ) : Inv d n ((step d)^[n] (0,0)) := by
   induction n with
   | zero => simp [Inv] <;> omega
   | succ n ih => rw [Function.iterate_succ_apply']; exact preserve d n _ ih

 theorem correct (d n : ℕ) : (step d)^[n] (0,0) = (n/d,n%d) := by
   have h := invariant d n
   unfold Inv at h
   by_cases hd : d=0
   · subst d
     apply Prod.ext <;> simp only [Nat.div_zero, Nat.mod_zero]
     · exact h.2.2.2.2 rfl
     · omega
   · have hrem : ((step d)^[n] (0,0)).2 < d := by omega
     have hdiv : n/d = ((step d)^[n] (0,0)).1 := Nat.div_eq_of_lt_le (by nlinarith [h.1]) (by nlinarith [h.1])
     have he := Nat.div_add_mod n d
     apply Prod.ext
     · exact hdiv.symm
     · rw [hdiv] at he
       omega

 theorem fold_ticks {α : Type} (f : α → α) (n : ℕ) (a : α) :
     (List.replicate n ()).foldl (fun s _ => f s) a = f^[n] a := by
   induction n generalizing a with
   | zero => rfl
   | succ n ih => rw [List.replicate_succ, List.foldl_cons, ih, Function.iterate_succ_apply]

 theorem divmod_poly : ComputableTidilyInPolyTime (fun p : ℕ × ℕ => (p.1/p.2,p.1%p.2))
     (encPair encUnary encUnary) (encPair encUnary encUnary) := by
   have hpar := ComputableTidilyInPolyTime.snd encUnary encUnary
   have hlist : ComputableTidilyInPolyTime (fun p : ℕ × ℕ => List.replicate p.1 ())
       (encPair encUnary encUnary) (encList encUnit) :=
     ComputableTidilyInPolyTime.replicate (ComputableTidilyInPolyTime.fst encUnary encUnary)
       (ComputableTidilyInPolyTime.const ())
   have hinit : ComputableTidilyInPolyTime (fun _ : ℕ × ℕ => ((0,0) : ℕ × ℕ))
       (encPair encUnary encUnary) (encPair encUnary encUnary) := ComputableTidilyInPolyTime.const _
   have hstep := step_poly.comp
     (ComputableTidilyInPolyTime.fst (encPair encUnary (encPair encUnary encUnary)) encUnit)
   have hbound : ComputableTidilyInPolyTime (fun p : ℕ × ℕ => 3*p.1+1)
       (encPair encUnary encUnary) encUnary := by fun_prop
   have hfold := ComputableTidilyInPolyTime.foldlWith (encA := encUnit) (step := fun d s (_ : Unit) => step d s) hpar hlist hinit hstep hbound.polyBounded
   have hf : ComputableTidilyInPolyTime
       (fun p : ℕ × ℕ => (List.replicate p.1 ()).foldl (fun s _ => step p.2 s) (0,0))
       (encPair encUnary encUnary) (encPair encUnary encUnary) := by
     apply hfold
     intro p i hi
     simp only [List.length_replicate] at hi
     rw [List.take_replicate, Nat.min_eq_left hi, fold_ticks]
     have h := invariant p.2 i
     unfold Inv at h
     simp only [length_encPair, encUnary_apply, List.length_replicate]
     omega
   apply hf.of_enc_eq
   intro p
   rw [fold_ticks, correct]

 theorem div_poly : ComputableTidilyInPolyTime (fun p : ℕ × ℕ => p.1/p.2)
     (encPair encUnary encUnary) encUnary := divmod_poly.fst'
 theorem mod_poly : ComputableTidilyInPolyTime (fun p : ℕ × ℕ => p.1%p.2)
     (encPair encUnary encUnary) encUnary := divmod_poly.snd'

end StudentTeacher976.Adaptivity.UnaryDivision
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.AuxiliaryData
open QAdvFew.PoQOracle Turing.MultiTapeTM
private theorem readComponent_encoded (u v : Word) :
    readComponent (u.flatMap (fun b => [true, b]) ++ [false, false] ++ v) = some (u, v) := by
  induction u with
  | nil => simp [readComponent]
  | cons b u ih =>
    simp only [List.append_assoc, List.cons_append, List.nil_append] at ih ⊢
    simpa [readComponent] using congrArg (fun o => o.map (fun p : Word × Word => (b :: p.1, p.2))) ih

private theorem readComponent_sound (s u v : Word) (h : readComponent s = some (u, v)) :
    s = u.flatMap (fun b => [true, b]) ++ [false, false] ++ v := by
  induction s using readComponent.induct generalizing u v with
  | case1 rest =>
    simp only [readComponent, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | case2 b rest ih =>
    simp only [readComponent, Option.map_eq_some_iff] at h
    obtain ⟨⟨u', v'⟩, huv, heq⟩ := h
    cases heq
    simp [ih _ _ huv]
  | case3 s => simp_all [readComponent]

private theorem decodeTupleFuel_sound (fuel : ℕ) (s : Word) (Y : List Word)
    (h : decodeTupleFuel fuel s = some Y) : tup Y = s := by
  induction fuel generalizing s Y with
  | zero =>
    cases s with
    | nil =>
      have : Y = [] := by simpa [decodeTupleFuel] using h.symm
      subst Y
      rfl
    | cons b s => simp [decodeTupleFuel] at h
  | succ fuel ih =>
    cases s with
    | nil =>
      have : Y = [] := by simpa [decodeTupleFuel] using h.symm
      subst Y
      rfl
    | cons b s =>
      simp only [decodeTupleFuel, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨⟨u, v⟩, huv, Y', hY', rfl⟩ := h
      have hs := readComponent_sound (b :: s) u v huv
      simp only [tup, List.flatMap_cons]
      rw [← ih v Y' hY'] at hs
      simpa [tup, List.append_assoc] using hs.symm

private theorem decodeTupleFuel_encoded (Y : List Word) (fuel : ℕ) (hf : Y.length ≤ fuel) :
    decodeTupleFuel fuel (tup Y) = some Y := by
  induction Y generalizing fuel with
  | nil => simp [tup, decodeTupleFuel]
  | cons u Y ih =>
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      have hnon : tup (u :: Y) ≠ [] := by
        simp [tup, List.flatMap_cons]
      have heq : tup (u :: Y) = u.flatMap (fun b => [true, b]) ++ [false, false] ++ tup Y := by
        simp [tup, List.append_assoc]
      rw [heq]
      cases hword : u.flatMap (fun b => [true, b]) ++ [false, false] ++ tup Y with
      | nil => exact (hnon (heq.trans hword)).elim
      | cons b s =>
        rw [decodeTupleFuel, ← hword, readComponent_encoded]
        simp [ih fuel (by simpa using hf)]

private theorem tup_length (Y : List Word) : (tup Y).length = 2 * (Y.map List.length).sum + 2 * Y.length := by
  induction Y with
  | nil => simp [tup]
  | cons u Y ih =>
    have hbits : (u.flatMap fun b => [true, b]).length = 2 * u.length := by
      induction u with
      | nil => simp
      | cons b u ih => simp [ih]; omega
    simp only [tup, List.flatMap_cons, List.length_append, hbits, List.length_cons,
      List.length_nil, List.map_cons, List.sum_cons]
    change 2 * u.length + (1 + (1 + 0)) + (tup Y).length = _
    rw [ih]
    ring

 theorem decodeTuple_encoded (Y : List Word) : decodeTuple (tup Y) = some Y :=
  decodeTupleFuel_encoded Y _ (by rw [tup_length]; omega)

 theorem decodeTuple_sound (s : Word) (Y : List Word) (h : decodeTuple s = some Y) : tup Y = s :=
  decodeTupleFuel_sound s.length s Y h


 theorem decode_validated (w : Word) : StudentTeacher976.Adaptivity.decodeTuple w =
     if tup (TupleCodec.decodeTuple w) = w then some (TupleCodec.decodeTuple w) else none := by
   cases h : StudentTeacher976.Adaptivity.decodeTuple w with
   | none =>
     have hn : tup (TupleCodec.decodeTuple w) ≠ w := by
       intro he
       have hc := decodeTuple_encoded (TupleCodec.decodeTuple w)
       rw [he, h] at hc
       cases hc
     simp [hn]
   | some Y =>
     have he := decodeTuple_sound w Y h
     have hy : TupleCodec.decodeTuple w = Y := by rw [← he, TupleCodec.decode_tup]
     simp only [hy]
     rw [if_pos he]

 theorem decode_poly : ComputableTidilyInPolyTime StudentTeacher976.Adaptivity.decodeTuple
     encBits (encOption (encList encBits)) := by
   have hd := TupleCodec.decoder_poly.tidy
   have he := TupleCodec.encode_poly.comp hd
   change ComputableTidilyInPolyTime (fun w : Word => StudentTeacher976.Adaptivity.decodeTuple w) encBits (encOption (encList encBits))
   simp_rw [decode_validated]
   apply ComputableTidilyInPolyTime.ite_decide
   · exact he.decide_eq' ComputableTidilyInPolyTime.id'
   · exact (ComputableTidilyInPolyTime.optionSome (encList encBits)).comp hd
   · exact ComputableTidilyInPolyTime.const none

 theorem leading_true_length (w : Word) : (w.takeWhile id).length = w.idxOf false := by
   induction w with
   | nil => rfl
   | cons b w ih => cases b <;> simp [ih]

 theorem first_false_poly : ComputableTidilyInPolyTime (fun w : Word => w.idxOf false) encBits encUnary := by
   have hw := (bits_encList_polyTime encBool).1.tidy
   exact (ComputableTidilyInPolyTime.idxOf encBool).comp (hw.prod (ComputableTidilyInPolyTime.const false))

 theorem rawIndex_poly : ComputableTidilyInPolyTime (fun p : Word × Word => rawIndex p.1 p.2)
     (encPair encBits encBits) encUnary := by
   unfold rawIndex
   simp_rw [leading_true_length]
   apply first_false_poly.comp (g := fun p : Word × Word => p.2.take p.1.length)
   fun_prop

 theorem rawWitness_poly {i : ℕ} {L : Language} (W : WitnessPresentation i L) :
     ComputableTidilyInPolyTime (fun p : Word × Word × Word => rawWitness W p.1 p.2.1 p.2.2)
       (encPair encBits (encPair encBits encBits)) encBits := by
   have hp := ComputableTidilyInPolyTime.unary_eval W.length
   unfold rawWitness
   fun_prop

 theorem decodeBlocks_poly : ComputableTidilyInPolyTime (fun p : ℕ × ℕ × Word => decodeBlocks p.1 p.2.1 p.2.2)
     (encPair encUnary (encPair encUnary encBits)) (encList encBits) := by
   unfold decodeBlocks
   apply ComputableTidilyInPolyTime.mapWithInput (encA := encUnary)
   · apply ComputableTidilyInPolyTime.range.comp
     fun_prop
   · fun_prop

 theorem blockInput_poly (r : ℕ → ℕ) (hr : PolyTimeLength r) :
     ComputableTidilyInPolyTime (blockInput r) encBits (encOption (encList encBits)) := by
   have hk := resource_function_pure r hr
   have hn := ComputableTidilyInPolyTime.length_bits
   have hdiv := UnaryDivision.div_poly.comp (hn.prod hk)
   have hmod := UnaryDivision.mod_poly.comp (hn.prod hk)
   have hb := decodeBlocks_poly.comp (hdiv.prod (hk.prod ComputableTidilyInPolyTime.id'))
   unfold blockInput
   dsimp only
   apply ComputableTidilyInPolyTime.ite_decide
   · apply ComputableTidilyInPolyTime.decide_and
     · fun_prop
     · apply ComputableTidilyInPolyTime.decide_and
       · fun_prop
       · exact hmod.decide_eq' (ComputableTidilyInPolyTime.const 0)
   · exact (ComputableTidilyInPolyTime.optionSome (encList encBits)).comp hb
   · exact ComputableTidilyInPolyTime.const none

end StudentTeacher976.Adaptivity.AuxiliaryData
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

 def blocks (r : ℕ → ℕ) (s : Word) : List Word := (blockInput r (parts s).1).getD []

 theorem blocks_poly (r : ℕ → ℕ) (hr : PolyTimeLength r) : ComputableTidilyInPolyTime (blocks r) encBits (encList encBits) := by
   have hb := (AuxiliaryData.blockInput_poly r hr).comp parts_poly.fst'
   unfold blocks
   fun_prop
end StudentTeacher976.Adaptivity.AuxiliaryTestData
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.AuxiliaryStudentData
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AuxiliaryTestData (parts parts_poly parts_tup blocks blocks_poly)
 def replies (s : Word) : List Word :=
   (TupleCodec.decodeTuple (parts s).2.2).flatMap TupleCodec.decodeTuple
 theorem replies_poly : ComputableTidilyInPolyTime replies encBits (encList encBits) := by
   have hd := TupleCodec.decoder_poly.tidy
   unfold replies
   apply ComputableTidilyInPolyTime.flatMapWithInput
   · exact hd.comp parts_poly.snd'.snd'
   · exact hd.comp (ComputableTidilyInPolyTime.snd encBits encBits)
 theorem replies_encoded (x : Word) (t : ℕ) (H : List (List Word)) :
     replies (tup [x,List.replicate (t+1) true,tup (H.map tup)]) = H.flatten := by
   simp [replies, parts_tup, TupleCodec.decode_tup, List.flatMap_map, Function.comp_def]

 def pool {i : ℕ} {L : Language} (W : WitnessPresentation i L) (s a : Word) : List Word :=
   (replies s).map fun z => rawWitness W (parts s).1 a z
 theorem pool_poly {i : ℕ} {L : Language} (W : WitnessPresentation i L) :
     ComputableTidilyInPolyTime (fun p : Word × Word => pool W p.1 p.2)
       (encPair encBits encBits) (encList encBits) := by
   have hr := replies_poly.comp (ComputableTidilyInPolyTime.fst encBits encBits)
   have hp := parts_poly
   have hw := AuxiliaryData.rawWitness_poly W
   unfold pool
   apply ComputableTidilyInPolyTime.mapWithInput hr
   apply hw.comp (g := fun p : (Word × Word) × Word => ((parts p.1.1).1,p.1.2,p.2))
   fun_prop


end StudentTeacher976.Adaptivity.AuxiliaryStudentData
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
namespace StudentTeacher976.Adaptivity.AuxiliaryStudentViaPoolChoice
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AuxiliaryTestData (parts parts_poly parts_tup blocks blocks_poly)
open AuxiliaryStudentData (pool pool_poly replies replies_encoded)
open AdviceTeacherData (field field_poly)
def requests {i : ℕ} {L : Language} (W : WitnessPresentation i L) (r : ℕ → ℕ) (s : Word) : List Word :=
  (blocks r s).map fun a => tup [a,tup (pool W s a),List.replicate (W.length.eval a.length) false]
theorem requests_poly {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (r : ℕ → ℕ) (hr : PolyTimeLength r) :
    ComputableTidilyInPolyTime (requests W r) encBits (encList encBits) := by
  have hp := pool_poly W
  have he := ComputableTidilyInPolyTime.unary_eval W.length
  have hz : ComputableTidilyInPolyTime
      (fun a : Word => List.replicate (W.length.eval a.length) false) encBits encBits :=
    (ComputableTidilyInPolyTime.bitsReplicate false).comp
      (he.comp ComputableTidilyInPolyTime.length_bits)
  unfold requests
  apply ComputableTidilyInPolyTime.mapWithInput (blocks_poly r hr)
  apply TupleCodec.encode_poly.comp
  have hpool := TupleCodec.encode_poly.comp hp
  exact (ComputableTidilyInPolyTime.snd encBits encBits).cons'
    (hpool.cons' ((hz.comp (ComputableTidilyInPolyTime.snd encBits encBits)).cons'
      (ComputableTidilyInPolyTime.const [])))

def post (r : ℕ → ℕ) (u : Word) : Word :=
  if (parts (field u 0)).2.1.length ≤ resource r (parts (field u 0)).1.length+1 then
    tup [if (blockInput r (parts (field u 0)).1).isSome then field u 1 else []]
  else tup []
theorem post_poly (r : ℕ → ℕ) (hr : PolyTimeLength r) :
    ComputableTidilyInPolyTime (post r) encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have hs := parts_poly.comp h0
  have hb := (AuxiliaryData.blockInput_poly r hr).comp hs.fst'
  have hround := (resource_function_pure r hr).comp hs.fst'
  have hround' : ComputableTidilyInPolyTime (fun u : Word => resource r (parts (field u 0)).1.length+1)
      encBits encUnary := by fun_prop
  have hcheck := ComputableTidilyInPolyTime.unary_le'
    (ComputableTidilyInPolyTime.length_bits.comp hs.snd'.fst') hround'
  unfold post
  apply ComputableTidilyInPolyTime.ite_decide hcheck
  · apply TupleCodec.encode_poly.comp
    exact (hb.optionIsSome.cond h1 (ComputableTidilyInPolyTime.const [])).cons'
      (ComputableTidilyInPolyTime.const [])
  · exact ComputableTidilyInPolyTime.const (tup [])
theorem uniform (i : ℕ) (L : Language) (W : WitnessPresentation i L)
    (r : ℕ → ℕ) (hr : AdmissibleRounds r) :
    UniformStudent i (auxiliaryStudent W r) := by
  classical
  obtain ⟨C,hC,hCs⟩ := uniform_choice_from_supplied_witness_pool i L W
  obtain ⟨M,hM,hMs⟩ := uniform_oracle_batch_map i C hC
  let A := fun s => tup (requests W r s)
  have hA := pure_inFP i A (TupleCodec.encode_poly.comp (requests_poly W r hr.1))
  let H := fun s => M (A s)
  have hH : InFP i H := uniform_oracle_function_composition i A M hA hM
  let F := fun s => post r (tup [s,H s])
  have hF : InFP i F := uniform_oracle_function_composition i _ (post r)
    (uniform_oracle_input_retention i H hH) (pure_inFP i _ (post_poly r hr.1))
  refine ⟨F,hF,?_⟩
  intro x t hist
  let s := tup [x,List.replicate (t+1) true,tup (hist.map tup)]
  have houtput : H s=tup ((blocks r s).map fun a =>
      ((pool W s a).find? fun w => decide (ValidWitness W a w)).getD
        (List.replicate (W.length.eval a.length) false)) := by
    change M (tup (requests W r s)) = _
    rw [hMs]
    congr 1
    simp only [requests,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro a ha
    exact hCs a (pool W s a) _
  change post r (tup [s,H s])=tup (auxiliaryStudent W r x t hist)
  rw [houtput]
  have hround : t+1 ≤ resource r x.length+1 ↔ t < resource (fun m => r m+1) x.length := by
    change t+1 ≤ r (max 1 x.length)+1 ↔ t < r (max 1 x.length)+1
    omega
  simp only [post,field,TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ]
  change (if (parts s).2.1.length ≤ resource r (parts s).1.length+1 then _ else _) = _
  simp only [s,parts_tup,List.length_replicate,hround,auxiliaryStudent]
  split
  · cases hb : blockInput r x with
    | none => simp [hb]
    | some X => simp [hb,blocks,s,parts_tup,auxiliaryCandidate,pool,replies_encoded]
  · rfl
end StudentTeacher976.Adaptivity.AuxiliaryStudentViaPoolChoice
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) (L : Language) (W : WitnessPresentation i L) (r : ℕ → ℕ) (hr : AdmissibleRounds r) : UniformStudent i (auxiliaryStudent W r) := AuxiliaryStudentViaPoolChoice.uniform i L W r hr
end
