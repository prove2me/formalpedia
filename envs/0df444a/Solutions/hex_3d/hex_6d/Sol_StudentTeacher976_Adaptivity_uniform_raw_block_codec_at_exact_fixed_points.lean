-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.uniform_raw_block_codec_at_exact_fixed_points
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T06:45:56.14595+00:00
-- url     : https://prove2.me/submissions/1e4d592c-e8d5-4b43-a166-771014c3ee49

import Theorems.hex_fe.hex_66.Thm_StudentTeacher976_Adaptivity_base_oracle_elimination
import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Definitions.hex_f7.hex_bc.Def_StudentTeacher976_Adaptivity_InputConversion
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString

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
namespace StudentTeacher976.Adaptivity.NormalizationData
open QAdvFew.PoQOracle
 theorem chunk_flatMap {α : Type} (X : List α) (fallback : α) (f : α → Word) (d j : ℕ) (hj : j < X.length)
     (hlen : ∀ a ∈ X, (f a).length = d) :
     ((X.flatMap f).drop (j*d)).take d = f (X.getD j fallback) := by
   induction X generalizing j with
   | nil => simp at hj
   | cons a X ih =>
     have ha := hlen a List.mem_cons_self
     cases j with
     | zero => simpa [ha] using (show ((f a ++ X.flatMap f).take (f a).length) = f a by simp)
     | succ j =>
       have hh := ih j (by simpa using hj) (fun b hb => hlen b (List.mem_cons_of_mem a hb))
       have he : (f a).drop (j*d+d) = [] := List.drop_eq_nil_iff.mpr (by omega)
       simpa [List.flatMap_cons,Nat.succ_mul,List.drop_append,ha,Nat.add_sub_cancel,he] using hh


end StudentTeacher976.Adaptivity.NormalizationData
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.RawTupleData
open QAdvFew.PoQOracle Turing.MultiTapeTM
 def rawInput (X : List Word) : Word := X.flatten
 theorem rawInput_length (n k : ℕ) (X : List Word) (hX : TupleShape n k X) :
     (rawInput X).length=n*k := by
   have h : (X.map List.length).sum = X.length*n := by
     calc
       (X.map List.length).sum = (X.map fun _ => n).sum := by
         congr 1
         exact List.map_congr_left (fun a ha => hX.2 a ha)
       _ = X.length*n := by simp
   simpa [rawInput,List.length_flatten,hX.1,Nat.mul_comm] using h

 theorem decodeBlocks_rawInput (n k : ℕ) (X : List Word) (hX : TupleShape n k X) :
     decodeBlocks n k (rawInput X)=X := by
   apply List.ext_getElem (by simp [decodeBlocks,hX.1])
   intro j hj hjX
   simp only [decodeBlocks,List.getElem_map,List.getElem_range]
   have h := NormalizationData.chunk_flatMap X [] id n j hjX hX.2
   simpa only [rawInput,List.flatMap_id,List.getD_eq_getElem _ _ hjX,id_eq] using h

 theorem blockInput_rawInput (r : ℕ → ℕ) (n k : ℕ) (hn : 0<n) (hk : 0<k)
     (hfixed : k=resource r (n*k)) (X : List Word) (hX : TupleShape n k X) :
     blockInput r (rawInput X)=some X := by
   have hlen := rawInput_length n k X hX
   have hmod : n*k%k=0 := Nat.mul_mod_left n k
   have hdiv : n*k/k=n := Nat.mul_div_cancel n hk
   simp only [blockInput,hlen,← hfixed]
   rw [if_pos ⟨Nat.mul_pos hn hk,hk,hmod⟩,hdiv,decodeBlocks_rawInput n k X hX]

 theorem rawInput_poly : ComputableTidilyInPolyTime rawInput (encList encBits) encBits :=
   ComputableTidilyInPolyTime.bitsFlatten ComputableTidilyInPolyTime.id'

end StudentTeacher976.Adaptivity.RawTupleData
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.GenericRawBlockCodec
open QAdvFew.PoQOracle Turing.MultiTapeTM

private theorem decode_flatten (n k : ℕ) (x : Word) :
    (decodeBlocks n k x).flatten=x.take (n*k) := by
  induction k with
  | zero => simp [decodeBlocks]
  | succ k ih =>
    rw [decodeBlocks,List.range_succ,List.map_append,List.map_singleton,List.flatten_append]
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil]
    change (decodeBlocks n k x).flatten ++ (x.drop (k*n)).take n=x.take (n*(k+1))
    rw [ih,Nat.mul_succ,List.take_add]
    simp only [Nat.mul_comm]

private theorem block_flatten (r : ℕ→ℕ) (x : Word) (X : List Word)
    (h : blockInput r x=some X) : X.flatten=x := by
  unfold blockInput at h
  dsimp only at h
  split at h
  · rename_i hp
    simp only [Option.some.injEq] at h
    subst X
    rw [decode_flatten,Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hp.2.2),List.take_length]
  · simp at h

private theorem block_shape (r : ℕ → ℕ) (x : Word) (X : List Word)
    (h : blockInput r x = some X) :
    TupleShape (x.length / resource r x.length) (resource r x.length) X ∧
      0 < resource r x.length ∧ resource r x.length ≤ x.length := by
  unfold blockInput at h
  dsimp only at h
  split at h
  · rename_i hp
    simp only [Option.some.injEq] at h
    subst X
    obtain ⟨hm, hk, hmod⟩ := hp
    have hmul : x.length / resource r x.length * resource r x.length = x.length :=
      Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
    refine ⟨⟨by simp [decodeBlocks], ?_⟩, hk,
      Nat.le_of_dvd hm (Nat.dvd_of_mod_eq_zero hmod)⟩
    intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
    have hjlt := List.mem_range.mp hj
    have hbound := Nat.mul_le_mul_left (x.length / resource r x.length) (Nat.succ_le_of_lt hjlt)
    rw [hmul, Nat.mul_succ, Nat.mul_comm (x.length / resource r x.length) j] at hbound
    simp only [List.length_take, List.length_drop]
    rw [Nat.min_eq_left]
    omega
  · simp at h


theorem codec (r : ℕ→ℕ) (hr : PolyTimeLength r) :
    ∃(E : List Word→Word)(D : Word→Option (List Word)),
      ComputableTidilyInPolyTime E (encList encBits) encBits ∧
      ComputableTidilyInPolyTime D encBits (encOption (encList encBits)) ∧
      (∀X : List Word,E X=X.flatten) ∧ (∀x : Word,D x=blockInput r x) ∧
      (∀n k : ℕ,0<n → 0<k → k=resource r (n*k) →
        ∀X : List Word,TupleShape n k X → (E X).length=n*k ∧ D (E X)=some X) ∧
      ∀x : Word,∀X : List Word,D x=some X →
        0<x.length/resource r x.length ∧ 0<resource r x.length ∧
        TupleShape (x.length/resource r x.length) (resource r x.length) X ∧ E X=x := by
  refine ⟨RawTupleData.rawInput,blockInput r,RawTupleData.rawInput_poly,
    AuxiliaryData.blockInput_poly r hr,(fun _=>rfl),(fun _=>rfl),?_,?_⟩
  · intro n k hn hk he X hX
    exact ⟨RawTupleData.rawInput_length n k X hX,RawTupleData.blockInput_rawInput r n k hn hk he X hX⟩
  · intro x X h
    have hs := block_shape r x X h
    exact ⟨Nat.div_pos hs.2.2 hs.2.1,hs.2.1,hs.1,block_flatten r x X h⟩
end StudentTeacher976.Adaptivity.GenericRawBlockCodec
end

section
open QAdvFew.PoQOracle Turing.MultiTapeTM StudentTeacher976.Adaptivity
theorem solution (r : ℕ→ℕ) (hr : PolyTimeLength r) :
    ∃(E : List Word→Word)(D : Word→Option (List Word)),
      ComputableTidilyInPolyTime E (encList encBits) encBits ∧
      ComputableTidilyInPolyTime D encBits (encOption (encList encBits)) ∧
      (∀X : List Word,E X=X.flatten) ∧ (∀x : Word,D x=blockInput r x) ∧
      (∀n k : ℕ,0<n → 0<k → k=resource r (n*k) →
        ∀X : List Word,TupleShape n k X → (E X).length=n*k ∧ D (E X)=some X) ∧
      ∀x : Word,∀X : List Word,D x=some X →
        0<x.length/resource r x.length ∧ 0<resource r x.length ∧
        TupleShape (x.length/resource r x.length) (resource r x.length) X ∧ E X=x := GenericRawBlockCodec.codec r hr
end
