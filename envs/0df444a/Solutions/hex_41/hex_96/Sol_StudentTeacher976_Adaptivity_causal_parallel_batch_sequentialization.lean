-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.causal_parallel_batch_sequentialization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T22:35:24.624451+00:00
-- url     : https://prove2.me/submissions/b8e8b4b6-fc51-4eae-b354-522dbac127f4

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Theorems.hex_fe.hex_66.Thm_StudentTeacher976_Adaptivity_base_oracle_elimination
import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Definitions.hex_f4.hex_b9.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Option
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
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
namespace StudentTeacher976.Adaptivity.SequentialBatchData
open QAdvFew.PoQOracle Turing.MultiTapeTM

def quotient (s q : ℕ) : ℕ :=
  ((List.range (s+1)).find? (fun t => decide (s<(t+1)*q))).getD s

theorem quotient_poly : ComputableTidilyInPolyTime
    (fun p : ℕ×ℕ => quotient p.1 p.2) (encPair encUnary encUnary) encUnary := by
  have hl : ComputableTidilyInPolyTime (fun p : ℕ×ℕ => List.range (p.1+1))
      (encPair encUnary encUnary) (encList encUnary) := by fun_prop
  have ht : ComputableTidilyInPolyTime
      (fun p : (ℕ×ℕ)×ℕ => decide (p.1.1<(p.2+1)*p.1.2))
      (encPair (encPair encUnary encUnary) encUnary) encBool := by fun_prop
  unfold quotient
  exact (ComputableTidilyInPolyTime.findWithInput hl ht).optionGetDWithInput
    (ComputableTidilyInPolyTime.fst encUnary encUnary)

theorem quotient_eq (s q : ℕ) (hq : 0<q) : quotient s q=s/q := by
  have hfind : (List.range (s+1)).find? (fun t => decide (s<(t+1)*q))=some (s/q) := by
    apply List.find?_eq_some_iff_getElem.mpr
    refine ⟨?_,s / q,by have hd := Nat.div_le_self s q; simp only [List.length_range];omega,by simp,?_⟩
    · exact decide_eq_true ((Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self (s / q)))
    · intro j hj
      have hle : j + 1 ≤ s / q := by omega
      have hn := Nat.not_lt.mpr ((Nat.mul_le_mul_right q hle).trans (Nat.div_mul_le_self s q))
      simp only [List.getElem_range,decide_eq_false hn,Bool.not_false]
  simp only [quotient,hfind,Option.getD_some]

def unpack (q t : ℕ) (K : List (List Word)) : List (List Word) :=
  (List.range t).map fun a => (List.range q).map fun j => ((K.getD (a*q+j) []).getD 0 [])

theorem unpack_poly : ComputableTidilyInPolyTime
    (fun p : ℕ×(ℕ×List (List Word)) => unpack p.1 p.2.1 p.2.2)
    (encPair encUnary (encPair encUnary (encList (encList encBits))))
    (encList (encList encBits)) := by
  unfold unpack
  apply ComputableTidilyInPolyTime.mapWithInput
  · exact ComputableTidilyInPolyTime.range.comp (by fun_prop)
  · apply ComputableTidilyInPolyTime.mapWithInput
    · exact ComputableTidilyInPolyTime.range.comp (by fun_prop)
    · have hK : ComputableTidilyInPolyTime (fun p : ((ℕ×(ℕ×List (List Word)))×ℕ)×ℕ => p.1.1.2.2)
          (encPair (encPair (encPair encUnary (encPair encUnary (encList (encList encBits)))) encUnary) encUnary) (encList (encList encBits)) := by fun_prop
      have hi : ComputableTidilyInPolyTime (fun p : ((ℕ×(ℕ×List (List Word)))×ℕ)×ℕ => p.1.2*p.1.1.1+p.2)
          (encPair (encPair (encPair encUnary (encPair encUnary (encList (encList encBits)))) encUnary) encUnary) encUnary := by fun_prop
      have hrow := (ComputableTidilyInPolyTime.listGetD (encA := encList encBits)
        (encL := encList (encList encBits)) ([] : List Word)).comp (hK.prod hi)
      exact (ComputableTidilyInPolyTime.listGetD (encA := encBits) (encL := encList encBits) ([] : Word)).comp
        (hrow.prod (ComputableTidilyInPolyTime.const 0))

theorem unpack_length (q t : ℕ) (K : List (List Word)) : (unpack q t K).length=t := by simp [unpack]

theorem unpack_get (q t : ℕ) (K : List (List Word)) (a j : ℕ) (ha : a<t) (hj : j<q) :
    ((unpack q t K).getD a []).getD j []=((K.getD (a*q+j) []).getD 0 []) := by
  have he : (unpack q t K).getD a []=(List.range q).map fun j => (K.getD (a*q+j) []).getD 0 [] := by
    rw [List.getD_eq_getElem _ _ (by simpa only [unpack_length] using ha)]
    simp only [unpack,List.getElem_map,List.getElem_range]
  rw [he,List.getD_eq_getElem _ _ (by simpa only [List.length_map,List.length_range] using hj)]
  simp

theorem unpack_take (q t u : ℕ) (K : List (List Word)) (htu : t ≤ u) :
    (unpack q u K).take t=unpack q t K := by
  simp only [unpack,←List.map_take,List.take_range,Nat.min_eq_left htu]

theorem getD_take (K : List (List Word)) (s k : ℕ) (hk : k<s) (hK : k<K.length) :
    (K.take s).getD k []=K.getD k [] := by
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_take];omega),
    List.getD_eq_getElem _ _ hK]
  simp

theorem unpack_prefix (q t s : ℕ) (K : List (List Word))
    (ht : t * q ≤ s) (hs : s ≤ K.length) : unpack q t (K.take s)=unpack q t K := by
  unfold unpack
  apply List.map_congr_left
  intro a ha
  apply List.map_congr_left
  intro j hj
  have ha' := List.mem_range.mp ha
  have hj' := List.mem_range.mp hj
  have hidx : a*q+j<s := by nlinarith
  rw [getD_take K s (a*q+j) hidx (hidx.trans_le hs)]

theorem unpack_shape (q t w : ℕ) (K : List (List Word))
    (hK : HistoryShape K.length 1 w K) (ht : t * q ≤ K.length) :
    HistoryShape t q w (unpack q t K) := by
  refine ⟨unpack_length q t K,?_⟩
  intro B hB
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hB
  refine ⟨by simp,?_⟩
  intro z hz
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
  have ha' := List.mem_range.mp ha
  have hj' := List.mem_range.mp hj
  have hidx : a*q+j<K.length := by nlinarith
  have hm : K.getD (a*q+j) []∈K := by
    rw [List.getD_eq_getElem _ _ hidx]
    exact List.getElem_mem _
  have hrow := hK.2 _ hm
  apply hrow.2
  rw [List.getD_eq_getElem _ _ (by omega : 0<(K.getD (a*q+j) []).length)]
  exact List.getElem_mem _
end StudentTeacher976.Adaptivity.SequentialBatchData
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.SequentialBatchGame
open QAdvFew.PoQOracle
open SequentialBatchData

def student (r q : ℕ → ℕ) (f : Student) : Student := fun x s K =>
  if s<resource r x.length*resource q x.length then
    [((f x (quotient s (resource q x.length))
      (unpack (resource q x.length) (quotient s (resource q x.length)) K)).getD
        (s-quotient s (resource q x.length)*resource q x.length) [])]
  else []

theorem shape {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ → ℕ) (f : Student) (hs : StudentShape P r q f)
    (hq : ∀ n,0<resource q n) :
    StudentShape P (fun n => r n*q n) (fun _ => 1) (student r q f) := by
  obtain ⟨b,hb⟩ := hs.1
  refine ⟨⟨b,?_⟩,?_⟩
  · intro x s K hs hK
    have hs' : s<resource r x.length*resource q x.length := by simpa only [resource] using hs
    have hK' : HistoryShape K.length 1 (P.refutationLength.eval x.length) K := by
      simpa only [resource,hK.1] using hK
    have hdiv : s/resource q x.length<resource r x.length := (Nat.div_lt_iff_lt_mul (hq x.length)).mpr hs'
    have hpre := unpack_shape (resource q x.length) (s/resource q x.length)
      (P.refutationLength.eval x.length) K hK'
      (by rw [hK.1];exact Nat.div_mul_le_self s _)
    have hbf := hb x (s/resource q x.length) _ hdiv hpre
    have hj : s-s/resource q x.length*resource q x.length<resource q x.length := by
      have hmod := Nat.mod_lt s (hq x.length)
      have he := Nat.mod_add_div s (resource q x.length)
      rw [Nat.mul_comm (resource q x.length) (s/resource q x.length)] at he
      omega
    dsimp only [student]
    rw [if_pos hs',quotient_eq s _ (hq x.length)]
    refine ⟨rfl,?_⟩
    intro y hy
    have he : y=(f x (s/resource q x.length) (unpack (resource q x.length) (s/resource q x.length) K)).getD
        (s-s/resource q x.length*resource q x.length) [] := by simpa only [List.mem_singleton] using hy
    subst y
    apply hbf.2
    rw [List.getD_eq_getElem _ _ (by rwa [hbf.1])]
    exact List.getElem_mem _
  · intro x s K hs
    have hs' : ¬s<resource r x.length*resource q x.length := by
      change r (max 1 x.length)*q (max 1 x.length) ≤ s at hs
      simpa only [resource] using Nat.not_lt.mpr hs
    simp only [student,if_neg hs']

theorem wins {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ → ℕ) (f : Student) (hw : StudentWins P r q f)
    (hq : ∀ n,0<resource q n) :
    StudentWins P (fun n => r n*q n) (fun _ => 1) (student r q f) := by
  intro x K hK
  let Q := resource q x.length
  let T := resource r x.length
  have hQ : 0<Q := hq x.length
  have hlen : K.length=T*Q := by simpa only [resource,T,Q] using hK.1
  have hK' : HistoryShape K.length 1 (P.refutationLength.eval x.length) K := by
    simpa only [resource,hK.1] using hK
  have hH := unpack_shape Q T (P.refutationLength.eval x.length) K hK' (by omega)
  obtain ⟨t,ht,j,hj,hpass⟩ := hw x (unpack Q T K) hH
  let s := t*Q+j
  have hs : s<T*Q := by dsimp only [s];nlinarith
  have hdiv : s/Q=t := by
    apply Nat.div_eq_of_lt_le
    · dsimp only [s]
      nlinarith
    · dsimp only [s]
      nlinarith
  have hquot : quotient s Q=t := by rw [quotient_eq s Q hQ,hdiv]
  have hsub : s-t*Q=j := by dsimp only [s];omega
  have hpre : unpack Q t (K.take s)=(unpack Q T K).take t := by
    rw [unpack_prefix Q t s K (by dsimp only [s];omega) (by omega),unpack_take Q t T K (by omega)]
  refine ⟨s,by simpa only [resource,T,Q] using hs,0,by simp [resource],?_⟩
  have hstudent : (student r q f x s (K.take s)).getD 0 []=
      (f x t ((unpack Q T K).take t)).getD j [] := by
    dsimp only [student]
    rw [if_pos (show s<resource r x.length*resource q x.length from hs)]
    change (f x (quotient s Q) (unpack Q (quotient s Q) (K.take s))).getD
      (s-quotient s Q*Q) []=_
    rw [hquot,hsub,hpre]
  rw [hstudent]
  have hreply : ((unpack Q T K).getD t []).getD j []=(K.getD s []).getD 0 [] :=
    unpack_get Q T K t j ht hj
  rwa [hreply] at hpass
end StudentTeacher976.Adaptivity.SequentialBatchGame
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.SequentialBatchUniform
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)
open SequentialBatchData

def round (s : Word) : ℕ := (field s 1).length-1
def history (s : Word) : List (List Word) :=
  (TupleCodec.decodeTuple (field s 2)).map TupleCodec.decodeTuple

theorem round_poly : ComputableTidilyInPolyTime round encBits encUnary := by
  have h1 := field_poly 1
  unfold round
  fun_prop

theorem history_poly : ComputableTidilyInPolyTime history encBits (encList (encList encBits)) := by
  have hd := TupleCodec.decoder_poly.tidy
  unfold history
  apply ComputableTidilyInPolyTime.mapWithInput (hd.comp (field_poly 2))
  exact hd.comp (ComputableTidilyInPolyTime.snd encBits encBits)

def queryCount (q : ℕ → ℕ) (s : Word) : ℕ := resource q (field s 0).length
theorem queryCount_poly (q : ℕ → ℕ) (hq : PolyTimeLength q) :
    ComputableTidilyInPolyTime (queryCount q) encBits encUnary :=
  (resource_function_pure q hq).comp (field_poly 0)

def stage (q : ℕ → ℕ) (s : Word) : ℕ := quotient (round s) (queryCount q s)
theorem stage_poly (q : ℕ → ℕ) (hq : PolyTimeLength q) :
    ComputableTidilyInPolyTime (stage q) encBits encUnary :=
  quotient_poly.comp (round_poly.prod (queryCount_poly q hq))

def completed (q : ℕ → ℕ) (s : Word) : List (List Word) :=
  unpack (queryCount q s) (stage q s) (history s)
theorem completed_poly (q : ℕ → ℕ) (hq : PolyTimeLength q) :
    ComputableTidilyInPolyTime (completed q) encBits (encList (encList encBits)) :=
  unpack_poly.comp ((queryCount_poly q hq).prod ((stage_poly q hq).prod history_poly))

def argument (q : ℕ → ℕ) (s : Word) : Word :=
  tup [field s 0,List.replicate (stage q s+1) true,tup ((completed q s).map tup)]
theorem argument_poly (q : ℕ → ℕ) (hq : PolyTimeLength q) :
    ComputableTidilyInPolyTime (argument q) encBits encBits := by
  have h0 := field_poly 0
  have hs := stage_poly q hq
  have hH := completed_poly q hq
  have hinner : ComputableTidilyInPolyTime (fun s => (completed q s).map tup) encBits (encList encBits) := by
    apply ComputableTidilyInPolyTime.mapWithInput hH
    exact TupleCodec.encode_poly.comp (ComputableTidilyInPolyTime.snd encBits (encList encBits))
  have hcode := TupleCodec.encode_poly.comp hinner
  have hnum := ComputableTidilyInPolyTime.unary_add.comp (hs.prod (ComputableTidilyInPolyTime.const 1))
  have hword := (ComputableTidilyInPolyTime.bitsReplicate true).comp hnum
  unfold argument
  exact TupleCodec.encode_poly.comp (h0.cons' (hword.cons' (hcode.cons' (ComputableTidilyInPolyTime.const []))))

def post (r q : ℕ → ℕ) (u : Word) : Word :=
  let s := field u 0
  if round s<resource r (field s 0).length*queryCount q s then
    tup [((TupleCodec.decodeTuple (field u 1)).getD (round s-stage q s*queryCount q s) [])]
  else tup []

theorem post_poly (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q) :
    ComputableTidilyInPolyTime (post r q) encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have hs := (stage_poly q hq).comp h0
  have hn := round_poly.comp h0
  have hq' := (queryCount_poly q hq).comp h0
  have hr' := (resource_function_pure r hr).comp (h0.comp h0)
  have hlist := TupleCodec.decoder_poly.tidy.comp h1
  have hindex := ComputableTidilyInPolyTime.unary_sub.comp
    (hn.prod (ComputableTidilyInPolyTime.unary_mul.comp (hs.prod hq')))
  have hy : ComputableTidilyInPolyTime
      (fun u : Word => (TupleCodec.decodeTuple (field u 1)).getD
        (round (field u 0)-stage q (field u 0)*queryCount q (field u 0)) []) encBits encBits := by
    exact (ComputableTidilyInPolyTime.listGetD (encA := encBits) (encL := encList encBits) ([] : Word)).comp
      (hlist.prod hindex)
  have hout : ComputableTidilyInPolyTime
      (fun u : Word => tup [(TupleCodec.decodeTuple (field u 1)).getD
        (round (field u 0)-stage q (field u 0)*queryCount q (field u 0)) []]) encBits encBits := by
    exact TupleCodec.encode_poly.comp (hy.cons' (ComputableTidilyInPolyTime.const []))
  have hguard := ComputableTidilyInPolyTime.unary_lt.comp
    (hn.prod (ComputableTidilyInPolyTime.unary_mul.comp (hr'.prod hq')))
  unfold post
  exact ComputableTidilyInPolyTime.ite_decide hguard hout (ComputableTidilyInPolyTime.const (tup []))

theorem argument_encoded (q : ℕ → ℕ) (x : Word) (s : ℕ) (K : List (List Word)) :
    argument q (tup [x,List.replicate (s+1) true,tup (K.map tup)])=
      tup [x,List.replicate (quotient s (resource q x.length)+1) true,
        tup ((unpack (resource q x.length) (quotient s (resource q x.length)) K).map tup)] := by
  simp [argument,completed,stage,round,queryCount,history,field,TupleCodec.decode_tup,
    List.map_map,Function.comp_def]

theorem post_encoded (r q : ℕ → ℕ) (x : Word) (s : ℕ) (K : List (List Word)) (B : List Word) :
    post r q (tup [tup [x,List.replicate (s+1) true,tup (K.map tup)],tup B])=
      if s<resource r x.length*resource q x.length then
        tup [B.getD (s-quotient s (resource q x.length)*resource q x.length) []]
      else tup [] := by
  simp [post,stage,round,queryCount,field,TupleCodec.decode_tup]

theorem uniform (i : ℕ) (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : UniformStudent i f) :
    UniformStudent i (SequentialBatchGame.student r q f) := by
  obtain ⟨F,hF,hFs⟩ := hf
  let C := fun s => F (argument q s)
  have hC : InFP i C := uniform_oracle_function_composition i _ F
    (pure_inFP i _ (argument_poly q hq)) hF
  let G := fun s => post r q (tup [s,C s])
  have hG : InFP i G := uniform_oracle_function_composition i _ (post r q)
    (uniform_oracle_input_retention i C hC) (pure_inFP i _ (post_poly r q hr hq))
  refine ⟨G,hG,?_⟩
  intro x s K
  dsimp only [G,C]
  rw [argument_encoded,hFs,post_encoded]
  simp only [SequentialBatchGame.student]
  split <;> rfl
end StudentTeacher976.Adaptivity.SequentialBatchUniform
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.CausalBatchSequentialization

theorem sequentialize (i : ℕ) (R : SearchRelation) (P : RefutablePresentation i R)
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (hqpos : ∀ n,0<resource q n) (f : Student)
    (hf : UniformStudent i f) (hs : StudentShape P r q f) (hw : StudentWins P r q f) :
    ∃ g : Student,UniformStudent i g ∧
      StudentShape P (fun m => r m*q m) (fun _ => 1) g ∧
      StudentWins P (fun m => r m*q m) (fun _ => 1) g := by
  exact ⟨SequentialBatchGame.student r q f,SequentialBatchUniform.uniform i r q hr hq f hf,
    SequentialBatchGame.shape P r q f hs hqpos,SequentialBatchGame.wins P r q f hw hqpos⟩
end StudentTeacher976.Adaptivity.CausalBatchSequentialization
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) (R : SearchRelation) (P : RefutablePresentation i R)
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (hqpos : ∀ n,0<resource q n) (f : Student)
    (hf : UniformStudent i f) (hs : StudentShape P r q f) (hw : StudentWins P r q f) :
    ∃ g : Student,UniformStudent i g ∧
      StudentShape P (fun m => r m*q m) (fun _ => 1) g ∧
      StudentWins P (fun m => r m*q m) (fun _ => 1) g := CausalBatchSequentialization.sequentialize i R P r q hr hq hqpos f hf hs hw
end
