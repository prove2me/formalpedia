-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.one_round_iff_uniform_candidate_pool
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T09:43:35.179286+00:00
-- url     : https://prove2.me/submissions/e2b2b643-61d6-4398-9d4b-503af0184903

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Theorems.hex_df.hex_52.Thm_StudentTeacher976_Adaptivity_parallel_batch_validity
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
namespace StudentTeacher976.Adaptivity.StaticPoolCharacterization
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)

def initial (x : Word) : Word := tup [x,[true],tup []]
theorem initial_poly : ComputableTidilyInPolyTime initial encBits encBits := by
  unfold initial
  apply TupleCodec.encode_poly.comp
  fun_prop


theorem valid_batch {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (q : ℕ→ℕ) (f : Student) (hshape : StudentShape P (fun _ => 1) q f)
    (hwin : StudentWins P (fun _ => 1) q f) (x : Word) :
    ∃ y∈f x 0 [],R x y := by
  obtain ⟨b,hb⟩ := hshape.1
  have hcount : (f x 0 []).length=resource q x.length :=
    (hb x 0 [] (by simp [resource]) ⟨rfl,by simp⟩).1
  have hex := (parallel_batch_validity P x (fun j => (f x 0 []).getD j []) (resource q x.length)).mp
    (by
      intro B hB hw
      have hH : HistoryShape 1 (resource q x.length) (P.refutationLength.eval x.length) [B] := by
        refine ⟨rfl,?_⟩
        intro C hC
        have he : C=B := by simpa using hC
        subst C
        exact ⟨hB,hw⟩
      obtain ⟨t,ht,j,hj,hpass⟩ := hwin x [B] (by simpa [resource] using hH)
      have ht0 : t=0 := by simpa [resource] using Nat.eq_zero_of_le_zero (by simpa [resource] using Nat.le_of_lt_succ ht)
      subst t
      exact ⟨j,hj,by simpa using hpass⟩)
  obtain ⟨j,hj,hvalid⟩ := hex
  have hjf : j<(f x 0 []).length := by rw [hcount];exact hj
  refine ⟨(f x 0 []).getD j [],?_,hvalid⟩
  rw [List.getD_eq_getElem _ _ hjf]
  exact List.getElem_mem _


def static (B : Word→Word) : Student := fun x t _ =>
  if t=0 then TupleCodec.decodeTuple (B x) else []

def gate (s : Word) : Word := [decide ((field s 1).length=1)]
theorem gate_poly : ComputableTidilyInPolyTime gate encBits encBits := by
  have h1 := field_poly 1
  unfold gate
  apply ComputableTidilyInPolyTime.bitsCons
  · fun_prop
  · exact ComputableTidilyInPolyTime.const []

theorem static_uniform (i : ℕ) (B : Word→Word) (hB : InFP i B)
    (hcanon : ∀ x,B x=tup (TupleCodec.decodeTuple (B x))) :
    UniformStudent i (static B) := by
  let T := fun s : Word => if (field s 1).length=1 then B (field s 0) else []
  have hcall := uniform_oracle_function_composition i (fun s => field s 0) B
    (pure_inFP i _ (field_poly 0)) hB
  have hcond := uniform_oracle_function_conditional i gate (fun s => B (field s 0)) (fun _ => [])
    (pure_inFP i _ gate_poly) hcall (pure_inFP i _ (ComputableTidilyInPolyTime.const []))
  have he : (fun s => if (gate s).headD false then B (field s 0) else [])=T := by
    funext s
    by_cases h : (field s 1).length=1 <;> simp [gate,T,h]
  have hT : InFP i T := by rwa [he] at hcond
  refine ⟨T,hT,?_⟩
  intro x t H
  change (if (field (tup [x,List.replicate (t+1) true,tup (H.map tup)]) 1).length=1 then
    B (field (tup [x,List.replicate (t+1) true,tup (H.map tup)]) 0) else [])=_
  simp only [field,TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ,List.length_replicate]
  by_cases ht : t=0
  · subst t
    simpa [static] using hcanon x
  · have hn : t+1≠1 := by omega
    simp [static,ht,hn,tup]

theorem characterization (i : ℕ) (R : SearchRelation) (q : ℕ→ℕ) :
    R∈ST i (fun _ => 1) q ↔
      Nonempty (RefutablePresentation i R) ∧
      ∃ B : Word→Word,∃ b : Polynomial ℕ,InFP i B ∧ ∀ x,
        ∃ C : List Word,B x=tup C ∧ C.length=resource q x.length ∧
          (∀ y∈C,y.length ≤ b.eval x.length) ∧ ∃ y∈C,R x y := by
  constructor
  · rintro ⟨P,f,⟨U,hU,hUs⟩,hshape,hwin⟩
    obtain ⟨b,hb⟩ := hshape.1
    refine ⟨⟨P⟩,fun x => U (initial x),b,uniform_oracle_function_composition i initial U
      (pure_inFP i _ initial_poly) hU,?_⟩
    intro x
    have hc := hb x 0 [] (by simp [resource]) ⟨rfl,by simp⟩
    refine ⟨f x 0 [],?_,hc.1,hc.2,valid_batch P q f hshape hwin x⟩
    simpa [initial] using hUs x 0 []
  · rintro ⟨⟨P⟩,B,b,hB,hpool⟩
    have hcanon : ∀ x,B x=tup (TupleCodec.decodeTuple (B x)) := by
      intro x
      obtain ⟨C,hC,_,_,_⟩ := hpool x
      rw [hC,TupleCodec.decode_tup]
    have hc (x : Word) : (TupleCodec.decodeTuple (B x)).length=resource q x.length ∧
        (∀ y∈TupleCodec.decodeTuple (B x),y.length ≤ b.eval x.length) ∧
        ∃ y∈TupleCodec.decodeTuple (B x),R x y := by
      obtain ⟨C,hC,hcount,hbound,hhit⟩ := hpool x
      simpa only [hC,TupleCodec.decode_tup] using And.intro hcount (And.intro hbound hhit)
    refine ⟨P,static B,static_uniform i B hB hcanon,?_,?_⟩
    · refine ⟨⟨b,?_⟩,?_⟩
      · intro x t H ht _
        have ht0 : t=0 := by
          have hh : t<1 := by simpa [resource] using ht
          omega
        subst t
        simpa only [static,↓reduceIte] using And.intro (hc x).1 (hc x).2.1
      · intro x t H ht
        have ht0 : t≠0 := by
          have hh : 1 ≤ t := by simpa [resource] using ht
          omega
        simp [static,ht0]
    · intro x H hH
      obtain ⟨y,hy,hRy⟩ := (hc x).2.2
      obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hy
      have hjQ : j<resource q x.length := by rwa [(hc x).1] at hj
      have htH : 0<H.length := by rw [hH.1];simp [resource]
      have hBmem : H.getD 0 []∈H := by
        rw [List.getD_eq_getElem _ _ htH]
        exact List.getElem_mem _
      have hBshape := hH.2 _ hBmem
      have hjB : j<(H.getD 0 []).length := by rw [hBshape.1];exact hjQ
      have hz : ((H.getD 0 []).getD j []).length=P.refutationLength.eval x.length :=
        hBshape.2 _ (by rw [List.getD_eq_getElem _ _ hjB];exact List.getElem_mem _)
      refine ⟨0,by simp [resource],j,hjQ,?_⟩
      have hyget : (TupleCodec.decodeTuple (B x)).getD j []=y := by
        rw [List.getD_eq_getElem _ _ hj]
        exact he
      change P.test x ((TupleCodec.decodeTuple (B x)).getD j []) ((H.getD 0 []).getD j [])
      rw [hyget]
      exact (P.represents x y).mp hRy _ hz
end StudentTeacher976.Adaptivity.StaticPoolCharacterization
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) (R : SearchRelation) (q : ℕ→ℕ) :
    R∈ST i (fun _ => 1) q ↔
      Nonempty (RefutablePresentation i R) ∧
      ∃ B : Word→Word,∃ b : Polynomial ℕ,InFP i B ∧ ∀ x,
        ∃ C : List Word,B x=tup C ∧ C.length=resource q x.length ∧
          (∀ y∈C,y.length ≤ b.eval x.length) ∧ ∃ y∈C,R x y := StaticPoolCharacterization.characterization i R q
end
