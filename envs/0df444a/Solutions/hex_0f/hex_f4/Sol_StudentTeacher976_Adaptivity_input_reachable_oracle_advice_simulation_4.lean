-- Prove2me | solution 4 for StudentTeacher976.Adaptivity.input_reachable_oracle_advice_simulation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T01:23:48.732794+00:00
-- url     : https://prove2.me/submissions/70148df0-fba7-4a79-b5e2-adaa9e9302d9

import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Theorems.hex_0f.hex_18.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_composition
import Theorems.hex_9d.hex_57.Thm_StudentTeacher976_Adaptivity_advised_oracle_function_composition
import Theorems.hex_f2.hex_3d.Thm_StudentTeacher976_Adaptivity_advised_causal_oracle_reader_on_domain
import Theorems.hex_45.hex_52.Thm_StudentTeacher976_Adaptivity_native_query_state_transducer_certificate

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
namespace StudentTeacher976.Adaptivity.AdvisedCausalReaderDomain
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)
open AdviceComputations (InFPAdvice)

theorem uniform_advice (i : ℕ) (F : Word → Word) (hF : InFP i F) : InFPAdvice i F := by
  refine ⟨fun s => F (field s 0),0,fun _ => [],
    uniform_oracle_function_composition i _ F (pure_inFP i _ (field_poly 0)) hF,by simp,?_⟩
  intro x
  simp [field,TupleCodec.decode_tup]
theorem pure_advice (i : ℕ) (F : Word → Word) (hF : ComputableTidilyInPolyTime F encBits encBits) :
    InFPAdvice i F := uniform_advice i F (pure_inFP i F hF)


end StudentTeacher976.Adaptivity.AdvisedCausalReaderDomain
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.CausalPositiveReaderData
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)

def query (G : Word → Word) (x : Word) (t : ℕ) (a : Word) : Word :=
  G (tup [x,List.replicate t true,a])
def answers (G : Word → Word) (O : Word → Bool) (x : Word) (n : ℕ) : Word :=
  (List.range n).foldl (fun a t => a++[O (query G x t a)]) []
theorem answers_zero (G : Word → Word) (O : Word → Bool) (x : Word) :
    answers G O x 0=[] := rfl
theorem answers_succ (G : Word → Word) (O : Word → Bool) (x : Word) (n : ℕ) :
    answers G O x (n+1)=answers G O x n++[O (query G x n (answers G O x n))] := by
  simp only [answers,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
theorem answers_length (G : Word → Word) (O : Word → Bool) (x : Word) (n : ℕ) :
    (answers G O x n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [answers_succ,List.length_append,List.length_cons,List.length_nil,ih]

def queries (G : Word → Word) (x a : Word) : List Word :=
  (List.range a.length).map (fun t => query G x t (a.take t))
theorem queries_length (G : Word → Word) (x a : Word) : (queries G x a).length=a.length := by
  simp [queries]
theorem queries_get (G : Word → Word) (x a : Word) (t : ℕ) (ht : t<a.length) :
    (queries G x a).getD t []=query G x t (a.take t) := by
  rw [List.getD_eq_getElem _ _ (by simpa [queries] using ht)]
  simp [queries]

theorem answers_of_trace (G : Word → Word) (O : Word → Bool) (x a : Word)
    (hc : ∀ t<a.length,a.getD t false=O (query G x t (a.take t))) :
    answers G O x a.length=a := by
  have hp : ∀ n≤a.length,answers G O x n=a.take n := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      have ht : n<a.length := by omega
      rw [answers_succ,ih (by omega),List.take_succ_eq_append_getElem ht]
      have he := hc n ht
      rw [List.getD_eq_getElem _ _ ht] at he
      rw [←he]
  simpa using hp a.length le_rfl

theorem answers_take (G : Word → Word) (O : Word → Bool) (x : Word) (n t : ℕ) (ht : t≤n) :
    (answers G O x n).take t=answers G O x t := by
  induction n with
  | zero =>
    have h0 : t=0 := by omega
    subst t
    rfl
  | succ n ih =>
    by_cases h : t≤n
    · rw [answers_succ,List.take_append_of_le_length (by simpa [answers_length] using h),ih h]
    · have : t=n+1 := by omega
      subst t
      simp [answers_length]

theorem actual_trace (G : Word → Word) (O : Word → Bool) (x : Word) (n : ℕ) :
    List.Forall₂ (fun w b => b=O w) (queries G x (answers G O x n)) (answers G O x n) := by
  apply List.forall₂_of_length_eq_of_get (queries_length _ _ _)
  intro t hq ha
  have ht : t<n := by simpa [answers_length] using ha
  have hp := answers_take G O x n (t+1) (by omega)
  rw [answers_succ] at hp
  have hb : (answers G O x n).getD t false=O (query G x t (answers G O x t)) := by
    have hh := congrArg (fun w : Word => w.getD t false) hp
    simpa [List.getD,List.getElem?_take,List.getElem?_append,answers_length] using hh
  have hquery := queries_get G x (answers G O x n) t (by simpa [answers_length])
  rw [answers_take G O x n t (by omega)] at hquery
  change (answers G O x n)[t]=O ((queries G x (answers G O x n))[t])
  simpa only [List.getD_eq_getElem _ _ hq,List.getD_eq_getElem _ _ ha,hquery] using
    (hb.trans (congrArg O hquery.symm))


end StudentTeacher976.Adaptivity.CausalPositiveReaderData
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.AdvisedCausalReaderSimulationConnection
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)
open AdviceComputations (InFPAdvice)
open CausalPositiveReaderData (answers answers_length answers_succ answers_take actual_trace queries queries_get queries_length query)
open AdvisedCausalReaderDomain (pure_advice)

def oracle (Q : Word → Word) (C : Word → Bool) (O : Oracle) (u : Word) : Bool :=
  if C u then O (Q u) else false
def trace (Q : Word → Word) (C : Word → Bool) (O : Oracle) (x : Word) (n : ℕ) : Word :=
  answers id (oracle Q C O) x n
theorem trace_zero (Q : Word → Word) (C : Word → Bool) (O : Oracle) (x : Word) :
    trace Q C O x 0=[] := rfl
theorem trace_succ (Q : Word → Word) (C : Word → Bool) (O : Oracle) (x : Word) (n : ℕ) :
    trace Q C O x (n+1)=trace Q C O x n++[if C (tup [x,List.replicate n true,trace Q C O x n]) then
      O (Q (tup [x,List.replicate n true,trace Q C O x n])) else false] := by
  rw [trace,answers_succ]
  rfl
theorem trace_take (Q : Word → Word) (C : Word → Bool) (O : Oracle) (x : Word) (n t : ℕ) (ht : t≤n) :
    (trace Q C O x n).take t=trace Q C O x t := answers_take id _ x n t ht

theorem trace_coherent (Q : Word → Word) (C : Word → Bool)
    (hcausal : ∀ (x a : Word) (t : ℕ),Q (tup [x,List.replicate t true,a])=
      Q (tup [x,List.replicate t true,a.take t]) ∧
      C (tup [x,List.replicate t true,a])=C (tup [x,List.replicate t true,a.take t]))
    (O : Oracle) (x : Word) (n : ℕ) :
    ∀ t<n,C (tup [x,List.replicate t true,trace Q C O x n])=true →
      (trace Q C O x n).getD t false=O (Q (tup [x,List.replicate t true,trace Q C O x n])) := by
  intro t ht hc
  let a := trace Q C O x n
  have ha : t<a.length := by simpa [a,trace,answers_length]
  have hq : t<(queries id x a).length := by simpa [queries_length]
  have hp := (actual_trace id (oracle Q C O) x n).get hq ha
  change a[t]=oracle Q C O ((queries id x a)[t]) at hp
  have he := queries_get id x a t ha
  change (queries id x a).getD t []=tup [x,List.replicate t true,a.take t] at he
  rw [List.getD_eq_getElem _ _ hq] at he
  rw [he] at hp
  dsimp only [oracle] at hp
  rw [←(hcausal x a t).1,←(hcausal x a t).2] at hp
  change a.getD t false=O (Q (tup [x,List.replicate t true,a]))
  rw [List.getD_eq_getElem _ _ ha]
  have hcf : C (tup [x,List.replicate t true,a])=true := hc
  rwa [if_pos hcf] at hp

def sourceArgument (s : Word) : Word := tup [field s 0,field s 3]
theorem sourceArgument_poly : ComputableTidilyInPolyTime sourceArgument encBits encBits := by
  have h0 := field_poly 0
  have h3 := field_poly 3
  unfold sourceArgument
  apply TupleCodec.encode_poly.comp
  fun_prop

theorem simulate (i : ℕ) (O : Oracle) (F : Word → Word) (hF : InFPAdvice i F)
    (M : OTM) (p : Polynomial ℕ) (A : Set Word)
    (hqueries : ∀ (x : Word),x∈A → ∀ (t : ℕ),t < p.eval x.length →
      let c := M.runCfg O x t
      c.state=3 → (F (tup [x,OTM.readBits c.query c.qhi])).headD false=O (OTM.readBits c.query c.qhi)) :
    ∃ D G : Word → Word,InFPAdvice i D ∧ InFPAdvice i G ∧
      ∀ x,x∈A → D x=[(M.result O x (p.eval x.length)).getD false] ∧
        G x=M.output O x (p.eval x.length) := by
  obtain ⟨Q,D,U,C,hQ,hD,hU,hC,hcausal,hex,hread⟩ := native_query_state_transducer_certificate M p
  let a : Word → ℕ → Word := trace Q C O
  have hs (x : Word) := hread O x (a x (p.eval x.length))
    (trace_coherent Q C hcausal O x _)
  let J : Word → Word := fun s => F (sourceArgument s)
  have hJ : InFPAdvice i J := advised_oracle_function_composition i sourceArgument F
    (pure_advice i _ sourceArgument_poly) hF
  have hcorrect : ∀ x∈A,∀ t<p.eval x.length,C (tup [x,List.replicate t true,a x t])=true →
      (J (tup [x,List.replicate t true,a x t,Q (tup [x,List.replicate t true,a x t])])).headD false=
        O (Q (tup [x,List.replicate t true,a x t])) := by
    intro x hx t ht hc
    let full := a x (p.eval x.length)
    have hp : full.take t=a x t := trace_take Q C O x _ t (by omega)
    have hq := (hcausal x full t).1
    have hcc := (hcausal x full t).2
    rw [hp] at hq hcc
    have hcf : C (tup [x,List.replicate t true,full])=true := hcc.trans hc
    have htstate := ((hs x).2.2 t ht).1.mp hcf
    have htquery := ((hs x).2.2 t ht).2
    have hk := hqueries x hx t ht htstate
    change (F (tup [x,OTM.readBits (M.runCfg O x t).query (M.runCfg O x t).qhi])).headD false=
      O (OTM.readBits (M.runCfg O x t).query (M.runCfg O x t).qhi) at hk
    change (F (sourceArgument (tup [x,List.replicate t true,a x t,Q (tup [x,List.replicate t true,a x t])]))).headD false=_
    have he : sourceArgument (tup [x,List.replicate t true,a x t,Q (tup [x,List.replicate t true,a x t])])=
        tup [x,Q (tup [x,List.replicate t true,a x t])] := by
      simp [sourceArgument,field,TupleCodec.decode_tup]
    rw [he,←hq,htquery]
    exact hk
  obtain ⟨R,hR,hRs⟩ := advised_causal_oracle_reader_on_domain i O Q C hQ hC J hJ p A a
    (trace_zero Q C O) (trace_succ Q C O) hcorrect
  refine ⟨fun x => D (R x),fun x => U (R x),
    advised_oracle_function_composition i R D hR (pure_advice i D hD),
    advised_oracle_function_composition i R U hR (pure_advice i U hU),?_⟩
  intro x hx
  change D (R x)=[(M.result O x (p.eval x.length)).getD false] ∧
    U (R x)=M.output O x (p.eval x.length)
  rw [hRs x hx]
  exact ⟨(hs x).1,(hs x).2.1⟩

end StudentTeacher976.Adaptivity.AdvisedCausalReaderSimulationConnection
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity Turing.MultiTapeTM
open AdviceComputations (InFPAdvice)
theorem solution (i : ℕ) (O : Oracle) (F : Word → Word) (hF : InFPAdvice i F)
    (M : OTM) (p : Polynomial ℕ) (A : Set Word)
    (hqueries : ∀ (x : Word),x∈A → ∀ (t : ℕ),t < p.eval x.length →
      let c := M.runCfg O x t
      c.state=3 → (F (tup [x,OTM.readBits c.query c.qhi])).headD false=O (OTM.readBits c.query c.qhi)) :
    ∃ D G : Word → Word,InFPAdvice i D ∧ InFPAdvice i G ∧
      ∀ x,x∈A → D x=[(M.result O x (p.eval x.length)).getD false] ∧
        G x=M.output O x (p.eval x.length) := AdvisedCausalReaderSimulationConnection.simulate i O F hF M p A hqueries
end
