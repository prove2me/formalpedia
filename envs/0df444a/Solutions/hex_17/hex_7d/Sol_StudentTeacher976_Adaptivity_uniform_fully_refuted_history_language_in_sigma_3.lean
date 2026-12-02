-- Prove2me | solution 3 for StudentTeacher976.Adaptivity.uniform_fully_refuted_history_language_in_sigma
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T12:02:09.21488+00:00
-- url     : https://prove2.me/submissions/2b1a2614-dd1b-4871-801c-e97653516156

import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Theorems.hex_4c.hex_3c.Thm_StudentTeacher976_Adaptivity_uniform_fully_refuted_history_certificate_search
import Theorems.hex_fd.hex_c9.Thm_StudentTeacher976_Adaptivity_clocked_oracle_language_in_next_level
import Theorems.hex_ff.hex_2a.Thm_StudentTeacher976_Adaptivity_sigma_bounded_existential_closure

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
namespace StudentTeacher976.Adaptivity.RefutedHistorySigmaViaSearch
open QAdvFew.PoQOracle
private theorem pair_mem (V : Word→Word→Prop) (x z : Word) :
    (∃ a b,tup [x,z]=tup [a,b] ∧ V a b) ↔ V x z := by
  constructor
  · rintro ⟨a,b,he,hv⟩
    have hd := congrArg TupleCodec.decodeTuple he
    simp only [TupleCodec.decode_tup,List.cons.injEq,and_true] at hd
    obtain ⟨rfl,rfl⟩ := hd
    exact hv
  · exact fun hv => ⟨x,z,rfl,hv⟩

theorem language (i : ℕ) (test : Word→Word→Word→Prop)
    (heff : {s | ∃ x y z,s=tup [x,y,z] ∧ test x y z}∈Delta i) (c : Polynomial ℕ)
    (r q : ℕ→ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : UniformStudent i f)
    (hcount : ∀ (x : Word) (t : ℕ) (H : List (List Word)),t<resource r x.length →
      HistoryShape t (resource q x.length) (c.eval x.length) H →
      (f x t H).length=resource q x.length) :
    {x : Word | ∃ H : List (List Word),
      HistoryShape (resource r x.length) (resource q x.length) (c.eval x.length) H ∧
      ∀ t,t<resource r x.length → ∀ j,j<resource q x.length →
        ¬test x ((f x t (H.take t)).getD j []) ((H.getD t []).getD j [])}∈StudentTeacher976.Adaptivity.Sigma (i+1) := by
  obtain ⟨b,E,V,D,G,hE,hV,hD,hG,hVs,hcomplete,hGs⟩ :=
    uniform_fully_refuted_history_certificate_search i test heff c r q hr hq f hf hcount
  let S : Language := {s | ∃ x z,s=tup [x,z] ∧ V x z}
  have hS : S∈Sigma (i+1) := by
    obtain ⟨O,M,p,hO,ht,he⟩ := hV
    have h := clocked_oracle_language_in_next_level i O hO M p
    have heq : S={x : Word | M.result O x (p.eval x.length)=some true} := Set.ext he
    rwa [←heq] at h
  have h := sigma_bounded_existential_closure i S hS b
  have heq : {x : Word | ∃ z : Word,z.length=b.eval x.length ∧ tup [x,z]∈S}=
      {x : Word | ∃ H : List (List Word),
        HistoryShape (resource r x.length) (resource q x.length) (c.eval x.length) H ∧
        ∀ t,t<resource r x.length → ∀ j,j<resource q x.length →
          ¬test x ((f x t (H.take t)).getD j []) ((H.getD t []).getD j [])} := by
    ext x
    change (∃ z : Word,z.length=b.eval x.length ∧
      (∃ a b,tup [x,z]=tup [a,b] ∧ V a b)) ↔ _
    simp only [pair_mem]
    exact (hcomplete x).symm
  rwa [heq] at h
end StudentTeacher976.Adaptivity.RefutedHistorySigmaViaSearch
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) (test : Word → Word → Word → Prop)
    (heff : {s | ∃ x y z,s=tup [x,y,z] ∧ test x y z}∈Delta i) (c : Polynomial ℕ)
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : UniformStudent i f)
    (hcount : ∀ (x : Word) (t : ℕ) (H : List (List Word)),t<resource r x.length →
      HistoryShape t (resource q x.length) (c.eval x.length) H →
      (f x t H).length=resource q x.length) :
    {x : Word | ∃ H : List (List Word),
      HistoryShape (resource r x.length) (resource q x.length) (c.eval x.length) H ∧
      ∀ t,t<resource r x.length → ∀ j,j<resource q x.length →
        ¬test x ((f x t (H.take t)).getD j []) ((H.getD t []).getD j [])}∈StudentTeacher976.Adaptivity.Sigma (i+1) := RefutedHistorySigmaViaSearch.language i test heff c r q hr hq f hf hcount
end
