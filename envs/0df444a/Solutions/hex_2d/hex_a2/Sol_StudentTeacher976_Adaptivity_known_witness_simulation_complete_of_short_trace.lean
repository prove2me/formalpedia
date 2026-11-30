-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.known_witness_simulation_complete_of_short_trace
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T05:18:13.748942+00:00
-- url     : https://prove2.me/submissions/ef0dcfd9-e76e-4505-87af-420a2b1415aa

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
import Definitions.hex_09.hex_8b.Def_StudentTeacher976_Adaptivity_KnownWitnessSimulation
import Theorems.hex_7e.hex_fe.Thm_StudentTeacher976_Adaptivity_teacher_terminal_iff_positive_coverage
import Theorems.hex_a6.hex_84.Thm_StudentTeacher976_Adaptivity_known_teacher_reproduces_omitted_reply

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.AdviceSemantic
theorem words_spec (n : ℕ) (w : Word) : w ∈ wordsOfLength n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [wordsOfLength, List.length_eq_zero_iff]
  | succ n ih =>
    cases w with
    | nil => simp [wordsOfLength]
    | cons b w =>
      cases b <;> simp [wordsOfLength, ih]

theorem leastWitness_spec {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    {x : Word} (hx : ∃ y, ValidWitness W x y) :
    ∃ y, leastWitness W x = some y ∧ ValidWitness W x y := by
  classical
  obtain ⟨y, hylen, hy⟩ := hx
  have hex : ∃ y ∈ wordsOfLength (W.length.eval x.length), W.test x y :=
    ⟨y, (words_spec _ _).mpr hylen, hy⟩
  have hn : (leastWitness W x).isSome := by
    simpa [leastWitness, List.find?_isSome] using hex
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hn
  refine ⟨z, hz, ?_⟩
  have hmem := List.mem_of_find?_eq_some (show _ = some z from hz)
  have htest := List.find?_some (show _ = some z from hz)
  exact ⟨(words_spec _ _).mp hmem, of_decide_eq_true htest⟩

theorem teacher_spec {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    {n k : ℕ} {X : List Word} (hX : TupleShape n k X)
    {B : List (List Word)} {z : TupleReply} (hz : teacher W X B = some z) :
    ReplyShape W n k z ∧ ∀ Y ∈ B, ¬ TupleTest W X Y z := by
  classical
  unfold teacher at hz
  obtain ⟨j, hj, hrest⟩ := Option.bind_eq_some_iff.mp hz
  have hjprop := List.find?_some hj
  have hjmem := List.mem_of_find?_eq_some hj
  have hjlt : j < X.length := List.mem_range.mp hjmem
  have hjp : (∃ w, ValidWitness W (X.getD j []) w) ∧
      ¬ ∃ Y ∈ B, ValidWitness W (X.getD j []) (Y.getD j []) := by
    simpa using hjprop
  obtain ⟨w, hw, hvalid⟩ := leastWitness_spec W hjp.1
  simp only [hw, Option.map_some, Option.some.injEq] at hrest
  subst z
  have hlen : ∀ j < X.length, (X.getD j []).length = n := by
    intro j hj
    apply hX.2
    rw [List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem _
  constructor
  · refine ⟨by simpa [hX.1] using hjlt, ?_, ?_⟩
    · simp [TupleShape, hX.1]
    · intro y hy
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
      have halt := List.mem_range.mp ha
      by_cases h : a = j
      · subst a
        rw [if_pos rfl]
        exact hvalid.1.trans (congrArg (fun l => W.length.eval l) (hlen j hjlt))
      · simp only [if_neg h, List.length_replicate, hlen a halt]
  · intro Y hY htest
    apply hjp.2
    refine ⟨Y, hY, htest.2.2 hjlt ?_⟩
    simpa [List.getD_map, hjlt] using hvalid

theorem trace_le {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (q : ℕ) (X : List Word) (t : ℕ) :
    (fixedTrace W f q X t).length ≤ t := by
  induction t with
  | zero => simp [fixedTrace]
  | succ t ih =>
    simp only [fixedTrace]
    split
    · omega
    · split <;> simp_all <;> omega

theorem trace_spec {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (q n k : ℕ) (X : List Word) (hX : TupleShape n k X) (t : ℕ) :
    (∀ z ∈ fixedTrace W f q X t, ReplyShape W n k z) ∧
    ∀ s, s < (fixedTrace W f q X t).length →
      teacher W X (normalize W f X s
        (((fixedTrace W f q X t).take s).map fun z => List.replicate q z)) =
        some ((fixedTrace W f q X t).getD s (0, [])) := by
  classical
  induction t with
  | zero => simp [fixedTrace]
  | succ t ih =>
    rw [fixedTrace]
    split
    · exact ih
    · rename_i hfull
      have hlen : (fixedTrace W f q X t).length = t := by
        have := trace_le W f q X t
        omega
      split
      · exact ih
      · rename_i z hz
        constructor
        · intro z' hz'
          rcases List.mem_append.mp hz' with h | h
          · exact ih.1 z' h
          · have heq : z' = z := by simpa using h
            subst z'
            exact (teacher_spec W hX hz).1
        · intro s hs
          have hsle : s ≤ t := by simpa [hlen] using hs
          by_cases hst : s < t
          · rw [List.take_append_of_le_length (by omega), List.getD_append _ _ _ _ (by omega)]
            exact ih.2 s (by omega)
          · have heq : s = t := by omega
            subst s
            rw [List.take_append_of_le_length (by omega), List.getD_append_right _ _ _ _ (by omega)]
            have htake : (fixedTrace W f q X t).take t = fixedTrace W f q X t :=
              List.take_of_length_le (by omega)
            rw [htake]
            simpa [hlen] using hz


end StudentTeacher976.Adaptivity.AdviceSemantic
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.ShortTraceOperational
theorem terminal_before {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (q : ℕ) (X : List Word) (k : ℕ)
    (hshort : (fixedTrace W f q X k).length < k) :
    ∃ t < k, (fixedTrace W f q X t).length = t ∧
      teacher W X (normalize W f X t
        ((fixedTrace W f q X t).map fun z => List.replicate q z)) = none := by
  induction k with
  | zero => simp at hshort
  | succ k ih =>
    by_cases hs : (fixedTrace W f q X k).length < k
    · obtain ⟨t,ht,hlen,hterm⟩ := ih hs
      exact ⟨t,by omega,hlen,hterm⟩
    · have hlen : (fixedTrace W f q X k).length = k := by
        have := AdviceSemantic.trace_le W f q X k
        omega
      refine ⟨k,by omega,hlen,?_⟩
      rw [fixedTrace, if_neg hs] at hshort
      cases ht : teacher W X (normalize W f X k
          ((fixedTrace W f q X k).map fun z => List.replicate q z)) with
      | none => rfl
      | some z => simp [ht,hlen] at hshort

theorem stabilizes {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (q : ℕ) (X : List Word) (k : ℕ)
    (hshort : (fixedTrace W f q X k).length<k) :
    ∃t<k,(fixedTrace W f q X t).length=t ∧
      teacher W X (normalize W f X t ((fixedTrace W f q X t).map fun z=>List.replicate q z))=none ∧
      (∀ s : ℕ, t ≤ s → fixedTrace W f q X s = fixedTrace W f q X t) := by
  obtain ⟨t,ht,hlen,hterm⟩ := terminal_before W f q X k hshort
  refine ⟨t,ht,hlen,hterm,?_⟩
  have stable : ∀ d : ℕ,fixedTrace W f q X (t+d)=fixedTrace W f q X t := by
    intro d
    induction d with
    | zero=>simp
    | succ d ih=>
      rw [Nat.add_succ,fixedTrace,ih]
      cases d with
      | zero=>simp only [Nat.add_zero,hlen,lt_self_iff_false,if_false,hterm]
      | succ d=>rw [if_pos (by omega)]
  intro s hs
  simpa only [Nat.add_sub_of_le hs] using stable (s-t)

theorem path {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (q : ℕ) (X : List Word) (t : ℕ) :
    ∀ s, s <(fixedTrace W f q X t).length →
      teacher W X (normalize W f X s (((fixedTrace W f q X t).take s).map fun z=>List.replicate q z))=
        some ((fixedTrace W f q X t).getD s (0,[])) := by
  classical
  induction t with
  | zero=>simp [fixedTrace]
  | succ t ih=>
    rw [fixedTrace]
    split
    · exact ih
    · rename_i hfull
      have hlen : (fixedTrace W f q X t).length=t := by
        have := AdviceSemantic.trace_le W f q X t
        omega
      split
      · exact ih
      · rename_i z hz
        intro s hs
        have hsle : s≤t := by simpa [hlen] using hs
        by_cases hst : s<t
        · rw [List.take_append_of_le_length (by omega),List.getD_append _ _ _ _ (by omega)]
          exact ih s (by omega)
        · have heq : s=t := by omega
          subst s
          rw [List.take_append_of_le_length (by omega),List.getD_append_right _ _ _ _ (by omega)]
          have htake : (fixedTrace W f q X t).take t=fixedTrace W f q X t := List.take_of_length_le (by omega)
          rw [htake]
          simpa [hlen] using hz

end StudentTeacher976.Adaptivity.ShortTraceOperational
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.KnownShortTraceComplete
open AdviceRecognizer
private theorem path_complete {i : ℕ} {L : Language} (W : WitnessPresentation i L)
     (f : TupleStudent) (q : ℕ) (X : List Word) (x : Word) (wit : Word → Word)
     (P : List TupleReply) (budget t : ℕ) (Z : List TupleReply) (hb : P.length < budget)
     (hpath : ∀ s < P.length, AdviceSemantic.knownTeacher W X x wit
       (normalize W f X (t+s) ((Z++P.take s).map fun z => List.replicate q z)) = some (P.getD s (0,[])))
     (hwin : HasWitness W X x
       (normalize W f X (t+P.length) ((Z++P).map fun z => List.replicate q z))) :
     recognizes W f q X x wit budget t Z=true := by
   classical
   induction P generalizing budget t Z with
   | nil =>
     cases budget with
     | zero => simp at hb
     | succ b =>
       have hw : HasWitness W X x (normalize W f X t (Z.map fun z => List.replicate q z)) := by simpa using hwin
       simp only [recognizes]
       try dsimp only
       rw [if_pos hw]
   | cons z P ih =>
     cases budget with
     | zero => simp at hb
     | succ b =>
       rw [recognizes]
       try dsimp only
       split
       · rfl
       · have hfirst := hpath 0 (by simp)
         simp only [Nat.add_zero,List.take_zero,List.append_nil,List.getD_cons_zero] at hfirst
         rw [hfirst]
         apply ih b (t+1) (Z++[z]) (by simpa using hb)
         · intro s hs
           have hh := hpath (s+1) (by simpa using hs)
           simpa only [List.take_succ_cons,List.getD_cons_succ,List.append_assoc,List.singleton_append,
             Nat.add_assoc,Nat.add_comm 1 s] using hh
         · simpa only [List.length_cons,List.append_assoc,List.singleton_append,Nat.add_assoc,Nat.add_comm 1 P.length] using hwin

/-- Semantic completeness of the known-witness recognizer from the actual short run.
No uniformity, student-shape or universal-history winning condition is needed here. -/
theorem complete {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (q : ℕ) (X : List Word) (x : Word) (wit : Word→Word) (budget : ℕ)
    (hx : x∈X) (hpos : ∃w,ValidWitness W x w)
    (hshort : (fixedTrace W f q X budget).length<budget)
    (havoid : ∀z∈fixedTrace W f q X budget,X.getD z.1 []≠x)
    (hknown : ∀a∈X,a≠x → leastWitness W a=some (wit a)) :
    recognizes W f q X x wit budget 0 []=true := by
  classical
  obtain ⟨t,ht,hlen,hterm,hstable⟩ := ShortTraceOperational.stabilizes W f q X budget hshort
  let P := fixedTrace W f q X t
  have hPlen : P.length=t := hlen
  have hidx : X.idxOf x<X.length := List.idxOf_lt_length_iff.mpr hx
  have hxj : X.getD (X.idxOf x) []=x := by
    rw [List.getD_eq_getElem _ _ hidx]
    exact List.getElem_idxOf hidx
  apply path_complete W f q X x wit P budget 0 [] (by omega)
  · intro s hs
    have hteach := ShortTraceOperational.path W f q X t s hs
    have hmem : P.getD s (0,[])∈P := by rw [List.getD_eq_getElem _ _ hs];exact List.getElem_mem _
    have hax := havoid (P.getD s (0,[])) (by rw [hstable budget ht.le];exact hmem)
    have hc := known_teacher_reproduces_omitted_reply W X x wit _ _ hknown hteach hax
    simpa only [Nat.zero_add,List.nil_append] using hc
  · obtain ⟨Y,hY,hy⟩ := (teacher_terminal_iff_positive_coverage W X
      (normalize W f X t (P.map fun z=>List.replicate q z))).mp hterm
        (X.idxOf x) hidx (hxj.symm ▸ hpos)
    have hw : HasWitness W X x (normalize W f X t (P.map fun z=>List.replicate q z)) := by
      refine ⟨Y,hY,?_⟩
      simpa only [hxj] using hy
    simpa only [Nat.zero_add,List.nil_append,hPlen] using hw
end StudentTeacher976.Adaptivity.KnownShortTraceComplete
end

section
open StudentTeacher976.Adaptivity StudentTeacher976.Adaptivity.AdviceRecognizer
theorem solution {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (q : ℕ) (X : List Word) (x : Word) (wit : Word→Word) (budget : ℕ)
    (hx : x∈X) (hpos : ∃w,ValidWitness W x w)
    (hshort : (fixedTrace W f q X budget).length<budget)
    (havoid : ∀z∈fixedTrace W f q X budget,X.getD z.1 []≠x)
    (hknown : ∀a∈X,a≠x → leastWitness W a=some (wit a)) :
    recognizes W f q X x wit budget 0 []=true := KnownShortTraceComplete.complete W f q X x wit budget hx hpos hshort havoid hknown
end
