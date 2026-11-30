-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.trace_length_le_positive_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T04:31:55.328769+00:00
-- url     : https://prove2.me/submissions/56e14025-5a26-4055-8fca-4b1d1aa00aeb

import Definitions.hex_82.hex_3c.Def_StudentTeacher976_Adaptivity_Witness
import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.NormalizationSemantic

 def pool (f : TupleStudent) (X : List Word) (t : ℕ) (H : List (List TupleReply)) (j : ℕ) : List Word :=
   (H.flatten.map fun z => z.2.getD j []) ++ ((f X t H).map fun Z => Z.getD j [])
 noncomputable def selected {i : ℕ} {L : Language} (W : WitnessPresentation i L) (a : Word) (pool : List Word) (fallback : Word) : Word := by
   classical
   exact (pool.find? fun w => decide (ValidWitness W a w)).getD fallback
 noncomputable def row {i : ℕ} {L : Language} (W : WitnessPresentation i L) (f : TupleStudent)
     (X : List Word) (t : ℕ) (H : List (List TupleReply)) (Y : List Word) : List Word :=
   Y.mapIdx fun j y => selected W (X.getD j []) (pool f X t H j) y
 theorem normalize_eq {i : ℕ} {L : Language} (W : WitnessPresentation i L) (f : TupleStudent)
     (X : List Word) (t : ℕ) (H : List (List TupleReply)) :
     normalize W f X t H = (f X t H).map (row W f X t H) := rfl
 theorem selected_cases {i : ℕ} {L : Language} (W : WitnessPresentation i L) (a : Word) (l : List Word) (fallback : Word) :
     selected W a l fallback = fallback ∨ ValidWitness W a (selected W a l fallback) := by
   classical
   unfold selected
   cases hh : l.find? (fun w => decide (ValidWitness W a w)) with
   | none => exact Or.inl rfl
   | some w =>
     right
     simpa only [Option.getD_some] using (show ValidWitness W a w by simpa using List.find?_some hh)
 theorem selected_valid {i : ℕ} {L : Language} (W : WitnessPresentation i L) (a : Word) (l : List Word) (fallback : Word)
     (h : ∃ w ∈ l, ValidWitness W a w) : ValidWitness W a (selected W a l fallback) := by
   classical
   have hs : (l.find? (fun w => decide (ValidWitness W a w))).isSome := by simpa [List.find?_isSome] using h
   obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp hs
   unfold selected
   rw [hw]
   simpa using List.find?_some hw
 theorem row_length {i : ℕ} {L : Language} (W : WitnessPresentation i L) (f : TupleStudent)
     (X : List Word) (t : ℕ) (H : List (List TupleReply)) (Y : List Word) :
     (row W f X t H Y).length = Y.length := by simp [row]
 theorem row_getD {i : ℕ} {L : Language} (W : WitnessPresentation i L) (f : TupleStudent)
     (X : List Word) (t : ℕ) (H : List (List TupleReply)) (Y : List Word) (j : ℕ) (hj : j < Y.length) :
     (row W f X t H Y).getD j [] = selected W (X.getD j []) (pool f X t H j) (Y.getD j []) := by
   rw [List.getD_eq_getElem _ _ (by simpa only [row_length] using hj),List.getD_eq_getElem Y [] hj]
   simp [row]
 theorem test_mono {i : ℕ} {L : Language} (W : WitnessPresentation i L) (f : TupleStudent)
     (X : List Word) (t : ℕ) (H : List (List TupleReply)) (Y : List Word) (hY : Y ∈ f X t H) (z : TupleReply)
     (h : TupleTest W X Y z) : TupleTest W X (row W f X t H Y) z := by
   have hlen := h.1
   refine ⟨(row_length W f X t H Y).trans h.1,?_,?_⟩
   · intro j hj
     rw [row_getD W f X t H Y j (by omega)]
     rcases selected_cases W (X.getD j []) (pool f X t H j) (Y.getD j []) with he | hv
     · rw [he]
       exact h.2.1 j hj
     · exact hv.1
   · intro hj hz
     rw [row_getD W f X t H Y z.1 (by omega)]
     apply selected_valid
     refine ⟨Y.getD z.1 [],?_,h.2.2 hj hz⟩
     exact List.mem_append_right _ (List.mem_map.mpr ⟨Y,hY,rfl⟩)

 theorem wins_normalize {i : ℕ} {L : Language} (W : WitnessPresentation i L) (f : TupleStudent)
     (n k q : ℕ) (hshape : TupleStudentShape W n k q f) (hwin : TupleStudentWins W n k q f) :
     TupleStudentWins W n k q (normalize W f) := by
   intro X H hX hH
   obtain ⟨t,ht,j,hj,hraw⟩ := hwin X H hX hH
   have hHp : TupleHistoryShape W n k q t (H.take t) := by
     refine ⟨by simp [List.length_take,hH.1,Nat.min_eq_left (Nat.le_of_lt ht)],?_⟩
     exact fun B hB => hH.2 B (List.mem_of_mem_take hB)
   have hlen : (f X t (H.take t)).length = q := (hshape.1 X t (H.take t) hX ht hHp).1
   have hjf : j < (f X t (H.take t)).length := by omega
   have hmem : (f X t (H.take t)).getD j [] ∈ f X t (H.take t) := by
     rw [List.getD_eq_getElem _ _ hjf]
     exact List.getElem_mem _
   refine ⟨t,ht,j,hj,?_⟩
   have he : (normalize W f X t (H.take t)).getD j [] = row W f X t (H.take t) ((f X t (H.take t)).getD j []) := by
     rw [normalize_eq,List.getD_eq_getElem _ _ (by simpa using hjf),List.getElem_map,List.getD_eq_getElem _ _ hjf]
   rw [he]
   exact test_mono W f X t (H.take t) _ hmem _ hraw

 theorem shape_normalize {i : ℕ} {L : Language} (W : WitnessPresentation i L) (f : TupleStudent)
     (n k q : ℕ) (hshape : TupleStudentShape W n k q f) : TupleStudentShape W n k q (normalize W f) := by
   constructor
   · intro X t H hX ht hH
     obtain ⟨hlen,hYs⟩ := hshape.1 X t H hX ht hH
     constructor
     · simpa only [normalize_eq,List.length_map] using hlen
     · intro Y' hY'
       rw [normalize_eq] at hY'
       obtain ⟨Y,hY,rfl⟩ := List.mem_map.mp hY'
       have hys := hYs Y hY
       have hYlen := hys.1
       have hXlen := hX.1
       have hraw : TupleTest W X Y (X.length,[]) := by
         refine ⟨hys.1.trans hX.1.symm,?_,?_⟩
         · intro j hj
           have hjY : j < Y.length := by omega
           have hya : Y.getD j [] ∈ Y := by rw [List.getD_eq_getElem _ _ hjY]; exact List.getElem_mem _
           have hxa : X.getD j [] ∈ X := by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _
           rw [hys.2 _ hya,hX.2 _ hxa]
         · intro h; omega
       have htest := test_mono W f X t H Y hY _ hraw
       refine ⟨(row_length W f X t H Y).trans hys.1,?_⟩
       intro a ha
       obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp ha
       have hjX : j < X.length := by rw [row_length,hys.1] at hj; omega
       have hxa : X.getD j [] ∈ X := by rw [List.getD_eq_getElem _ _ hjX]; exact List.getElem_mem _
       have hja := htest.2.1 j hjX
       rw [List.getD_eq_getElem _ _ hj,he,hX.2 _ hxa] at hja
       exact hja
   · intro X t H hX ht
     rw [normalize_eq,hshape.2 X t H hX ht,List.map_nil]

end StudentTeacher976.Adaptivity.NormalizationSemantic
end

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
namespace StudentTeacher976.Adaptivity.TeacherNoRepeat
open NormalizationSemantic

private theorem reply_spec {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (X : List Word) (B : List (List Word)) (z : TupleReply) (hz : teacher W X B=some z) :
    z.1<X.length ∧ ValidWitness W (X.getD z.1 []) (z.2.getD z.1 []) ∧
      ∀Y∈B,¬ValidWitness W (X.getD z.1 []) (Y.getD z.1 []) := by
  classical
  unfold teacher at hz
  obtain ⟨j,hj,hrest⟩ := Option.bind_eq_some_iff.mp hz
  have hjlt := List.mem_range.mp (List.mem_of_find?_eq_some hj)
  have hp : (∃w,ValidWitness W (X.getD j []) w) ∧
      ¬∃Y∈B,ValidWitness W (X.getD j []) (Y.getD j []) := by
    simpa using List.find?_some hj
  obtain ⟨w,hw,hvalid⟩ := AdviceSemantic.leastWitness_spec W hp.1
  simp only [hw,Option.map_some,Option.some.injEq] at hrest
  subst z
  refine ⟨hjlt,?_,?_⟩
  · simpa [List.getD_map,hjlt] using hvalid
  · exact fun Y hY hvalid=>hp.2 ⟨Y,hY,hvalid⟩

theorem trace_reply_spec {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (q n k : ℕ) (X : List Word) (hX : TupleShape n k X) (t : ℕ)
    (z : TupleReply) (hz : z∈fixedTrace W f q X t) :
    z.1<X.length ∧ ValidWitness W (X.getD z.1 []) (z.2.getD z.1 []) := by
  obtain ⟨s,hs,he⟩ := List.mem_iff_getElem.mp hz
  have h := (AdviceSemantic.trace_spec W f q n k X hX t).2 s hs
  rw [List.getD_eq_getElem _ _ hs,he] at h
  exact ⟨(reply_spec W X _ z h).1,(reply_spec W X _ z h).2.1⟩

/-- Before the tuple round budget, a fixed teacher never supplies the same coordinate twice.
No winning-student assumption is used. -/
theorem indices_nodup {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (n k q : ℕ) (hq : 0<q)
    (hs : TupleStudentShape W n k q f) (X : List Word) (hX : TupleShape n k X)
    (t : ℕ) (ht : t≤k) : ((fixedTrace W f q X t).map Prod.fst).Nodup := by
  classical
  induction t with
  | zero=>simp [fixedTrace]
  | succ t ih=>
    have hnd := ih (by omega)
    rw [fixedTrace]
    split
    · exact hnd
    · rename_i hfull
      split
      · exact hnd
      · rename_i z hz
        have hlen : (fixedTrace W f q X t).length=t := by
          have := AdviceSemantic.trace_le W f q X t
          omega
        let H := (fixedTrace W f q X t).map fun w=>List.replicate q w
        have hH : TupleHistoryShape W n k q t H := by
          refine ⟨by simp [H,hlen],?_⟩
          intro B hB
          obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hB
          refine ⟨by simp,?_⟩
          intro w' hw'
          have heq : w'=w := (List.mem_replicate.mp hw').2
          subst w'
          exact (AdviceSemantic.trace_spec W f q n k X hX t).1 w hw
        have hraw := hs.1 X t H hX (by omega) hH
        have hnonempty : f X t H≠[] := by intro he;rw [he] at hraw;simpa using hq.ne' hraw.1.symm
        obtain ⟨U,hU⟩ := List.exists_mem_of_ne_nil _ hnonempty
        have hnew := reply_spec W X _ z hz
        have hnot : z.1∉(fixedTrace W f q X t).map Prod.fst := by
          intro hm
          obtain ⟨w,hw,hi⟩ := List.mem_map.mp hm
          have hwv := (trace_reply_spec W f q n k X hX t w hw).2
          have hwH : w∈H.flatten := List.mem_flatten.mpr ⟨List.replicate q w,
            List.mem_map.mpr ⟨w,hw,rfl⟩,by simp [hq.ne']⟩
          have hY : row W f X t H U∈normalize W f X t H := by
            rw [normalize_eq]
            exact List.mem_map.mpr ⟨U,hU,rfl⟩
          apply hnew.2.2 _ hY
          have hUlen : U.length=X.length := (hraw.2 U hU).1.trans hX.1.symm
          rw [row_getD W f X t H U z.1 (by rw [hUlen];exact hnew.1)]
          apply selected_valid
          refine ⟨w.2.getD z.1 [],List.mem_append_left _ (List.mem_map.mpr ⟨w,hwH,rfl⟩),?_⟩
          simpa only [hi] using hwv
        simpa using hnd.concat hnot
end StudentTeacher976.Adaptivity.TeacherNoRepeat
end

section
set_option autoImplicit false
open scoped Classical
namespace StudentTeacher976.Adaptivity.PositiveCoordinateTraceBound

/-- Each nonterminal reply consumes a distinct positive coordinate; negative
coordinates never contribute to the possible trace length. -/
theorem bound {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (n k q : ℕ) (hq : 0<q)
    (hs : TupleStudentShape W n k q f) (X : List Word) (hX : TupleShape n k X)
    (t : ℕ) (ht : t≤k) :
    (fixedTrace W f q X t).length≤
      ((Finset.range X.length).filter fun j=>∃w,ValidWitness W (X.getD j []) w).card := by
  classical
  have hnd := TeacherNoRepeat.indices_nodup W f n k q hq hs X hX t ht
  have hsub : ((fixedTrace W f q X t).map Prod.fst).toFinset⊆
      (Finset.range X.length).filter fun j=>∃w,ValidWitness W (X.getD j []) w := by
    intro j hj
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
    have h := TeacherNoRepeat.trace_reply_spec W f q n k X hX t z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h.1,⟨z.2.getD z.1 [],h.2⟩⟩
  calc
    (fixedTrace W f q X t).length=((fixedTrace W f q X t).map Prod.fst).toFinset.card := by
      rw [List.toFinset_card_of_nodup hnd,List.length_map]
    _≤_ := Finset.card_le_card hsub
end StudentTeacher976.Adaptivity.PositiveCoordinateTraceBound
end

section
open StudentTeacher976.Adaptivity
open scoped Classical
theorem solution {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (n k q : ℕ) (hq : 0<q)
    (hs : TupleStudentShape W n k q f) (X : List Word) (hX : TupleShape n k X)
    (t : ℕ) (ht : t≤k) :
    (fixedTrace W f q X t).length≤
      ((Finset.range X.length).filter fun j=>∃w,ValidWitness W (X.getD j []) w).card := PositiveCoordinateTraceBound.bound W f n k q hq hs X hX t ht
end
