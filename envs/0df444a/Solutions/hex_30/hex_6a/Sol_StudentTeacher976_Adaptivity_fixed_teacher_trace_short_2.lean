-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.fixed_teacher_trace_short
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T04:31:56.43689+00:00
-- url     : https://prove2.me/submissions/24f249a9-8c3d-4c59-b12d-b8d04639a700

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
import Theorems.hex_20.hex_0a.Thm_StudentTeacher976_Adaptivity_trace_length_le_positive_coordinates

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
open StudentTeacher976.Adaptivity StudentTeacher976.Adaptivity.AdviceSemantic

private theorem winning_history_bound {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (n k q : ℕ) (X : List Word) (hX : TupleShape n k X)
    (hfshape : TupleStudentShape W n k q f)
    (hwin : TupleStudentWins W n k q (normalize W f)) :
    (fixedTrace W f q X k).length < k := by
  classical
  have hle := trace_le W f q X k
  by_contra! hnot
  have hlen : (fixedTrace W f q X k).length = k := by omega
  let Z := fixedTrace W f q X k
  let H := Z.map fun z => List.replicate q z
  have hspec := trace_spec W f q n k X hX k
  have hshape : TupleHistoryShape W n k q k H := by
    refine ⟨by simp [H, Z, hlen], ?_⟩
    intro B hB
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hB
    refine ⟨by simp, ?_⟩
    intro z' hz'
    have : z' = z := (List.mem_replicate.mp hz').2
    subst z'
    exact hspec.1 z hz
  obtain ⟨t, ht, j, hj, htest⟩ := hwin X H hX hshape
  have hpast : (Z.take t).map (fun z => List.replicate q z) = H.take t := by
    simp [H, List.map_take]
  have hteach := hspec.2 t (by omega)
  have hteacher := (teacher_spec W hX hteach).2
  have hpastshape : TupleHistoryShape W n k q t (H.take t) := by
    refine ⟨by simp [H, Z, hlen, Nat.min_eq_left (Nat.le_of_lt ht)], ?_⟩
    intro B hB
    exact hshape.2 B (List.mem_of_mem_take hB)
  have hflen : (normalize W f X t (H.take t)).length = q := by
    simpa [StudentTeacher976.Adaptivity.normalize] using (hfshape.1 X t (H.take t) hX ht hpastshape).1
  have hmem : (normalize W f X t (H.take t)).getD j [] ∈
      normalize W f X t (H.take t) := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  have hget : H.getD t [] = List.replicate q (Z.getD t (0, [])) := by
    have htz : t < Z.length := by simpa [Z, hlen] using ht
    rw [List.getD_eq_getElem _ _ (by simpa [H] using htz)]
    rw [List.getD_eq_getElem Z (0, []) htz]
    simp [H]
  have hreply : (H.getD t []).getD j (0, []) = Z.getD t (0, []) := by
    rw [hget, List.getD_replicate _ hj]
  apply hteacher ((normalize W f X t (H.take t)).getD j [])
  · simpa only [← hpast] using hmem
  · simpa only [hreply, ← hpast] using htest


open scoped Classical
theorem solution {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (n k q : ℕ) (X : List Word) (hX : TupleShape n k X)
    (hfshape : TupleStudentShape W n k q f)
    (hwin : TupleStudentWins W n k q (normalize W f)) :
    (fixedTrace W f q X k).length < k := by
  classical
  have hq : 0<q := by
    by_contra! hq
    have he : q=0 := by omega
    subst q
    let H : List (List TupleReply) := List.replicate k []
    have hH : TupleHistoryShape W n k 0 k H := by
      refine ⟨by simp [H],?_⟩
      intro B hB
      have he : B=[] := (List.mem_replicate.mp hB).2
      subst B
      simp
    obtain ⟨t,ht,j,hj,hpass⟩ := hwin X H hX hH
    omega
  let P := (Finset.range X.length).filter fun j=>∃w,ValidWitness W (X.getD j []) w
  by_cases hsmall : P.card<k
  · have hbound := trace_length_le_positive_coordinates W f n k q hq hfshape X hX k le_rfl
    exact lt_of_le_of_lt hbound hsmall
  · exact winning_history_bound W f n k q X hX hfshape hwin
end
