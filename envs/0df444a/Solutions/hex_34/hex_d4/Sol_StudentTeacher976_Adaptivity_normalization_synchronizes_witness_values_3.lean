-- Prove2me | solution 3 for StudentTeacher976.Adaptivity.normalization_synchronizes_witness_values
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T16:12:08.376653+00:00
-- url     : https://prove2.me/submissions/c240dadd-508f-4adb-bb76-542b85215dc4

import Definitions.hex_82.hex_3c.Def_StudentTeacher976_Adaptivity_Witness
import Theorems.hex_b6.hex_a0.Thm_StudentTeacher976_Adaptivity_tuple_student_normalization_idempotent_all_batches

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
namespace StudentTeacher976.Adaptivity.NormalizationCoherenceViaUnshapedIdempotence
open NormalizationSemantic
theorem coherent {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (X : List Word) (t : ℕ) (H : List (List TupleReply))
    (hshape : ∀ Y∈f X t H,Y.length=X.length)
    (j : ℕ) (hj : j<X.length) (Y Z : List Word)
    (hY : Y∈normalize W f X t H) (hZ : Z∈normalize W f X t H)
    (hv : ValidWitness W (X.getD j []) (Y.getD j [])) : Y.getD j []=Z.getD j [] := by
  classical
  have hshapeN : ∀ U∈normalize W f X t H,U.length=X.length := by
    intro U hU
    rw [NormalizationSemantic.normalize_eq] at hU
    obtain ⟨V,hV,rfl⟩ := List.mem_map.mp hU
    exact (row_length W f X t H V).trans (hshape V hV)
  have he := tuple_student_normalization_idempotent_all_batches W f X t H
  have hYN : Y∈normalize W (normalize W f) X t H := by rw [he];exact hY
  have hZN : Z∈normalize W (normalize W f) X t H := by rw [he];exact hZ
  have hpool : Y.getD j []∈pool (normalize W f) X t H j :=
    List.mem_append_right _ (List.mem_map.mpr ⟨Y,hY,rfl⟩)
  have hsome : ((pool (normalize W f) X t H j).find?
      (fun w => decide (ValidWitness W (X.getD j []) w))).isSome :=
    List.find?_isSome.mpr ⟨Y.getD j [],hpool,by simpa using hv⟩
  obtain ⟨v,hfind⟩ := Option.isSome_iff_exists.mp hsome
  rw [NormalizationSemantic.normalize_eq] at hYN hZN
  obtain ⟨U,hU,rfl⟩ := List.mem_map.mp hYN
  obtain ⟨V,hV,rfl⟩ := List.mem_map.mp hZN
  rw [row_getD W (normalize W f) X t H U j (by rw [hshapeN U hU];exact hj),
    row_getD W (normalize W f) X t H V j (by rw [hshapeN V hV];exact hj)]
  simp only [selected,hfind,Option.getD_some]
end StudentTeacher976.Adaptivity.NormalizationCoherenceViaUnshapedIdempotence
end

section
open StudentTeacher976.Adaptivity
theorem solution {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (X : List Word) (t : ℕ) (H : List (List TupleReply))
    (hshape : ∀ Y∈f X t H,Y.length=X.length)
    (j : ℕ) (hj : j<X.length) (Y Z : List Word)
    (hY : Y∈normalize W f X t H) (hZ : Z∈normalize W f X t H)
    (hv : ValidWitness W (X.getD j []) (Y.getD j [])) : Y.getD j []=Z.getD j []  := NormalizationCoherenceViaUnshapedIdempotence.coherent W f X t H hshape j hj Y Z hY hZ hv
end
