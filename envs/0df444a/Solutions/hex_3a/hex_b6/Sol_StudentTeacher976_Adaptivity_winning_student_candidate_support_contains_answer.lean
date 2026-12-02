-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.winning_student_candidate_support_contains_answer
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T09:58:20.925674+00:00
-- url     : https://prove2.me/submissions/106f5751-3fa7-4809-be9b-05e637018955

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Theorems.hex_23.hex_ad.Thm_StudentTeacher976_Adaptivity_causal_legal_teacher_run_has_passing_query

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.CausalCandidateSupport

theorem contains_answer {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ→ℕ) (f : Student) (hshape : StudentShape P r q f)
    (hwin : StudentWins P r q f) (x : Word) (C : List Word)
    (hcover : ∀ t H,t<resource r x.length →
      HistoryShape t (resource q x.length) (P.refutationLength.eval x.length) H →
      ∀ y∈f x t H,y∈C) :
    ∃ y∈C,R x y := by
  classical
  by_contra hn
  have hex (y : Word) (hy : y∈C) :
      ∃ z : Word,z.length=P.refutationLength.eval x.length ∧ ¬P.test x y z := by
    have hh : ¬R x y := fun h => hn ⟨y,hy,h⟩
    rw [P.represents x y] at hh
    push Not at hh
    exact hh
  let zFor := fun y : Word => if hy : y∈C then (hex y hy).choose else
    List.replicate (P.refutationLength.eval x.length) false
  have hzlen (y : Word) : (zFor y).length=P.refutationLength.eval x.length := by
    by_cases hy : y∈C
    · simp only [zFor,dif_pos hy]
      exact (hex y hy).choose_spec.1
    · simp [zFor,hy]
  have hzbad (y : Word) (hy : y∈C) : ¬P.test x y (zFor y) := by
    simpa only [zFor,dif_pos hy] using (hex y hy).choose_spec.2
  let teacher : Word→ℕ→List (List Word)→List Word→List Word := fun _ _ _ batch => batch.map zFor
  let H : ℕ→List (List Word) := Nat.rec []
    (fun t past => past ++ [teacher x t past (f x t past)])
  have hwidth : ∀ t,t<resource r x.length →
      (teacher x t (H t) (f x t (H t))).length=(f x t (H t)).length ∧
      ∀ z∈teacher x t (H t) (f x t (H t)),z.length=P.refutationLength.eval x.length := by
    intro t ht
    refine ⟨by simp [teacher],?_⟩
    intro z hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    exact hzlen y
  have hlength (t : ℕ) : (H t).length=t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      change (H t ++ [_]).length=t+1
      rw [List.length_append,ih,List.length_singleton]
  have hlegal (t : ℕ) (ht : t≤resource r x.length) :
      HistoryShape t (resource q x.length) (P.refutationLength.eval x.length) (H t) := by
    refine ⟨hlength t,?_⟩
    induction t with
    | zero => simp [H]
    | succ t ih =>
      have hprev : HistoryShape t (resource q x.length) (P.refutationLength.eval x.length) (H t) :=
        ⟨hlength t,ih (by omega)⟩
      have hcount := (hshape.1.choose_spec x t _ (by omega) hprev).1
      intro B hB
      change B∈H t ++ [teacher x t (H t) (f x t (H t))] at hB
      rcases List.mem_append.mp hB with hb | hb
      · exact ih (by omega) B hb
      · have he : B=teacher x t (H t) (f x t (H t)) := by simpa using hb
        subst B
        exact ⟨(hwidth t (by omega)).1.trans hcount,(hwidth t (by omega)).2⟩
  have hpass := causal_legal_teacher_run_has_passing_query P r q f hshape hwin teacher x
  change (∀ t,t<resource r x.length →
      (teacher x t (H t) (f x t (H t))).length=(f x t (H t)).length ∧
      ∀ z∈teacher x t (H t) (f x t (H t)),z.length=P.refutationLength.eval x.length) →
    ∃ t,t<resource r x.length ∧ ∃ j,j<resource q x.length ∧
      j<(f x t (H t)).length ∧
      P.test x ((f x t (H t)).getD j []) ((teacher x t (H t) (f x t (H t))).getD j []) at hpass
  obtain ⟨t,ht,j,hj,hjf,hpass⟩ := hpass hwidth
  let y := (f x t (H t)).getD j []
  have hymem : y∈f x t (H t) := by
    change (f x t (H t)).getD j []∈_
    rw [List.getD_eq_getElem _ _ hjf]
    exact List.getElem_mem _
  have hyC := hcover t (H t) ht (hlegal t ht.le) y hymem
  have hz : ((teacher x t (H t) (f x t (H t))).getD j [])=zFor y := by
    change ((f x t (H t)).map zFor).getD j []=_
    rw [List.getD_eq_getElem _ _ (by simpa using hjf),List.getElem_map]
    simp only [y,List.getD_eq_getElem _ _ hjf]
  rw [hz] at hpass
  exact hzbad y hyC hpass
end StudentTeacher976.Adaptivity.CausalCandidateSupport
end

section
open StudentTeacher976.Adaptivity
theorem solution {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ→ℕ) (f : Student) (hshape : StudentShape P r q f)
    (hwin : StudentWins P r q f) (x : Word) (C : List Word)
    (hcover : ∀ t H,t<resource r x.length →
      HistoryShape t (resource q x.length) (P.refutationLength.eval x.length) H →
      ∀ y∈f x t H,y∈C) :
    ∃ y∈C,R x y := CausalCandidateSupport.contains_answer P r q f hshape hwin x C hcover
end
