-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.causal_legal_teacher_run_has_passing_query
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T17:12:05.360084+00:00
-- url     : https://prove2.me/submissions/bfb69458-8f8f-4e7f-9330-013f5b7070e0

import Theorems.hex_ad.hex_bf.Thm_StudentTeacher976_Adaptivity_causal_teacher_legal_until_first_passing_query

set_option autoImplicit false

section
open StudentTeacher976.Adaptivity
theorem solution {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ → ℕ) (f : Student) (hshape : StudentShape P r q f)
    (hwin : StudentWins P r q f)
    (teacher : Word → ℕ → List (List Word) → List Word → List Word) (x : Word) :
    let H : ℕ → List (List Word) := Nat.rec []
      (fun t past => past ++ [teacher x t past (f x t past)])
    (∀ t,t<resource r x.length →
      (teacher x t (H t) (f x t (H t))).length=(f x t (H t)).length ∧
      ∀ z∈teacher x t (H t) (f x t (H t)),z.length=P.refutationLength.eval x.length) →
    ∃ t,t<resource r x.length ∧ ∃ j,j<resource q x.length ∧
      j<(f x t (H t)).length ∧
      P.test x ((f x t (H t)).getD j []) ((teacher x t (H t) (f x t (H t))).getD j []) := by
  dsimp only
  intro hwidth
  obtain ⟨t,ht,hprefix,j,hj,hjlen,hpass⟩ :=
    causal_teacher_legal_until_first_passing_query P r q f hshape hwin teacher x
      (fun t ht _ => hwidth t ht)
  exact ⟨t,ht,j,hj,hjlen,hpass⟩
end
