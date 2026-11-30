-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.uniform_causal_teachers_have_unbounded_contract_failure_lengths
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T17:44:04.811174+00:00
-- url     : https://prove2.me/submissions/b07aff1d-1e84-4212-b161-c3d4734f2fc5

import Theorems.hex_4f.hex_43.Thm_StudentTeacher976_Adaptivity_uniform_causal_teachers_have_unbounded_preterminal_failure_lengths

set_option autoImplicit false

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (hhard : ¬ ∃ S : Word → Word,InFP i S ∧ ∀ x,R x (S x))
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : UniformStudent i f) (hshape : StudentShape P r q f)
    (hwin : StudentWins P r q f)
    (teacher : Word → ℕ → List (List Word) → List Word → List Word)
    (hTeacher : ∃ T : Word → Word,InFP i T ∧ ∀ x t H C,
      T (tup [x,List.replicate (t+1) true,tup (H.map tup),tup C])=tup (teacher x t H C)) :
    let H : Word → ℕ → List (List Word) := fun x => Nat.rec []
      (fun t past => past ++ [teacher x t past (f x t past)])
    let Good : Word → Prop := fun x =>
      (∀ t,t<resource r x.length →
        (teacher x t (H x t) (f x t (H x t))).length=(f x t (H x t)).length ∧
        ∀ z∈teacher x t (H x t) (f x t (H x t)),z.length=P.refutationLength.eval x.length) ∧
      (∀ t,t<resource r x.length → ∀ j,j<(f x t (H x t)).length →
        P.test x ((f x t (H x t)).getD j []) ((teacher x t (H x t) (f x t (H x t))).getD j []) →
          R x ((f x t (H x t)).getD j []))
    ∀ N : ℕ,∃ x : Word,0<x.length ∧ N≤x.length ∧ ¬ Good x := by
  dsimp only
  intro N
  obtain ⟨x,hpos,hlarge,hbad⟩ := uniform_causal_teachers_have_unbounded_preterminal_failure_lengths
    i P hhard r q hr hq f hf hshape hwin teacher hTeacher N
  refine ⟨x,hpos,hlarge,?_⟩
  intro hGood
  apply hbad
  constructor
  · exact fun t ht _ => hGood.1 t ht
  · exact fun t ht _ j hj => hGood.2 t ht j hj
end
