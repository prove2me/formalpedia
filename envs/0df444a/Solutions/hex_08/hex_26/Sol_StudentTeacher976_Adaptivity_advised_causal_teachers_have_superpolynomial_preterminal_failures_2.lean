-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.advised_causal_teachers_have_superpolynomial_preterminal_failures
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T18:25:16.713806+00:00
-- url     : https://prove2.me/submissions/9445ce9b-9934-4089-997c-bc08c5efcd8c

import Theorems.hex_c8.hex_3f.Thm_StudentTeacher976_Adaptivity_advised_causal_teachers_have_superpolynomial_refutation_or_honesty_failures

set_option autoImplicit false

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
theorem solution (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (hhard : ¬ ∃ S : Word → Word,InFPAdvice i S ∧ ∀ x,R x (S x))
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : ∃ G : Word → Word,InFPAdvice i G ∧ ∀ x t H,
      G (tup [x,List.replicate (t+1) true,tup (H.map tup)])=tup (f x t H))
    (hshape : StudentShape P r q f) (hwin : StudentWins P r q f)
    (teacher : Word → ℕ → List (List Word) → List Word → List Word)
    (hTeacher : ∃ T : Word → Word,InFPAdvice i T ∧ ∀ x t H C,
      T (tup [x,List.replicate (t+1) true,tup (H.map tup),tup C])=tup (teacher x t H C)) :
    let H : Word → ℕ → List (List Word) := fun x => Nat.rec []
      (fun t past => past ++ [teacher x t past (f x t past)])
    let Good : Word → Prop := fun x =>
      (∀ t,t<resource r x.length →
        (∀ s,s<t → ∀ j,j<(f x s (H x s)).length →
          ¬P.test x ((f x s (H x s)).getD j []) ((teacher x s (H x s) (f x s (H x s))).getD j [])) →
        (teacher x t (H x t) (f x t (H x t))).length=(f x t (H x t)).length ∧
        ∀ z∈teacher x t (H x t) (f x t (H x t)),z.length=P.refutationLength.eval x.length) ∧
      (∀ t,t<resource r x.length →
        (∀ s,s<t → ∀ j,j<(f x s (H x s)).length →
          ¬P.test x ((f x s (H x s)).getD j []) ((teacher x s (H x s) (f x s (H x s))).getD j [])) →
        ∀ j,j<(f x t (H x t)).length →
        P.test x ((f x t (H x t)).getD j []) ((teacher x t (H x t) (f x t (H x t))).getD j []) →
          R x ((f x t (H x t)).getD j []))
    ∀ (p : Polynomial ℕ) (N : ℕ),∃ (n : ℕ) (V : Finset Word),
      0<n ∧ N≤n ∧ (∀ x∈V,x.length=n ∧ ¬ Good x) ∧ p.eval n<V.card := by
  dsimp only
  intro p N
  obtain ⟨n,V,hn,hN,hV,hcard⟩ := advised_causal_teachers_have_superpolynomial_refutation_or_honesty_failures
    i P hhard r q hr hq f hf hshape hwin teacher hTeacher p N
  refine ⟨n,V,hn,hN,?_,hcard⟩
  intro x hx
  refine ⟨(hV x hx).1,?_⟩
  intro hGood
  apply (hV x hx).2
  constructor
  · intro t ht hn
    apply hGood.1 t ht
    exact fun s hs k hk => hn s hs.le k hk
  · exact hGood.2
end
