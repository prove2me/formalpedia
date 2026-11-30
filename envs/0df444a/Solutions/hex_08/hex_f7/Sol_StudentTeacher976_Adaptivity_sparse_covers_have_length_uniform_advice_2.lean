-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.sparse_covers_have_length_uniform_advice
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T15:42:43.331831+00:00
-- url     : https://prove2.me/submissions/df28162a-1c7b-4014-bd53-b7e22ce732be

import Theorems.hex_7d.hex_34.Thm_StudentTeacher976_Adaptivity_polynomially_sparse_word_functions_have_advice

set_option autoImplicit false

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (L : Language) (C : ℕ → List Word) (c : Polynomial ℕ)
    (hcount : ∀ n,(C n).length≤c.eval n)
    (hcover : ∀ x,x∈L → x∈C x.length) :
    ∃ D : Word → Word, (∀ i : ℕ, AdviceComputations.InFPAdvice i D) ∧
      ∀ x, (D x).headD false=true ↔ x∈L  := by
  classical
  let g : Word → Word := fun x => if x∈L then [true] else []
  have hb (x : Word) : (g x).length≤(1 : Polynomial ℕ).eval x.length := by
    by_cases hx : x∈L <;> simp [g,hx]
  have hs (x : Word) (hx : g x≠[]) : x∈C x.length := by
    apply hcover x
    by_contra hn
    exact hx (by simp [g,hn])
  refine ⟨g,polynomially_sparse_word_functions_have_advice g C c 1 hcount hb hs,?_⟩
  intro x
  by_cases hx : x∈L <;> simp [g,hx]
end
