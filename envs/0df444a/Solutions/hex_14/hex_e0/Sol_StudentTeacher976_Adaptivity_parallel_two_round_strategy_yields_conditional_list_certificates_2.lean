-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.parallel_two_round_strategy_yields_conditional_list_certificates
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T22:09:17.853159+00:00
-- url     : https://prove2.me/submissions/c1f18bc0-404e-4b59-b059-9912748b03bc

import Theorems.hex_55.hex_6f.Thm_StudentTeacher976_Adaptivity_parallel_two_round_certificates_with_uniform_reconstruction

set_option autoImplicit false

section
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) (R : SearchRelation) (P : RefutablePresentation i R)
    (q : ℕ → ℕ) (hq : PolyTimeLength q) (f : Student) (hf : UniformStudent i f)
    (hcount : ∀ (x : Word) (t : ℕ) (H : List (List Word)),t<2 →
      HistoryShape t (resource q x.length) (P.refutationLength.eval x.length) H →
      (f x t H).length=resource q x.length)
    (hwin : StudentWins P (fun _ => 2) q f) :
    ∃ (c : Polynomial ℕ) (D : Word → Word) (V : Word → Word → Word → Prop),
      InFP i D ∧ {s | ∃ x Y z,s=tup [x,Y,z] ∧ V x Y z}∈Delta i ∧
      (∀ x,D x=tup (f x 0 [])) ∧
      (∀ (x : Word) (B : List Word) (z : Word),V x (tup B) z →
        B.length=resource q x.length ∧ ∃ j,j<resource q x.length ∧ R x (B.getD j [])) ∧
      (∀ x,(∀ j,j<resource q x.length → ¬R x ((f x 0 []).getD j [])) →
        ∃ (B : List Word) (z : Word),z.length=c.eval x.length ∧ V x (tup B) z) := by
  obtain ⟨c,b,D,E,V,hD,hE,hV,hinit,hrecon,hbound,hsound,hcomp⟩ :=
    parallel_two_round_certificates_with_uniform_reconstruction i R P q hq f hf hcount hwin
  exact ⟨c,D,V,hD,hV,hinit,hsound,hcomp⟩
end
