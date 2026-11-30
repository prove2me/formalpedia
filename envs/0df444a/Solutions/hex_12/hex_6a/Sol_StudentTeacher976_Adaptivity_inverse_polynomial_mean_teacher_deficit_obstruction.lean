-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.inverse_polynomial_mean_teacher_deficit_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T08:09:07.996859+00:00
-- url     : https://prove2.me/submissions/4ddd932e-af73-4f96-b6c6-b9343ca2b802

import Theorems.hex_5e.hex_dc.Thm_StudentTeacher976_Adaptivity_averaged_deficit_polynomial_advice_criterion
import Theorems.hex_d4.hex_ea.Thm_StudentTeacher976_Adaptivity_sigma_witness_presentation

set_option autoImplicit false

section
set_option autoImplicit false
open scoped BigOperators Classical
namespace StudentTeacher976.Adaptivity.NearFullTeacherUniverses
open QAdvFew.PoQOracle
open AdviceComputations (InFPAdvice)

/-- Hard languages force arbitrarily large universes with arbitrarily small polynomial mean deficits. -/
theorem exists_hard_language (i : ℕ) (hardness : ¬ StudentTeacher976.Adaptivity.Sigma (i+1) ⊆ DeltaPoly i) :
    ∃ (L : Language) (W : WitnessPresentation i L), L ∈ StudentTeacher976.Adaptivity.Sigma (i+1) ∧
      ∀ (κ : ℕ → ℕ) (e : ℕ),
        (∀ n : ℕ, 0 < n → 0 < κ n ∧ κ n ≤ (n+1)^e) →
      ∀ (q : ℕ → ℕ), AdmissibleQueries q → ∀ (f : TupleStudent),
        (∃ F : Word → Word, InFPAdvice i F ∧
          ∀ (X : List Word) (t : ℕ) (H : List (List TupleReply)),
            F (tup [tup X,List.replicate (t+1) true,
              tup (H.map fun B => tup (B.map encodeReply))]) = tup ((f X t H).map tup)) →
        (∀ n : ℕ, 0 < n → TupleStudentShape W n (κ n) (resource q (n*κ n)) f) →
      ∀ (σ b : ℕ → ℕ) (p B cE : Polynomial ℕ),
        (∀ n : ℕ, 0 < n → 0 < σ n ∧ σ n ≤ p.eval n) →
        (∀ n : ℕ, 0 < n → κ n-1 ≤ b n ∧ b n ≤ B.eval n) →
      ∀ (E : ℕ → List Word), (∀ n, (E n).length ≤ cE.eval n) →
      ∀ N : ℕ, ∃ (n : ℕ) (V : Finset Word),
        0 < n ∧ N ≤ n ∧ (∀ a ∈ V, a ∈ positiveInputs W n ∧ a ∉ E n) ∧ b n < V.card ∧
        σ n * (∑ T ∈ V.powersetCard (κ n),
          (κ n-(fixedTrace W f (resource q (n*κ n)) (T.sort (·≤·)) (κ n)).length)) < V.card.choose (κ n) := by
  classical
  obtain ⟨L,hL,hhard⟩ : ∃ L : Language, L ∈ StudentTeacher976.Adaptivity.Sigma (i+1) ∧ L ∉ DeltaPoly i := by
    simpa only [Set.not_subset] using hardness
  obtain ⟨W⟩ := sigma_witness_presentation i L hL
  refine ⟨L,W,hL,?_⟩
  intro κ e hκ q hq f hf hs σ b p B cE hσ hb E hE N
  by_contra hbad
  apply hhard
  apply averaged_deficit_polynomial_advice_criterion i L W q hq f hf κ σ b e p B cE hκ hσ hb E hE N
  intro n hN hn
  refine ⟨hs n hn,?_⟩
  intro V hpos havoid hbig
  apply Nat.le_of_not_gt
  intro hsmall
  exact hbad ⟨n,V,hn,hN,fun a ha => ⟨hpos a ha,havoid a ha⟩,hbig,hsmall⟩
end StudentTeacher976.Adaptivity.NearFullTeacherUniverses
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
open scoped BigOperators Classical
theorem solution (i : ℕ) (hardness : ¬ StudentTeacher976.Adaptivity.Sigma (i+1) ⊆ DeltaPoly i) :
    ∃ (L : Language) (W : WitnessPresentation i L), L ∈ StudentTeacher976.Adaptivity.Sigma (i+1) ∧
      ∀ (κ : ℕ → ℕ) (e : ℕ),
        (∀ n : ℕ, 0 < n → 0 < κ n ∧ κ n ≤ (n+1)^e) →
      ∀ (q : ℕ → ℕ), AdmissibleQueries q → ∀ (f : TupleStudent),
        (∃ F : Word → Word, InFPAdvice i F ∧
          ∀ (X : List Word) (t : ℕ) (H : List (List TupleReply)),
            F (tup [tup X,List.replicate (t+1) true,
              tup (H.map fun B => tup (B.map encodeReply))]) = tup ((f X t H).map tup)) →
        (∀ n : ℕ, 0 < n → TupleStudentShape W n (κ n) (resource q (n*κ n)) f) →
      ∀ (σ b : ℕ → ℕ) (p B cE : Polynomial ℕ),
        (∀ n : ℕ, 0 < n → 0 < σ n ∧ σ n ≤ p.eval n) →
        (∀ n : ℕ, 0 < n → κ n-1 ≤ b n ∧ b n ≤ B.eval n) →
      ∀ (E : ℕ → List Word), (∀ n, (E n).length ≤ cE.eval n) →
      ∀ N : ℕ, ∃ (n : ℕ) (V : Finset Word),
        0 < n ∧ N ≤ n ∧ (∀ a ∈ V, a ∈ positiveInputs W n ∧ a ∉ E n) ∧ b n < V.card ∧
        σ n * (∑ T ∈ V.powersetCard (κ n),
          (κ n-(fixedTrace W f (resource q (n*κ n)) (T.sort (·≤·)) (κ n)).length)) < V.card.choose (κ n) := NearFullTeacherUniverses.exists_hard_language i hardness
end
