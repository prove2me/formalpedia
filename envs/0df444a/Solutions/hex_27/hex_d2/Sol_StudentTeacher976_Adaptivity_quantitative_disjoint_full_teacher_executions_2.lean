-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.quantitative_disjoint_full_teacher_executions
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T08:30:42.406396+00:00
-- url     : https://prove2.me/submissions/56cc4ff9-7555-4b67-86dc-ba0a3d04af21

import Theorems.hex_f3.hex_ff.Thm_StudentTeacher976_Adaptivity_dense_full_teacher_execution_universes
import Theorems.hex_06.hex_6a.Thm_StudentTeacher976_Adaptivity_dense_uniform_hypergraph_packing

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.DenseTeacherRunPacking
theorem packing {α : Type*} [DecidableEq α] (U : Finset α) (k a : ℕ)
    (hk : 0 < k) (hku : k ≤ U.card) (bad : Finset α → Prop) [DecidablePred bad]
    (hdense : U.card.choose k < 2*((U.powersetCard k).filter bad).card)
    (hsize : 2*k^2*a ≤ U.card) :
    ∃ F : Finset (Finset α), (F : Set (Finset α)).PairwiseDisjoint id ∧
      (∀ V ∈ F, V ⊆ U ∧ V.card = k ∧ bad V) ∧ a ≤ F.card := dense_uniform_hypergraph_packing U k a hk hku bad hdense hsize
end StudentTeacher976.Adaptivity.DenseTeacherRunPacking
end

section
set_option autoImplicit false
open scoped BigOperators Classical
namespace StudentTeacher976.Adaptivity.QuantitativeFullTeacherPacking
open QAdvFew.PoQOracle
open AdviceComputations (InFPAdvice)

/-- Dense actual full runs yield a packing quantified by the size of one positive universe. -/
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
      ∀ (b : ℕ → ℕ) (B cE : Polynomial ℕ),
        (∀ n : ℕ, 0 < n → κ n-1 ≤ b n ∧ b n ≤ B.eval n) →
      ∀ (E : ℕ → List Word), (∀ n, (E n).length ≤ cE.eval n) →
      ∀ N : ℕ, ∃ (n : ℕ) (U : Finset Word) (F : Finset (Finset Word)),
        0 < n ∧ N ≤ n ∧ (∀ a ∈ U, a ∈ positiveInputs W n ∧ a ∉ E n) ∧ b n < U.card ∧
        (F : Set (Finset Word)).PairwiseDisjoint id ∧
        (∀ T ∈ F, T ⊆ U ∧ T.card = κ n ∧
          (fixedTrace W f (resource q (n*κ n)) (T.sort (·≤·)) (κ n)).length = κ n) ∧
        U.card/(2*(κ n)^2) ≤ F.card := by
  classical
  obtain ⟨L,W,hL,hdense⟩ := dense_full_teacher_execution_universes i hardness
  refine ⟨L,W,hL,?_⟩
  intro κ e hκ q hq f hf hs b B cE hb E hE N
  obtain ⟨n,U,hn,hN,hU,hbig,hdensity⟩ := hdense κ e hκ q hq f hf hs
    (fun _ => 2) b 2 B cE (by intro n hn;norm_num) hb E hE N
  have hk : 0 < κ n := (hκ n hn).1
  have hku : κ n ≤ U.card := by have hh := (hb n hn).1;omega
  let bad := fun T : Finset Word => (fixedTrace W f (resource q (n*κ n)) (T.sort (·≤·)) (κ n)).length = κ n
  have hd : U.card.choose (κ n) < 2*((U.powersetCard (κ n)).filter bad).card := by
    simpa only [Nat.reduceSub,Nat.one_mul] using hdensity
  have hsize : 2*(κ n)^2*(U.card/(2*(κ n)^2)) ≤ U.card := Nat.mul_div_le _ _
  obtain ⟨F,hdis,hF,hcount⟩ := DenseTeacherRunPacking.packing U (κ n) (U.card/(2*(κ n)^2))
    hk hku bad hd hsize
  exact ⟨n,U,F,hn,hN,hU,hbig,hdis,hF,hcount⟩
end StudentTeacher976.Adaptivity.QuantitativeFullTeacherPacking
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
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
      ∀ (b : ℕ → ℕ) (B cE : Polynomial ℕ),
        (∀ n : ℕ, 0 < n → κ n-1 ≤ b n ∧ b n ≤ B.eval n) →
      ∀ (E : ℕ → List Word), (∀ n, (E n).length ≤ cE.eval n) →
      ∀ N : ℕ, ∃ (n : ℕ) (U : Finset Word) (F : Finset (Finset Word)),
        0 < n ∧ N ≤ n ∧ (∀ a ∈ U, a ∈ positiveInputs W n ∧ a ∉ E n) ∧ b n < U.card ∧
        (F : Set (Finset Word)).PairwiseDisjoint id ∧
        (∀ T ∈ F, T ⊆ U ∧ T.card = κ n ∧
          (fixedTrace W f (resource q (n*κ n)) (T.sort (·≤·)) (κ n)).length = κ n) ∧
        U.card/(2*(κ n)^2) ≤ F.card := QuantitativeFullTeacherPacking.exists_hard_language i hardness
end
