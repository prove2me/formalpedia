-- Prove2me | solution 1 for dirichletEigenvalue_le_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:51:54.853144+00:00
-- url     : https://prove2.me/submissions/f7f8e9d3-b435-42e9-b337-c95b7624c3c3

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory
theorem _root_.solution (Ω : Set ℂ) (j : ℕ) :
    dirichletEigenvalue Ω j ≤ dirichletEigenvalue Ω (j + 1) := by
  unfold dirichletEigenvalue
  refine le_iInf fun V => le_iInf fun hV => le_iInf fun hj => ?_
  have hfin : FiniteDimensional ℝ V := Module.finite_of_finrank_eq_succ hj
  let b := Module.finBasisOfFinrankEq ℝ V hj
  let f : Fin j → (ℂ → ℝ) := fun i => (b (Fin.castSucc i) : ℂ → ℝ)
  have hli : LinearIndependent ℝ f := by
    have h1 : LinearIndependent ℝ (fun i : Fin j => b (Fin.castSucc i)) :=
      b.linearIndependent.comp _ (Fin.castSucc_injective j)
    exact h1.map' V.subtype (Submodule.ker_subtype V)
  let W := Submodule.span ℝ (Set.range f)
  have hWV : W ≤ V := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (b (Fin.castSucc i)).2
  have hWdim : Module.finrank ℝ W = j := by
    simpa using finrank_span_eq_card hli
  refine iInf_le_of_le W (iInf_le_of_le (hWV.trans hV) (iInf_le_of_le hWdim ?_))
  exact iSup_mono fun u => iSup_mono' fun hu => ⟨hWV hu, le_rfl⟩
