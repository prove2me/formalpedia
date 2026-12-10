-- Prove2me | solution 1 for Mata2024.Bridges.integrableTripleFubini
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:45:07.637167+00:00
-- url     : https://prove2.me/submissions/db4df03d-9b14-4496-892c-ec35d9bf1e70

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) (ν : Measure B) (κ : Measure C) [SFinite μ] [SFinite ν] [SFinite κ]
    (f : A×B×C → ℝ) (hf : Integrable f (μ.prod (ν.prod κ))) :
    Integrable (fun z : A×B => ∫ c,f (z.1,z.2,c) ∂κ) (μ.prod ν) ∧
    (∫ z,f z ∂μ.prod (ν.prod κ)) = ∫ b,(∫ a,(∫ c,f (a,b,c) ∂κ) ∂μ) ∂ν := by
  let F (z : (A×B)×C) := f (z.1.1,z.1.2,z.2)
  have hP := measurePreserving_prodAssoc μ ν κ
  have hF : Integrable F ((μ.prod ν).prod κ) := hP.integrable_comp_of_integrable hf
  have hA := hF.integral_prod_left
  refine ⟨hA,?_⟩
  calc
    _ = ∫ z,F z ∂(μ.prod ν).prod κ := (hP.integral_comp' f).symm
    _ = ∫ z,(∫ c,F (z,c) ∂κ) ∂μ.prod ν := integral_prod F hF
    _ = _ := integral_prod_symm _ hA
