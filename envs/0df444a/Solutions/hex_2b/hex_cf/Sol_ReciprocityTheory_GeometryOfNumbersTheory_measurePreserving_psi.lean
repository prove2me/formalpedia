-- Prove2me | solution 1 for ReciprocityTheory.GeometryOfNumbersTheory.measurePreserving_psi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:32:02.873388+00:00
-- url     : https://prove2.me/submissions/988d25d5-28fe-4e44-9928-016ddb8fdea2

import Definitions.hex_42.hex_10.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountStB
import Definitions.hex_bc.hex_f3.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountStC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace ReciprocityTheory.GeometryOfNumbersTheory
open NumberField Module MeasureTheory Set
open scoped Classical ComplexOrder
variable {K : Type*} [Field K] [NumberField K] {V : Type*} [AddCommGroup V] [Module K V]
private lemma measurePreserving_pi_pi_swap {ι κ X : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] :
    MeasurePreserving (fun (f : ι → κ → X) (j : κ) (i : ι) => f i j)
      (Measure.pi fun _ => Measure.pi fun _ => μ) (Measure.pi fun _ => Measure.pi fun _ => μ) := by
  classical
  have h1 : MeasurePreserving (fun (f : ι → κ → X) (p : ι × κ) => f p.1 p.2)
      (Measure.pi fun _ => Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
    have hm : Measurable (fun (f : ι → κ → X) (p : ι × κ) => f p.1 p.2) :=
      measurable_pi_lambda _ fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
    refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
    have he : (fun (f : ι → κ → X) (p : ι × κ) => f p.1 p.2) ⁻¹' Set.univ.pi s =
        Set.univ.pi fun i => Set.univ.pi fun j => s (i, j) := by
      ext f
      simp only [Set.mem_preimage, Set.mem_univ_pi]
      exact ⟨fun H i j => H (i, j), fun H p => H p.1 p.2⟩
    rw [he, Measure.pi_pi, Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun i _ => by rw [Measure.pi_pi]
  let e : (κ → ι → X) ≃ᵐ (ι × κ → X) :=
    { toFun := fun g p => g p.2 p.1
      invFun := fun g j i => g (i, j)
      left_inv := fun g => rfl
      right_inv := fun g => rfl
      measurable_toFun :=
        measurable_pi_lambda _ fun p => (measurable_pi_apply p.1).comp (measurable_pi_apply p.2)
      measurable_invFun :=
        measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun i => measurable_pi_apply (i, j) }
  have h2 : MeasurePreserving e (Measure.pi fun _ => Measure.pi fun _ => μ)
      (Measure.pi fun _ => μ) := by
    refine ⟨e.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
    rw [e.map_apply]
    have he : e ⁻¹' Set.univ.pi s = Set.univ.pi fun j => Set.univ.pi fun i => s (i, j) := by
      ext g
      simp only [Set.mem_preimage, Set.mem_univ_pi]
      exact ⟨fun H j i => H (i, j), fun H p => H p.2 p.1⟩
    rw [he, Measure.pi_pi, Fintype.prod_prod_type, Finset.prod_comm]
    exact Finset.prod_congr rfl fun j _ => by rw [Measure.pi_pi]
  exact (h2.symm e).comp h1
end ReciprocityTheory.GeometryOfNumbersTheory
namespace ReciprocityTheory.GeometryOfNumbersTheory
open NumberField Module MeasureTheory Set
open scoped Classical ComplexOrder
variable {K : Type*} [Field K] [NumberField K] {V : Type*} [AddCommGroup V] [Module K V]
end ReciprocityTheory.GeometryOfNumbersTheory
end

set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.GeometryOfNumbersTheory
open NumberField Module MeasureTheory Set
open scoped Classical ComplexOrder
variable {K : Type*} [Field K] [NumberField K] {V : Type*} [AddCommGroup V] [Module K V]
namespace ReciprocityTheory.GeometryOfNumbersTheory
theorem _root_.solution (r : ℕ) :
    MeasurePreserving (psi K r) volume
      ((Measure.pi fun _ => Measure.pi fun _ => volume).prod
        (Measure.pi fun _ => Measure.pi fun _ => volume)) := by
  have hA := measurePreserving_arrowProdEquivProdArrow ({w : InfinitePlace K // w.IsReal} → ℝ)
    ({w : InfinitePlace K // w.IsComplex} → ℂ) (Fin r) (fun _ => volume) (fun _ => volume)
  exact ((measurePreserving_pi_pi_swap (ι := Fin r) (κ := {w : InfinitePlace K // w.IsReal})
    (volume : Measure ℝ)).prod (measurePreserving_pi_pi_swap (ι := Fin r) (κ := {w : InfinitePlace K // w.IsComplex})
    (volume : Measure ℂ))).comp hA
end ReciprocityTheory.GeometryOfNumbersTheory
