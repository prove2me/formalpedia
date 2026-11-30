-- Prove2me | solution 1 for ReciprocityTheory.GeometryOfNumbersTheory.form_eq_qC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:32:28.358408+00:00
-- url     : https://prove2.me/submissions/da892217-0f40-4d70-9523-bfe5ad4ad588

import Definitions.hex_42.hex_10.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountStB
import Definitions.hex_bc.hex_f3.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountStC
import Theorems.hex_9e.hex_7c.Thm_ReciprocityTheory_GeometryOfNumbersTheory_sum_crd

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
private lemma form_sum_smul_right (h : HermFam K V) (σ : K →+* ℂ) (x : V) {ι : Type*}
    (s : Finset ι) (a : ι → K) (u : ι → V) :
    h.form σ x (∑ i ∈ s, a i • u i) = ∑ i ∈ s, σ (a i) * h.form σ x (u i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simpa using h.smul_right σ 0 x 0
  · intro j t hj ih
    rw [Finset.sum_insert hj, Finset.sum_insert hj, h.add_right, h.smul_right, ih]
private lemma form_sum_smul_left (h : HermFam K V) (σ : K →+* ℂ) (y : V) {ι : Type*}
    (s : Finset ι) (a : ι → K) (u : ι → V) :
    h.form σ (∑ i ∈ s, a i • u i) y = ∑ i ∈ s, starRingEnd ℂ (σ (a i)) * h.form σ (u i) y := by
  rw [← h.conj_symm σ y, form_sum_smul_right h σ y s a u, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, h.conj_symm]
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
theorem _root_.solution (h : HermFam K V) (σ : K →+* ℂ) {r : ℕ} {v : Fin r → V}
    (hli : LinearIndependent K v) {x : V} (hx : x ∈ Submodule.span K (Set.range v)) :
    (h.form σ x x).re = qC (h.gram σ v) (fun i => σ (crd hli x i)) := by
  unfold qC HermFam.gram
  conv_lhs => rw [← sum_crd hli hx]
  rw [form_sum_smul_left]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [form_sum_smul_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.of_apply]
  ring
end ReciprocityTheory.GeometryOfNumbersTheory
