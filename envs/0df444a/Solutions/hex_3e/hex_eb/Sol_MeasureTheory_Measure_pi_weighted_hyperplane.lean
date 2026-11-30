-- Prove2me | solution 1 for MeasureTheory.Measure.pi_weighted_hyperplane
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:03:55.087371+00:00
-- url     : https://prove2.me/submissions/efa63de5-e792-4eb8-b37c-7150f2208e0e

module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_1c.hex_36.Def_StdSimplexMeasure_FiniteDimensionalHyperplane
section
open MeasureTheory MeasurableEquiv
public section
noncomputable section
namespace MeasureTheory.Measure
private theorem weightedHyperplane_insertNth_section {n : ℕ}
    (a : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (hi : a i ≠ 0) (c : ℝ) (y : Fin n → ℝ) :
    {t | ∑ j, a j * Fin.insertNth i t y j = c} =
      {(c - ∑ j, a (i.succAbove j) * y j) / a i} := by
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  rw [i.sum_univ_succAbove]
  simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  constructor
  · intro h
    exact (eq_div_iff hi).2 (by linarith)
  · intro ht
    rw [eq_div_iff hi] at ht
    linarith
private theorem pi_weighted_hyperplane_fin {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ j, SigmaFinite (μ j)] (a : Fin n → ℝ) (i : Fin n)
    [NullSingletonClass (μ i)] (hi : a i ≠ 0) (c : ℝ) :
    Measure.pi μ {x | ∑ j, a j * x j = c} = 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).trans
      (MeasurableEquiv.prodComm : ℝ × (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) × ℝ)
    have hmp : MeasurePreserving e (Measure.pi μ)
        ((Measure.pi fun j ↦ μ (i.succAbove j)).prod (μ i)) :=
      measurePreserving_swap.comp (measurePreserving_piFinSuccAbove μ i)
    have hmeas : MeasurableSet {x : Fin (n + 1) → ℝ | ∑ j, a j * x j = c} := by
      change MeasurableSet ((fun x : Fin (n + 1) → ℝ ↦ ∑ j, a j * x j) ⁻¹' {c})
      exact (Finset.univ.measurable_sum fun j _ ↦
        measurable_const.mul (measurable_pi_apply j)) (measurableSet_singleton c)
    have hpremeas : MeasurableSet
        (e.symm ⁻¹' {x : Fin (n + 1) → ℝ | ∑ j, a j * x j = c}) :=
      hmeas.preimage e.symm.measurable
    rw [← hmp.symm.measure_preimage_equiv
      {x : Fin (n + 1) → ℝ | ∑ j, a j * x j = c}]
    change ((Measure.pi fun j ↦ μ (i.succAbove j)).prod (μ i)) (e.symm ⁻¹' _) = 0
    refine (Measure.measure_prod_null hpremeas).2 (Filter.Eventually.of_forall fun y ↦ ?_)
    have hsection : Prod.mk y ⁻¹' (e.symm ⁻¹'
        {x : Fin (n + 1) → ℝ | ∑ j, a j * x j = c}) =
        {(c - ∑ j, a (i.succAbove j) * y j) / a i} := by
      ext t
      have he : e.symm (y, t) = Fin.insertNth i t y := by
        ext j
        rcases eq_or_ne j i with rfl | hj
        · simp [e, MeasurableEquiv.prodComm, Fin.insertNth_apply_same]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
          simp [e, MeasurableEquiv.prodComm, Fin.insertNth_apply_succAbove]
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, he]
      simpa [Set.mem_ofPred_eq, Set.mem_singleton_iff] using
        (Set.ext_iff.mp (weightedHyperplane_insertNth_section a i hi c y) t)
    change (μ i) (Prod.mk y ⁻¹' (e.symm ⁻¹'
      {x : Fin (n + 1) → ℝ | ∑ j, a j * x j = c})) = 0
    rw [hsection]
    simp
end MeasureTheory.Measure
end
end
end

set_option autoImplicit true
@[expose] public section
open MeasureTheory MeasurableEquiv
public section
noncomputable section
open MeasureTheory MeasureTheory.Measure
namespace MeasureTheory.Measure
theorem _root_.solution {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ j, SigmaFinite (μ j)] (a : ι → ℝ) (i : ι)
    [NullSingletonClass (μ i)] (hi : a i ≠ 0) (c : ℝ) :
    Measure.pi μ {x | ∑ j, a j * x j = c} = 0 := by
  classical
  let σ := Fintype.equivFin ι
  let e := MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) σ.symm
  have hmp := measurePreserving_piCongrLeft (μ := μ) σ.symm
  rw [← hmp.measure_preimage_equiv {x : ι → ℝ | ∑ j, a j * x j = c}]
  have hpre : e ⁻¹' {x : ι → ℝ | ∑ j, a j * x j = c} =
      {x : Fin (Fintype.card ι) → ℝ | ∑ j, a (σ.symm j) * x j = c} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have he : ∀ j, e x j = x (σ j) := by
      intro j
      simpa [e] using MeasurableEquiv.piCongrLeft_apply_apply
        (β := fun _ : ι ↦ ℝ) σ.symm x (σ j)
    simp_rw [he]
    change (∑ j, a j * x (σ j)) = c ↔ _
    rw [← σ.symm.sum_comp (fun j ↦ a j * x (σ j))]
    simp
  rw [hpre]
  have : NullSingletonClass (μ (σ.symm (σ i))) := by
    simpa using (inferInstance : NullSingletonClass (μ i))
  exact pi_weighted_hyperplane_fin (fun j ↦ μ (σ.symm j)) (fun j ↦ a (σ.symm j))
    (σ i) (by simpa [σ]) c
end MeasureTheory.Measure
