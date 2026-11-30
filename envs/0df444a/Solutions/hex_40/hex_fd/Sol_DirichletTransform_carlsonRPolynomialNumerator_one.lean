-- Prove2me | solution 1 for DirichletTransform.carlsonRPolynomialNumerator_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:18:14.151533+00:00
-- url     : https://prove2.me/submissions/ae92c815-3659-4791-bf34-1a010528b255

module
public import Definitions.hex_30.hex_13.Def_Carlson_RPolynomial_Basic
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Nat.Choose.Multinomial
public import Definitions.hex_01.hex_04.Def_Carlson_RPolynomial_Coefficients
public import Theorems.hex_c3.hex_5c.Thm_DirichletTransform_coeff_carlsonPowerPolynomial
public import Theorems.hex_dc.hex_b8.Thm_DirichletTransform_coeff_carlsonPowerPolynomial_eq_zero_of_sum_ne
public import Theorems.hex_56.hex_15.Thm_DirichletTransform_carlsonRPolynomialNumerator_zero
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_5a.hex_82.Thm_Convexity_StdSimplex_coordinateMeasure_empty
public import Theorems.hex_ca.hex_be.Thm_Convexity_StdSimplex_coordinateMeasure_univ
public import Theorems.hex_68.hex_2c.Thm_Convexity_StdSimplex_coordinateMeasure_univ_unique
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
public import Theorems.hex_df.hex_3d.Thm_DirichletTransform_regDirichletMonomialTransform_zero
public import Theorems.hex_21.hex_1b.Thm_MeasurableEquiv_piFinSnoc_apply
public import Theorems.hex_ca.hex_45.Thm_MeasurableEquiv_piFinSnoc_symm_apply
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
attribute [local simp] Convexity.StdSimplex.coe_equivFreeCoords_symm_apply
attribute [local simp] Convexity.StdSimplex.coe_homeomorphFreeCoords_symm
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_empty
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_univ
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_univ_unique
attribute [local simp] Convexity.StdSimplex.coordinates_homeomorphFreeCoords
attribute [local simp] Convexity.StdSimplex.coordinates_map
attribute [local simp] Convexity.StdSimplex.weights_equivFreeCoords_apply
attribute [local simp] Convexity.StdSimplex.weights_map_eq_stdSimplexAggregate
attribute [local simp] DirichletTransform.carlsonAffineForm_perm
attribute [local simp] DirichletTransform.eval_carlsonAffinePolynomial
attribute [local simp] DirichletTransform.eval_carlsonPowerPolynomial
attribute [local simp] DirichletTransform.regDirichletMonomialTransform_zero
attribute [local simp] MeasurableEquiv.piFinSnoc_apply
attribute [local simp] MeasurableEquiv.piFinSnoc_symm_apply
attribute [local simp] MeasureTheory.Measure.stdSimplexMeasure_stdSimplex
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff


attribute [local simp] DirichletTransform.carlsonRPolynomialNumerator_zero

set_option autoImplicit true
@[expose] public section
open Complex Finset
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (b z : ι → ℂ) :
    carlsonRPolynomialNumerator 1 b z = ∑ i, b i * z i := by
  rw [carlsonRPolynomialNumerator]
  calc
    (∑ m ∈ (carlsonPowerPolynomial 1 z).support,
        (m.multinomial : ℂ) * m.prod (fun i e ↦ z i ^ e) *
          ∏ i, (ascPochhammer ℂ (m i)).eval (b i)) =
      Finsupp.sum (AddMonoidAlgebra.coeff (carlsonPowerPolynomial 1 z)) fun m c =>
        c * ∏ i, (ascPochhammer ℂ (m i)).eval (b i) := by
          rw [MvPolynomial.sum_def]
          apply Finset.sum_congr rfl
          intro m hm
          have hmdeg : m.sum (fun _ e ↦ e) = 1 := by
            by_contra hne
            exact (MvPolynomial.mem_support_iff.mp hm)
              (coeff_carlsonPowerPolynomial_eq_zero_of_sum_ne 1 z m hne)
          rw [coeff_carlsonPowerPolynomial]
          simp [hmdeg]
    _ = ∑ i, b i * z i := by
      rw [show carlsonPowerPolynomial 1 z =
          ∑ i, MvPolynomial.C (z i) * MvPolynomial.X i by
        simp [carlsonPowerPolynomial, carlsonAffinePolynomial]]
      have hcoeff : AddMonoidAlgebra.coeff
          (∑ i, MvPolynomial.C (z i) * MvPolynomial.X i) =
          ∑ i, AddMonoidAlgebra.coeff
            (MvPolynomial.C (z i) * MvPolynomial.X i) := by
        simp
      rw [hcoeff]
      rw [← Finsupp.sum_finsetSum_index (s := Finset.univ)
        (g := fun i => AddMonoidAlgebra.coeff
          (MvPolynomial.C (z i) * MvPolynomial.X i))]
      · apply Finset.sum_congr rfl
        intro i hi
        rw [MvPolynomial.C_mul_X_eq_monomial]
        change (Finsupp.single (Finsupp.single i 1) (z i)).sum
          (fun m c => c * ∏ j, (ascPochhammer ℂ (m j)).eval (b j)) = b i * z i
        rw [Finsupp.sum_single_index]
        have hp : (∏ j, (ascPochhammer ℂ ((Finsupp.single i 1) j)).eval (b j)) = b i := by
          rw [Finset.prod_eq_single i]
          · simp
          · intro j _ hji
            simp [hji.symm]
          · simp
        rw [hp]
        ring
        simp
      · intro m
        simp
      · intro m c d
        ring
end DirichletTransform
