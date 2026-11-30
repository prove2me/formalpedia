-- Prove2me | solution 1 for DirichletTransform.carlsonGeneratingCoeff_cons_antidiag
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:14:30.913961+00:00
-- url     : https://prove2.me/submissions/3a7cbe1f-2039-41cc-9928-e9882f460b52

module
public import Definitions.hex_a6.hex_5e.Def_Carlson_RPolynomial_Estimates
public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Data.Nat.Choose.Multinomial
public import Definitions.hex_02.hex_a3.Def_Pochhammer_BinomialSeries
public import Definitions.hex_f2.hex_d4.Def_Carlson_RPolynomial_Generating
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
public import Theorems.hex_6d.hex_45.Thm_DirichletTransform_carlsonPowerPolynomial_one
public import Theorems.hex_2c.hex_f3.Thm_DirichletTransform_carlsonPowerPolynomial_zero
public import Theorems.hex_56.hex_15.Thm_DirichletTransform_carlsonRPolynomialNumerator_zero
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
public import Theorems.hex_e5.hex_05.Thm_DirichletTransform_regCarlsonRPolynomial_zero
public import Theorems.hex_95.hex_ff.Thm_DirichletTransform_regCarlsonRPolynomial_zero_variables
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
attribute [local simp] DirichletTransform.carlsonPowerPolynomial_one
attribute [local simp] DirichletTransform.carlsonPowerPolynomial_zero
attribute [local simp] DirichletTransform.carlsonRPolynomialNumerator_zero
attribute [local simp] DirichletTransform.eval_carlsonAffinePolynomial
attribute [local simp] DirichletTransform.eval_carlsonPowerPolynomial
attribute [local simp] DirichletTransform.regCarlsonRPolynomial_zero
attribute [local simp] DirichletTransform.regCarlsonRPolynomial_zero_variables
attribute [local simp] DirichletTransform.regDirichletMonomialTransform_zero
attribute [local simp] MeasurableEquiv.piFinSnoc_apply
attribute [local simp] MeasurableEquiv.piFinSnoc_symm_apply
attribute [local simp] MeasureTheory.Measure.stdSimplexMeasure_stdSimplex
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff



set_option autoImplicit true
@[expose] public section
open Complex Filter Finset
open scoped Classical Topology Nat
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution {s : Finset ι} {i : ι} (hi : i ∉ s)
    (b z : ι → ℂ) (t : ℂ) {k l n : ℕ} (hkl : k + l = n) :
    ∑ m ∈ piAntidiag s l,
        (Nat.multinomial (cons i s hi) (m + fun j => if j = i then k else 0) : ℂ) *
          (∏ j ∈ cons i s hi, z j ^ (m j + if j = i then k else 0)) *
          (∏ j ∈ cons i s hi,
            (ascPochhammer ℂ (m j + if j = i then k else 0)).eval (b j)) /
        (n.factorial : ℂ) * t ^ n =
      ((ascPochhammer ℂ k).eval (b i) / (k.factorial : ℂ) * (t * z i) ^ k) *
        (carlsonGeneratingCoeff s b z l / (l.factorial : ℂ) * t ^ l) := by
  have hklen : k ≤ n := Nat.le.intro hkl
  have hpoint : ∀ m ∈ piAntidiag s l,
      (Nat.multinomial (cons i s hi) (m + fun j => if j = i then k else 0) : ℂ) *
          (∏ j ∈ cons i s hi, z j ^ (m j + if j = i then k else 0)) *
          (∏ j ∈ cons i s hi,
            (ascPochhammer ℂ (m j + if j = i then k else 0)).eval (b j)) /
        (n.factorial : ℂ) * t ^ n =
        ((ascPochhammer ℂ k).eval (b i) / (k.factorial : ℂ) * (t * z i) ^ k) *
          ((Nat.multinomial s m : ℂ) * (∏ j ∈ s, z j ^ m j) *
            (∏ j ∈ s, (ascPochhammer ℂ (m j)).eval (b j)) /
            (l.factorial : ℂ) * t ^ l) := by
    intro m hm
    have hmi : m i = 0 := (not_imp_comm.1 ((mem_piAntidiag.mp hm).2 i)) hi
    have hsumg : s.sum m = l := (mem_piAntidiag.mp hm).1
    have hx : ∀ x ∈ s, (m + fun j => if j = i then k else 0) x = m x := by
      intro x hx
      simp [Pi.add_apply, ne_of_mem_of_not_mem hx hi]
    have hmn :
        Nat.multinomial (cons i s hi) (m + fun j => if j = i then k else 0) =
          n.choose k * Nat.multinomial s m := by
      rw [Nat.multinomial_cons hi]
      simp only [Pi.add_apply, ↓reduceIte, hmi, zero_add]
      have hsum' : ∑ x ∈ s, (m x + if x = i then k else 0) = l := by
        trans ∑ x ∈ s, m x
        · exact sum_congr rfl fun x hx' => by simp [ne_of_mem_of_not_mem hx' hi]
        · exact hsumg
      rw [hsum', hkl, Nat.multinomial_congr hx]
    have hpow :
        (∏ j ∈ cons i s hi, z j ^ (m j + if j = i then k else 0)) =
          z i ^ k * ∏ j ∈ s, z j ^ m j := by
      rw [prod_cons]
      simp only [↓reduceIte, hmi, zero_add]
      congr 1
      exact prod_congr rfl fun j hj => by simp [ne_of_mem_of_not_mem hj hi]
    have hpoch :
        (∏ j ∈ cons i s hi,
            (ascPochhammer ℂ (m j + if j = i then k else 0)).eval (b j)) =
          (ascPochhammer ℂ k).eval (b i) *
            ∏ j ∈ s, (ascPochhammer ℂ (m j)).eval (b j) := by
      rw [prod_cons]
      simp only [↓reduceIte, hmi, zero_add]
      congr 1
      exact prod_congr rfl fun j hj => by simp [ne_of_mem_of_not_mem hj hi]
    have htpow : t ^ n = t ^ k * t ^ l := by
      rw [← pow_add, hkl]
    have hN : n.choose k * k.factorial * l.factorial = n.factorial := by
      have := Nat.choose_mul_factorial_mul_factorial hklen
      simpa [show n - k = l by omega] using this
    rw [hmn, hpow, hpoch, Nat.cast_mul, htpow]
    have hk0 : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have hl0 : (l.factorial : ℂ) ≠ 0 := by exact_mod_cast l.factorial_ne_zero
    have hn0 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have hNℂ : (n.choose k : ℂ) * (k.factorial : ℂ) * (l.factorial : ℂ) =
        n.factorial := by exact_mod_cast hN
    field_simp
    rw [← hNℂ]
    ring
  rw [sum_congr rfl hpoint]
  trans ∑ m ∈ piAntidiag s l,
      ((ascPochhammer ℂ k).eval (b i) / (k.factorial : ℂ) * (t * z i) ^ k) *
        ((Nat.multinomial s m : ℂ) * (∏ j ∈ s, z j ^ m j) *
          (∏ j ∈ s, (ascPochhammer ℂ (m j)).eval (b j)) /
          (l.factorial : ℂ) * t ^ l)
  · apply sum_congr rfl
    intro m hm
    ring
  rw [← mul_sum]
  unfold carlsonGeneratingCoeff
  simp_rw [div_eq_mul_inv]
  congr 1
  have hsmul := sum_mul (s := piAntidiag s l)
    (fun x =>
      ((Nat.multinomial s x : ℂ) * (∏ j ∈ s, z j ^ x j) *
          ∏ j ∈ s, (ascPochhammer ℂ (x j)).eval (b j)) *
        (l.factorial : ℂ)⁻¹)
    (t ^ l)
  refine Eq.trans ?_ (hsmul.symm.trans ?_)
  · apply sum_congr rfl
    intro x hx
    ring
  · simp [sum_mul]
end DirichletTransform
