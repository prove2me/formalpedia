-- Prove2me | solution 1 for IntegerBoxSieve.exists_shear_constant_leadingCoeff
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:19:26.016861+00:00
-- url     : https://prove2.me/submissions/2c75ac8d-54cb-45d1-a6a1-e77b7420bc5d

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Definitions.hex_01.hex_12.Def_FourCubesMinimum_FourCubes_PolynomialShear
import Theorems.hex_a9.hex_3d.Thm_IntegerBoxSieve_shearedPolynomial_top_coeff

set_option autoImplicit false


section



namespace IntegerBoxSieve

open MvPolynomial

















private theorem eval_scaled_of_homogeneous {R σ : Type*} [CommSemiring R] [Fintype σ]
    {f : MvPolynomial σ R} {d : ℕ} (hf : f.IsHomogeneous d) (r : R) (x : σ → R) :
    f.eval (fun i => r * x i) = r^d * f.eval x := by
  classical
  rw [eval_eq', eval_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hd : (∑ i, m i) = d := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_apply, ← hf.degree_eq_sum_deg_support hm]
  rw [show (∏ i, (r * x i) ^ m i) = (∏ i, r ^ m i) * ∏ i, x i ^ m i by
    simp only [mul_pow, Finset.prod_mul_distrib], Finset.prod_pow_eq_pow_sum, hd]
  ac_rfl

/-- An integral shear can make the leading coefficient in the new
distinguished variable a nonzero integer. -/
theorem _root_.solution {n : ℕ}
    (f : MvPolynomial (Fin (n+1)) ℤ) (hf : f ≠ 0) :
    ∃ c : Fin n → ℤ, ∃ a : ℤ, a ≠ 0 ∧ (shearedPolynomial c f).leadingCoeff = C a := by
  classical
  let g := homogeneousComponent f.totalDegree f
  have hg : g ≠ 0 := by
    obtain ⟨m,hm,he⟩ :=
      Finset.sup_mem_of_nonempty (f := Finsupp.degree) (support_nonempty.mpr hf)
    intro h
    have hcoeff : g.coeff m = f.coeff m := by
      simp [g,coeff_homogeneousComponent,show m.degree = f.totalDegree from he]
    rw [h,coeff_zero] at hcoeff
    exact (mem_support_iff.mp hm) hcoeff.symm
  let step : Fin (n+1) → MvPolynomial (Fin n) ℤ := Fin.cases 1 X
  let G : MvPolynomial (Fin n) ℤ := eval₂Hom C step g
  have hgood : ∃ c : Fin n → ℤ, g.eval (Fin.cases 1 c) ≠ 0 := by
    by_contra! h
    have hG : G = 0 := by
      apply MvPolynomial.funext
      intro u
      change eval u (eval₂ C step g) = eval u 0
      rw [map_zero, ← eval_assoc]
      have he : eval u ∘ step = Fin.cases 1 u := by
        funext i
        cases i using Fin.cases <;> simp [step]
      exact he.symm ▸ h u
    let q := map (Int.castRingHom ℚ) g
    have hq : q ≠ 0 :=
      (map_ne_zero_iff _ (MvPolynomial.map_injective _ Int.cast_injective)).mpr hg
    have hh : q.IsHomogeneous f.totalDegree := (homogeneousComponent_isHomogeneous _ _).map _
    apply hq
    letI : Infinite ℚ := Infinite.of_injective (Int.cast : ℤ → ℚ) Int.cast_injective
    let J : Fin (n+1) → Set ℚ := Fin.cases ({0}ᶜ) (fun _ => Set.univ)
    apply MvPolynomial.funext_set J (fun i => by
      cases i using Fin.cases
      · exact Set.finite_singleton 0 |>.infinite_compl
      · exact Set.infinite_univ)
    intro x hx
    have hx0 : x 0 ≠ 0 := hx 0 (Set.mem_univ _)
    let u : Fin n → ℚ := fun i => x i.succ / x 0
    have hF : eval₂Hom (Int.castRingHom ℚ) u G = q.eval (Fin.cases 1 u) := by
      unfold G q
      rw [eval_map]
      change eval₂ (Int.castRingHom ℚ) u (eval₂ C step g) =
        eval₂ (Int.castRingHom ℚ) (Fin.cases 1 u) g
      rw [← eval₂_assoc]
      congr 1
      funext i
      cases i using Fin.cases <;> simp [step]
    have hx' : (fun i => x 0 * Fin.cases 1 u i) = x := by
      funext i
      cases i using Fin.cases
      · simp
      · simp only [Fin.cases_succ, u]
        exact mul_div_cancel₀ _ hx0
    rw [← hx', eval_scaled_of_homogeneous hh, ← hF, hG, map_zero, mul_zero, map_zero]
  obtain ⟨c,hc⟩ := hgood
  obtain ⟨hle,htop⟩ := shearedPolynomial_top_coeff c f
  have hdeg := le_antisymm hle (Polynomial.le_natDegree_of_ne_zero
    (show (shearedPolynomial c f).coeff f.totalDegree ≠ 0 by
      rw [htop]
      exact C_ne_zero.mpr hc))
  exact ⟨c, _, hc, by rw [Polynomial.leadingCoeff, hdeg, htop]⟩

end IntegerBoxSieve

end
