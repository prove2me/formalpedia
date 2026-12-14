-- Prove2me | solution 1 for IntegerBoxSieve.EliminationCertificate.dvd_eval_eliminant
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T21:52:04.384737+00:00
-- url     : https://prove2.me/submissions/a78cf518-a52a-4551-9619-df316dd52866

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Definitions.hex_01.hex_12.Def_FourCubesMinimum_FourCubes_PolynomialShear
import Definitions.hex_80.hex_d5.Def_FourCubesMinimum_FourCubes_CoprimeEliminationCertificate

set_option autoImplicit false


section



namespace IntegerBoxSieve

open MvPolynomial



@[simp] private theorem shearEquiv_X_zero {R : Type*} [CommRing R] {n : ℕ} (c : Fin n → R) :
    shearEquiv c (X 0) = X 0 := by simp [shearEquiv]

@[simp] private theorem shearEquiv_X_succ {R : Type*} [CommRing R] {n : ℕ} (c : Fin n → R) (i : Fin n) :
    shearEquiv c (X i.succ) = X i.succ + C (c i) * X 0 := by simp [shearEquiv]









/-- Evaluating the sheared univariate polynomial is evaluation at the
corresponding point in the original coordinates. -/
private theorem shearedPolynomial_eval {R : Type*} [CommRing R] {n : ℕ}
    (c : Fin n → R) (f : MvPolynomial (Fin (n+1)) R) (u : Fin n → R) (t : R) :
    ((shearedPolynomial c f).map (eval u)).eval t =
      f.eval (Fin.cases t (fun i => u i + c i*t)) := by
  let φ := (Polynomial.evalRingHom t).comp
    ((Polynomial.mapRingHom (eval u)).comp (shearedPolynomial c).toRingHom)
  have he : φ = eval (Fin.cases t (fun i => u i + c i*t)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [φ,shearedPolynomial,shearEquiv,finSuccEquiv_apply]
    · intro i
      cases i using Fin.cases <;> simp [φ,shearedPolynomial,finSuccEquiv_X_zero,finSuccEquiv_X_succ,
        finSuccEquiv_apply R n (C (c _))]
  exact RingHom.congr_fun he f





end IntegerBoxSieve

end

section



namespace IntegerBoxSieve

open MvPolynomial







/-- If a common integer divisor divides the values at a point, it
divides the eliminant at the projected point. -/
theorem _root_.solution {n : ℕ} {ι : Type*}
    {H : ι → MvPolynomial (Fin (n+1)) ℤ} {first : ι}
    (C₀ : EliminationCertificate H first) (u : Fin n → ℤ) (t p : ℤ)
    (h : ∀ i, p ∣ (H i).eval (Fin.cases t (fun j => u j + C₀.direction j*t))) :
    p ∣ C₀.eliminant.eval u := by
  let φ := (Polynomial.evalRingHom t).comp (Polynomial.mapRingHom (eval u))
  have hJ : Ideal.span (Set.range fun i => shearedPolynomial C₀.direction (H i)) ≤
      (Ideal.span ({p} : Set ℤ)).comap φ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change φ (shearedPolynomial C₀.direction (H i)) ∈ Ideal.span {p}
    rw [Ideal.mem_span_singleton]
    change p ∣ ((shearedPolynomial C₀.direction (H i)).map (eval u)).eval t
    rw [shearedPolynomial_eval]
    exact h i
  have he := hJ C₀.mem_span
  change ((Polynomial.C C₀.eliminant).map (eval u)).eval t ∈ Ideal.span {p} at he
  simpa only [Polynomial.map_C,Polynomial.eval_C,Ideal.mem_span_singleton] using he



end IntegerBoxSieve

end
