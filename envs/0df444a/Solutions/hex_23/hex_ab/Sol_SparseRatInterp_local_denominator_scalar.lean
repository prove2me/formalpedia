-- Prove2me | solution 1 for SparseRatInterp.local_denominator_scalar
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T14:53:48.558039+00:00
-- url     : https://prove2.me/submissions/d5f359f9-6d40-48f8-b033-9ff7b2f2fd7c

import Mathlib
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes

section -- SparseDenominator


namespace SparseRatInterp

/-- In a principal ideal ring, a common multiple of denominators clears the
fractions. If the original tuple is jointly coprime, it clears the denominator. -/
theorem clears_joint_denominator {R I : Type*} [CommRing R] [IsPrincipalIdealRing R]
    (Q D : R) (a : I → R) (hcop : JointCoprime Q a)
    (hm : ∀ i, Q ∣ a i * D) : Q ∣ D := by
  let S : Set R := insert Q (Set.range a)
  let J : Ideal R := Ideal.span S
  let g := Submodule.IsPrincipal.generator J
  have hQ : g ∣ Q := (Submodule.IsPrincipal.mem_iff_generator_dvd J).mp
    (Ideal.subset_span (Set.mem_insert _ _))
  have ha (i : I) : g ∣ a i := (Submodule.IsPrincipal.mem_iff_generator_dvd J).mp
    (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self i)))
  have htop : J = ⊤ := by
    rw [← Ideal.span_singleton_generator J, Ideal.span_singleton_eq_top]
    exact hcop g hQ ha
  have h1 : (1 : R) ∈ Submodule.span R S := by
    change (1 : R) ∈ J
    rw [htop]
    exact Submodule.mem_top
  have hdiv := Submodule.span_induction (p := fun x _ => Q ∣ x * D)
    (fun x hx => by
      rcases Set.mem_insert_iff.mp hx with rfl | ⟨i, rfl⟩
      · exact dvd_mul_right _ _
      · exact hm i)
    (by simp)
    (fun x y _ _ hx hy => by simpa only [add_mul] using dvd_add hx hy)
    (fun r x _ hx => by
      simp only [smul_eq_mul, mul_assoc]
      exact dvd_mul_of_dvd_right hx r)
    h1
  simpa only [one_mul] using hdiv

/-- Algebraic part of local denominator reconstruction. Once the interpolation
pairs give the cross-multiplication identities, a common multiple of their
denominators dividing Q differs from Q by a scalar in the coefficient ring. -/
theorem denominator_common_multiple_is_scalar
    {R K I : Type*} [CommRing R] [IsDomain R] [Field K]
    (ι : R →+* K) (hι : Function.Injective ι)
    (Q D : Polynomial R) (A P B : I → Polynomial R)
    (hQ : Q ≠ 0) (hDQ : D ∣ Q)
    (hBD : ∀ i, B i ∣ D)
    (hrel : ∀ i, A i * B i = Q * P i)
    (hcop : JointCoprime (Q.map ι) (fun i => (A i).map ι)) :
    ∃ r : R, r ≠ 0 ∧ Q = Polynomial.C r * D := by
  have hm (i : I) : Q.map ι ∣ (A i).map ι * D.map ι := by
    obtain ⟨e, he⟩ := hBD i
    have hm0 : Q ∣ A i * D := by
      refine ⟨P i * e, ?_⟩
      rw [he, ← mul_assoc, hrel, mul_assoc]
    have he := map_dvd (Polynomial.mapRingHom ι) hm0
    change Q.map ι ∣ (A i * D).map ι at he
    simpa only [Polynomial.map_mul] using he
  have hQD := clears_joint_denominator (Q.map ι) (D.map ι) (fun i => (A i).map ι) hcop hm
  have hD : D ≠ 0 := by
    rintro rfl
    exact hQ (zero_dvd_iff.mp hDQ)
  have hD' : D.map ι ≠ 0 := fun h => hD ((Polynomial.map_injective ι hι) (h.trans (Polynomial.map_zero ι).symm))
  have hle := Polynomial.natDegree_le_of_dvd hQD hD'
  simp only [Polynomial.natDegree_map_eq_of_injective hι] at hle
  obtain ⟨P₀, eq⟩ := hDQ
  have hP₀ : P₀ ≠ 0 := fun h => hQ (by simp [eq, h])
  have hdeg : P₀.natDegree = 0 := by
    rw [eq, Polynomial.natDegree_mul hD hP₀] at hle
    omega
  refine ⟨P₀.coeff 0, ?_, ?_⟩
  · intro h0
    exact hP₀ (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, h0, Polynomial.C_0])
  · calc
      Q = D * P₀ := eq
      _ = D * Polynomial.C (P₀.coeff 0) := congrArg (fun p => D * p) (Polynomial.eq_C_of_natDegree_eq_zero hdeg)
      _ = _ := mul_comm _ _

end SparseRatInterp

#print axioms SparseRatInterp.denominator_common_multiple_is_scalar

end

namespace SparseRatInterp

theorem _root_.solution 
    {R K I : Type*} [CommRing R] [IsDomain R] [Field K]
    (ι : R →+* K) (hι : Function.Injective ι)
    (Q D : Polynomial R) (A P B : I → Polynomial R)
    (hQ : Q ≠ 0) (hDQ : D ∣ Q)
    (hBD : ∀ i, B i ∣ D)
    (hrel : ∀ i, A i * B i = Q * P i)
    (hcop : JointCoprime (Q.map ι) (fun i => (A i).map ι)) :
    ∃ r : R, r ≠ 0 ∧ Q = Polynomial.C r * D := denominator_common_multiple_is_scalar ι hι Q D A P B hQ hDQ hBD hrel hcop

end SparseRatInterp
