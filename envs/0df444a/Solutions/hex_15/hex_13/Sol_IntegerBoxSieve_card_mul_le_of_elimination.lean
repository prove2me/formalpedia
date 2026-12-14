-- Prove2me | solution 1 for IntegerBoxSieve.card_mul_le_of_elimination
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T20:52:52.545662+00:00
-- url     : https://prove2.me/submissions/d534b5d4-c09c-46b1-b65a-2cf8a55daa70

import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

set_option autoImplicit false


section



namespace IntegerBoxSieve

open MvPolynomial

/-- Counting in two stages gives a codimension-two bound. A bad point
must first lie above a zero of the eliminant and then be a root of the
specialized univariate polynomial. -/
theorem _root_.solution {K : Type*} [Field K] [Fintype K] {n : ℕ}
    (E : MvPolynomial (Fin n) K) (hE : E ≠ 0)
    (A : Polynomial (MvPolynomial (Fin n) K))
    (hA : ∀ u : Fin n → K, A.leadingCoeff.eval u ≠ 0)
    (bad : Finset ((Fin n → K) × K))
    (hbad : ∀ z ∈ bad, E.eval z.1 = 0 ∧ (A.map (eval z.1)).eval z.2 = 0) :
    bad.card * Fintype.card K ≤ E.totalDegree * A.natDegree * Fintype.card K^n := by
  classical
  let U := (Finset.univ : Finset (Fin n → K)).filter fun u => E.eval u = 0
  let fiber (u : Fin n → K) : Finset ((Fin n → K) × K) :=
    ((A.map (eval u)).roots.toFinset).map ⟨fun y => (u,y), fun _ _ h => (Prod.mk.inj h).2⟩
  have hsub : bad ⊆ U.biUnion fiber := by
    rintro ⟨u,y⟩ hz
    obtain ⟨hu,hy⟩ := hbad (u,y) hz
    have hnz : A.map (eval u) ≠ 0 := by
      intro h
      apply hA u
      change (eval u) (A.coeff A.natDegree) = 0
      rw [← Polynomial.coeff_map,h,Polynomial.coeff_zero]
    refine Finset.mem_biUnion.mpr ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩,?_⟩
    exact Finset.mem_map.mpr ⟨y,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hnz).mpr hy),rfl⟩
  have hcount : bad.card ≤ U.card * A.natDegree :=
    (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul U fiber A.natDegree fun u _ => by
      rw [show (fiber u).card = ((A.map (eval u)).roots.toFinset).card from Finset.card_map _]
      exact (Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le))
  have hZ := MvPolynomial.schwartz_zippel_totalDegree hE (Finset.univ : Finset K)
  simp only [Fintype.piFinset_univ,Finset.card_univ] at hZ
  have hZQ : (U.card : ℚ) / (Fintype.card K : ℚ)^n ≤
      (E.totalDegree : ℚ) / (Fintype.card K : ℚ) := by exact_mod_cast hZ
  have hpos : (0 : ℚ) < Fintype.card K := by positivity
  have hU : U.card * Fintype.card K ≤ E.totalDegree * Fintype.card K^n := by
    exact_mod_cast (div_le_div_iff₀ (pow_pos hpos _) hpos).mp hZQ
  calc
    _ ≤ U.card * A.natDegree * Fintype.card K := Nat.mul_le_mul_right _ hcount
    _ = (U.card * Fintype.card K)*A.natDegree := by ac_rfl
    _ ≤ (E.totalDegree * Fintype.card K^n)*A.natDegree := Nat.mul_le_mul_right _ hU
    _ = _ := by ac_rfl

end IntegerBoxSieve

end
