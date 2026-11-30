-- Prove2me | solution 1 for SparseRatInterp.claim_2_9
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:55:08.583824+00:00
-- url     : https://prove2.me/submissions/519c8a1f-66a2-42b9-8f49-a0a309f52c93

import Definitions.hex_b5.hex_8c.Def_SparseLowFactors_BoundedDeg_Normalization
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

open MvPolynomial SparseLowFactors.BoundedDeg
namespace SparseRatInterp

theorem _root_.solution {F : Type} [Field F] (n : ℕ)
    (f : Polynomial (MvPolynomial (Fin n) F)) (hf : RevMonic f)
    (S : Multiset (Polynomial (MvPolynomial (Fin n) F))) (hS : ∀ p ∈ S, Irreducible p)
    (hdiv : S.prod ∣ f) :
    S.card ≤ f.natDegree  := by
  classical
  have f0 : f ≠ 0 := by
    intro h
    have : f.coeff 0 = 1 := hf
    rw [h, Polynomial.coeff_zero] at this
    exact zero_ne_one this
  have deg1 : ∀ p ∈ S, 1 ≤ p.natDegree := by
    intro p hp
    by_contra h
    have h0 : p.natDegree = 0 := by omega
    have pc : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
    have dv : p ∣ f := (Multiset.dvd_prod hp).trans hdiv
    obtain ⟨q, hq⟩ := dv
    have f1 : f.coeff 0 = 1 := hf
    have : p.coeff 0 * q.coeff 0 = 1 := by
      rw [← Polynomial.mul_coeff_zero, ← hq, f1]
    have u : IsUnit (p.coeff 0) := IsUnit.of_mul_eq_one _ this
    apply (hS p hp).not_isUnit
    rw [pc]
    exact Polynomial.isUnit_C.2 u
  have nz : (0 : Polynomial (MvPolynomial (Fin n) F)) ∉ S := fun h => not_irreducible_zero (hS 0 h)
  have sum : S.prod.natDegree = (S.map Polynomial.natDegree).sum := Polynomial.natDegree_multiset_prod S nz
  have le := Polynomial.natDegree_le_of_dvd hdiv f0
  have : S.card ≤ (S.map Polynomial.natDegree).sum := by
    have h := Multiset.card_nsmul_le_sum (s := S.map Polynomial.natDegree) (a := 1) (fun x hx => by
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hx
      exact deg1 p hp)
    simpa using h
  omega


end SparseRatInterp
