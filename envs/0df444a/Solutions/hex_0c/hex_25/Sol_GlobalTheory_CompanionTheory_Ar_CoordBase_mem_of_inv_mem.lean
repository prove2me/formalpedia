-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.CoordBase.mem_of_inv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:49:43.570419+00:00
-- url     : https://prove2.me/submissions/816f7c5a-6293-4725-876d-b27933c3dd40

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_98.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkSpecializes
import Definitions.hex_ff.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtFractionNoetherianClosed
import Definitions.hex_37.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordOverIntOfFiniteOrder

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.CoordBase
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.CoordBase
theorem _root_.solution (S : Subring Ω) {w : Ω} (hw0 : w ≠ 0) (hinv : w⁻¹ ∈ S)
    (hi : IsIntegral ℤ w) : w ∈ S := by
  obtain ⟨P, hm, hP⟩ := hi
  have hdeg : P.natDegree ≠ 0 := by
    intro h0
    have c0 : P.coeff 0 = 1 := by
      have := hm.coeff_natDegree
      rwa [h0] at this
    have h1 : P = 1 := by
      have := Polynomial.eq_C_of_natDegree_eq_zero h0
      rw [c0] at this
      simpa using this
    simp [h1] at hP
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hdeg
  have hlead : P.coeff (n + 1) = 1 := by
    have := hm.coeff_natDegree
    rwa [hn] at this
  rw [Polynomial.eval₂_eq_sum_range, hn, Finset.sum_range_succ, hlead] at hP
  have hterm : ∀ i ∈ Finset.range (n + 1), (algebraMap ℤ Ω) (P.coeff i) * w ^ i =
      ((algebraMap ℤ Ω) (P.coeff i) * (w⁻¹) ^ (n - i)) * w ^ n := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have e : w ^ n = w ^ i * w ^ (n - i) := by rw [← pow_add]; congr 1; omega
    rw [e, inv_pow]
    have : w ^ (n - i) ≠ 0 := pow_ne_zero _ hw0
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, map_one, _root_.one_mul, pow_succ', ← add_mul] at hP
  have hz := (mul_eq_zero.1 hP).resolve_right (pow_ne_zero _ hw0)
  rw [eq_neg_of_add_eq_zero_right hz]
  refine S.neg_mem (S.sum_mem fun i _ => S.mul_mem ?_ (S.pow_mem hinv _))
  rw [eq_intCast]
  exact intCast_mem S _
end GlobalTheory.CompanionTheory.Ar.CoordBase
