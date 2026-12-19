-- Prove2me | solution 1 for CVQKD.TraceClass.HermitianTC.exists_finiteImage_approx
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:18:14.457532+00:00
-- url     : https://prove2.me/submissions/eec5e530-97f2-4e01-9ca5-8bb5292739bb

import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Theorems.hex_0d.hex_e4.Thm_CVQKD_TraceClass_HermitianTC_exists_finiteIsometry_containing

noncomputable section

/-! The Hermitian trace norm is exactly the supremum of the ordinary matrix
trace norms of all finite orthonormal compressions. The ambient Hilbert space
is arbitrary and complete; no finite-dimensional or separability assumption is
made. The proof uses finite square-root-column approximation. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open CVQKD
open CVQKD.TraceClass
open CVQKD.TraceClass.HermitianTC
open CVQKD.Operator ContinuousLinearMap InnerProductSpace
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem solution (T : HermitianTC H) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (J : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] H)
      (S : HermitianTC (EuclideanSpace ℂ (Fin m))),
      ‖T - sandwichMap J.toContinuousLinearMap S‖ < ε := by
  classical
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H
  obtain ⟨A, B, hA, hB, hT⟩ := positive_decomposition T
  obtain ⟨s, hs⟩ := exists_columnApprox b hA (half_pos hε)
  obtain ⟨t, ht⟩ := exists_columnApprox b hB (half_pos hε)
  let v := fun i => CFC.sqrt (operator A) (b i)
  let w := fun i => CFC.sqrt (operator B) (b i)
  obtain ⟨m, J, hJ⟩ := exists_finiteIsometry_containing (s.image v ∪ t.image w)
  have hv : ∀ i ∈ s, ∃ y, J y = v i := by
    intro i hi
    exact hJ _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
  have hw : ∀ i ∈ t, ∃ y, J y = w i := by
    intro i hi
    exact hJ _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
  let R := columnApprox b A s - columnApprox b B t
  have hfix : sandwichMap J.toContinuousLinearMap
      (sandwichMap J.toContinuousLinearMap.adjoint R) = R := by
    dsimp [R, columnApprox]
    simp only [map_sub, map_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨y, hy⟩ := hv i hi
      change sandwichMap J.toContinuousLinearMap
        (sandwichMap J.toContinuousLinearMap.adjoint (rankOneHermitian (v i))) =
          rankOneHermitian (v i)
      rw [← hy]
      have hr := sandwichMap_rankOneHermitian J.toContinuousLinearMap y
      change sandwichMap J.toContinuousLinearMap (rankOneHermitian y) =
        rankOneHermitian (J y) at hr
      rw [← hr, sandwichMap_adjoint_isometry]
    · apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨y, hy⟩ := hw i hi
      change sandwichMap J.toContinuousLinearMap
        (sandwichMap J.toContinuousLinearMap.adjoint (rankOneHermitian (w i))) =
          rankOneHermitian (w i)
      rw [← hy]
      have hr := sandwichMap_rankOneHermitian J.toContinuousLinearMap y
      change sandwichMap J.toContinuousLinearMap (rankOneHermitian y) =
        rankOneHermitian (J y) at hr
      rw [← hr, sandwichMap_adjoint_isometry]
  refine ⟨m, J, sandwichMap J.toContinuousLinearMap.adjoint R, ?_⟩
  rw [hfix, hT]
  have heq : A - B - R = (A - columnApprox b A s) - (B - columnApprox b B t) := by
    dsimp [R]
    abel
  rw [heq]
  exact (norm_sub_le _ _).trans_lt (by linarith)
