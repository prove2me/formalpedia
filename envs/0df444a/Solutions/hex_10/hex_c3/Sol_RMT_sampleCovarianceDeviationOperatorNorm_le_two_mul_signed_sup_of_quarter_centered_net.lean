-- Prove2me | solution 1 for RMT.sampleCovarianceDeviationOperatorNorm_le_two_mul_signed_sup_of_quarter_centered_net
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:58:41.523193+00:00
-- url     : https://prove2.me/submissions/862cd12f-1212-4d62-ab8a-5240b9246f65

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_0e.hex_30.Thm_RMT_sampleCovarianceDeviationOperatorNorm_le_two_mul_of_quarter_centered_quadratic_net
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.subtypeMask_apply


attribute [local simp] RMT.randomMatrix_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (N : CenteredMatrixBilinearNet n n (1 / 4)) (hN : N.domainNet.Nonempty) :
    sampleCovarianceDeviationOperatorNorm A ≤
      2 * (N.signedDomain.sup'
        (hN.product ⟨true, Finset.mem_univ true⟩)
        (signedSampleCovarianceDeviationValue A)) := by
  let signed : Finset (EuclideanSpace ℝ (Fin n) × Bool) := N.signedDomain
  let signedValue : EuclideanSpace ℝ (Fin n) × Bool → ℝ :=
    signedSampleCovarianceDeviationValue A
  have hsigned : signed.Nonempty :=
    hN.product ⟨true, Finset.mem_univ true⟩
  let u : ℝ := signed.sup' hsigned signedValue
  have hnet : ∀ x ∈ N.domainNet,
      |(m : ℝ)⁻¹ * ‖A.toEuclideanLin x‖ ^ 2 - ‖x‖ ^ 2| ≤ u := by
    intro x hx
    let z : ℝ := (m : ℝ)⁻¹ * ‖A.toEuclideanLin x‖ ^ 2 - ‖x‖ ^ 2
    by_cases hz : 0 ≤ z
    · have hp_signed : (x, true) ∈ signed := by
        change (x, true) ∈ N.domainNet ×ˢ (Finset.univ : Finset Bool)
        exact Finset.mem_product.mpr ⟨hx, Finset.mem_univ true⟩
      calc
        |(m : ℝ)⁻¹ * ‖A.toEuclideanLin x‖ ^ 2 - ‖x‖ ^ 2| = z := by
          exact abs_of_nonneg hz
        _ = signedValue (x, true) := by
          simp [signedValue, signedSampleCovarianceDeviationValue, z]
        _ ≤ u := Finset.le_sup' signedValue hp_signed
    · have hzneg : z < 0 := lt_of_not_ge hz
      have hp_signed : (x, false) ∈ signed := by
        change (x, false) ∈ N.domainNet ×ˢ (Finset.univ : Finset Bool)
        exact Finset.mem_product.mpr ⟨hx, Finset.mem_univ false⟩
      calc
        |(m : ℝ)⁻¹ * ‖A.toEuclideanLin x‖ ^ 2 - ‖x‖ ^ 2| = -z := by
          exact abs_of_neg hzneg
        _ = signedValue (x, false) := by
          simp [signedValue, signedSampleCovarianceDeviationValue, z]
        _ ≤ u := Finset.le_sup' signedValue hp_signed
  have hu : 0 ≤ u := by
    obtain ⟨x, hx⟩ := hN
    exact (abs_nonneg _).trans (hnet x hx)
  calc
    sampleCovarianceDeviationOperatorNorm A ≤ 2 * u :=
      sampleCovarianceDeviationOperatorNorm_le_two_mul_of_quarter_centered_quadratic_net
        A N hu hnet
    _ = 2 * (N.signedDomain.sup'
        (hN.product ⟨true, Finset.mem_univ true⟩)
        (signedSampleCovarianceDeviationValue A)) := by rfl
end RMT
