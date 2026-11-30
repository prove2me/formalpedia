-- Prove2me | solution 1 for RMT.norm_subgaussian_matrices_expectation_hdp_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:28:49.805884+00:00
-- url     : https://prove2.me/submissions/9c468878-eba5-4857-a6a1-6b71249b1d52

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_81.hex_e0.Thm_RMT_norm_le_one_of_mem_euclideanUnitBall
import Theorems.hex_36.hex_dc.Thm_RMT_exists_quarter_centeredMatrixBilinearNet
import Theorems.hex_20.hex_a4.Thm_RMT_matrixOperatorNorm_le_two_mul_signed_sup_of_quarter_centered_bilinear_net
import Theorems.hex_94.hex_a6.Thm_RMT_CenteredMatrixBilinearNet_pairs_nonempty_of_pos
import Theorems.hex_8d.hex_61.Thm_RMT_CenteredMatrixBilinearNet_signedPairs_card_ge_two_of_pos
import Theorems.hex_6d.hex_30.Thm_RMT_CenteredMatrixBilinearNet_sqrt_two_log_signedPairs_card_le
import Theorems.hex_28.hex_57.Thm_RMT_entry_hasSubgaussianMGF_two_mul_max
import Theorems.hex_f6.hex_25.Thm_RMT_inner_randomMatrix_measurable
import Theorems.hex_c9.hex_7f.Thm_RMT_inner_randomMatrix_hasSubgaussianMGF_of_norm_le_one
import Theorems.hex_ec.hex_68.Thm_RMT_HasIndependentMeanZeroSubGaussianUpperTriangle_measurable
import Theorems.hex_43.hex_16.Thm_RMT_HasIndependentMeanZeroSubGaussianUpperTriangle_finite_psi2
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
import Theorems.hex_b4.hex_5d.Thm_IsSubGaussianProcess_mono
import Theorems.hex_d8.hex_3d.Thm_IsSubGaussian_integrable
import Theorems.hex_91.hex_dc.Thm_IsSubGaussian_integrable_exp_mul
import Theorems.hex_ea.hex_9a.Thm_P2M_abs_sup__le_sum_dbe2e7ef27ea
import Theorems.hex_3c.hex_f8.Thm_expected_max_subGaussian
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
namespace RMT
theorem _root_.solution {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Fin m → Fin n → Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    norm_subgaussian_matrices_expectation_hdp A μ := by
  intro hA
  refine ⟨28, by norm_num, ?_⟩
  intro K hK_def hK
  obtain ⟨N, hN_domain, hN_codomain⟩ := exists_quarter_centeredMatrixBilinearNet m n
  let signed : Finset (MatrixBilinearPair m n × Bool) := N.signedPairs
  let Z : MatrixBilinearPair m n × Bool → Ω → ℝ :=
    fun q ω => signedBilinearValue (randomMatrix A ω) q
  have hpairs_nonempty : N.pairs.Nonempty := N.pairs_nonempty_of_pos hm hn
  have hsigned_nonempty : signed.Nonempty := by
    change (N.pairs ×ˢ (Finset.univ : Finset Bool)).Nonempty
    exact hpairs_nonempty.product ⟨true, Finset.mem_univ true⟩
  have hsigned_card : 2 ≤ signed.card := by
    simpa [signed] using N.signedPairs_card_ge_two_of_pos hm hn
  have hK2 : 0 < 2 * K := by nlinarith
  have hentry :
      ∀ i j, HasSubgaussianMGF (A i j) ⟨(2 * K) ^ 2, sq_nonneg (2 * K)⟩ μ :=
    fun i j => entry_hasSubgaussianMGF_two_mul_max hK_def hK hA.finite_psi2 i j
  have hZ_mgf :
      ∀ q ∈ signed, HasSubgaussianMGF (Z q) ⟨(2 * K) ^ 2, sq_nonneg (2 * K)⟩ μ := by
    intro q hq
    have hq_signed : q ∈ N.pairs ×ˢ (Finset.univ : Finset Bool) := by
      simpa [signed, CenteredMatrixBilinearNet.signedPairs] using hq
    have hq_pair : q.1 ∈ N.pairs := (Finset.mem_product.mp hq_signed).1
    have hq_pair' : q.1 ∈ N.domainNet ×ˢ N.codomainNet := by
      simpa [CenteredMatrixBilinearNet.pairs] using hq_pair
    obtain ⟨hx_mem, hy_mem⟩ := Finset.mem_product.mp hq_pair'
    have hx_norm : ‖q.1.1‖ ≤ 1 :=
      norm_le_one_of_mem_euclideanUnitBall (N.domain_subset_unitBall hx_mem)
    have hy_norm : ‖q.1.2‖ ≤ 1 :=
      norm_le_one_of_mem_euclideanUnitBall (N.codomain_subset_unitBall hy_mem)
    have hbase :=
      inner_randomMatrix_hasSubgaussianMGF_of_norm_le_one
        (A := A) (μ := μ) (K := 2 * K) hA.independent hentry hx_norm hy_norm
    by_cases hsign : q.2
    · simpa [Z, signedBilinearValue, hsign] using hbase
    · have hZ_eq : Z q = -fun ω => inner ℝ ((Matrix.toEuclideanLin (randomMatrix A ω)) q.1.1) q.1.2 := by
        funext ω
        simp [Z, signedBilinearValue, hsign]
      rw [hZ_eq]
      exact hbase.neg
  have hZ_meas : ∀ q ∈ signed, Measurable (Z q) := by
    intro q hq
    have hbase := inner_randomMatrix_measurable hA.measurable q.1.1 q.1.2
    by_cases hsign : q.2
    · simpa [Z, signedBilinearValue, hsign] using hbase
    · convert hbase.neg using 1
      funext ω
      simp [Z, signedBilinearValue, hsign]
  have hZ_int : ∀ q ∈ signed, Integrable (Z q) μ := fun q hq => (hZ_mgf q hq).integrable
  have hZ_exp : ∀ q ∈ signed, ∀ t, Integrable (fun ω => exp (t * Z q ω)) μ :=
    fun q hq t => (hZ_mgf q hq).integrable_exp_mul t
  have hZ_cgf :
      ∀ q ∈ signed, ∀ t, cgf (Z q) μ t ≤ t ^ 2 * (2 * K) ^ 2 / 2 := by
    intro q hq t
    calc
      cgf (Z q) μ t
          ≤ ((⟨(2 * K) ^ 2, sq_nonneg (2 * K)⟩ : ℝ≥0) : ℝ) * t ^ 2 / 2 :=
            (hZ_mgf q hq).cgf_le t
      _ = t ^ 2 * (2 * K) ^ 2 / 2 := by
            ring
  have hmax :=
    expected_max_subGaussian (μ := μ) (X := Z) (σ := 2 * K) hK2
      (s := signed) hsigned_nonempty hsigned_card hZ_meas hZ_int hZ_cgf hZ_exp
  have hsup_int :
      Integrable (fun ω => signed.sup' hsigned_nonempty (fun q => Z q ω)) μ := by
    refine Integrable.mono
      (integrable_finsetSum signed (fun q hq => (hZ_int q hq).abs)) ?_ ?_
    · convert (Finset.measurable_sup' hsigned_nonempty (fun q hq => hZ_meas q hq)).aestronglyMeasurable using 1
      funext ω
      simp only [Finset.sup'_apply]
    · refine ae_of_all μ (fun ω => ?_)
      simp only [Real.norm_eq_abs]
      have h_sum_nonneg : 0 ≤ ∑ q ∈ signed, |Z q ω| :=
        Finset.sum_nonneg fun q _ => abs_nonneg _
      rw [abs_of_nonneg h_sum_nonneg]
      convert abs_sup'_le_sum hsigned_nonempty (fun q => Z q ω) using 2
  have hnorm_nonneg : 0 ≤ᵐ[μ] fun ω => matrixOperatorNorm (randomMatrix A ω) :=
    ae_of_all μ fun ω => norm_nonneg _
  have hnorm_le_sup :
      (fun ω => matrixOperatorNorm (randomMatrix A ω)) ≤ᵐ[μ]
        fun ω => 2 * signed.sup' hsigned_nonempty (fun q => Z q ω) := by
    refine ae_of_all μ (fun ω => ?_)
    have hdet :=
      matrixOperatorNorm_le_two_mul_signed_sup_of_quarter_centered_bilinear_net
        (A := randomMatrix A ω) (N := N) hpairs_nonempty
    simpa [signed, Z] using hdet
  have hsqrt_log :
      √(2 * log (signed.card : ℝ)) ≤ 7 * (√(m : ℝ) + √(n : ℝ)) := by
    simpa [signed] using
      N.sqrt_two_log_signedPairs_card_le hm hn hN_domain hN_codomain
  calc
    ∫ ω, matrixOperatorNorm (randomMatrix A ω) ∂μ
        ≤ ∫ ω, 2 * signed.sup' hsigned_nonempty (fun q => Z q ω) ∂μ :=
          integral_mono_of_nonneg hnorm_nonneg (hsup_int.const_mul 2) hnorm_le_sup
    _ = 2 * ∫ ω, signed.sup' hsigned_nonempty (fun q => Z q ω) ∂μ := by
          rw [integral_const_mul]
    _ ≤ 2 * ((2 * K) * √(2 * log (signed.card : ℝ))) :=
          mul_le_mul_of_nonneg_left hmax (by norm_num : (0 : ℝ) ≤ 2)
    _ = 4 * K * √(2 * log (signed.card : ℝ)) := by ring
    _ ≤ 4 * K * (7 * (√(m : ℝ) + √(n : ℝ))) := by
          exact mul_le_mul_of_nonneg_left hsqrt_log (by positivity)
    _ = 28 * K * (√(m : ℝ) + √(n : ℝ)) := by ring
end RMT
