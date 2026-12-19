-- Prove2me | solution 1 for CVQKD.Operator.sector_lower_bound_of_omitted_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:21:57.739041+00:00
-- url     : https://prove2.me/submissions/28352e8b-d7b3-477a-b3a9-17eb849b6d59

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_62.hex_1a.Def_CVQKD_Operator_SectorDefect
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_e1.hex_9e.Thm_CVQKD_Operator_ae_mem_matrixBall_truncatedMeasure
import Theorems.hex_b0.hex_44.Thm_CVQKD_Operator_diagonal_rankOne_integral
import Theorems.hex_cc.hex_f2.Thm_CVQKD_Operator_inner_sector_normalizedCoherent
import Theorems.hex_f7.hex_d5.Thm_CVQKD_Operator_integrable_rankOne_of_norm_sq
import Theorems.hex_b2.hex_db.Thm_CVQKD_Operator_measurableSet_truncatedDomain
import Theorems.hex_bf.hex_1a.Thm_CVQKD_Operator_truncatedOperator_inner
import Theorems.hex_14.hex_c7.Thm_CVQKD_Resolution_finiteSectorResolution
import Theorems.hex_3c.hex_ae.Thm_CVQKD_Resolution_integrable_sectorMatrixElement

noncomputable section

section
open scoped CVQKD.Operator.LocalInst_CVQKD_Operator_SectorDefect
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators ENNReal ComplexConjugate CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory
namespace CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

private theorem integrable_sectorVector_diagonal (n : ℕ) (hn : 4 ≤ n) (k : ℕ) (u : pairSector n k) :
    Integrable (fun A => ‖inner ℂ u (sectorVector n k A)‖ ^ 2) (manuscriptMeasure n) := by
  have h := (integrable_sectorMatrixElement hn k k u u).re
  convert h using 1
  funext A
  change ‖inner ℂ (u : PhysicalSpace n) (normalizedSector n k A)‖ ^ 2 = _
  unfold sectorMatrixElement
  rw [← inner_conj_symm (normalizedSector n k A) (u : PhysicalSpace n),
    Complex.mul_conj]
  change _ = Complex.normSq _
  exact (Complex.normSq_eq_norm_sq _).symm

private theorem integrable_sectorVector_norm_sq (n : ℕ) (hn : 4 ≤ n) (k : ℕ) :
    Integrable (fun A => ‖sectorVector n k A‖ ^ 2) (manuscriptMeasure n) := by
  let b := stdOrthonormalBasis ℂ (pairSector n k)
  have he (A : ParameterMatrix) := b.sum_sq_norm_inner_right (sectorVector n k A)
  simp_rw [← he]
  exact integrable_finsetSum _ (fun i _ => integrable_sectorVector_diagonal n hn k (b i))

private theorem integrable_sectorRankOne (n : ℕ) (hn : 4 ≤ n) (k : ℕ) :
    Integrable (sectorRankOne n k) (manuscriptMeasure n) := by
  have hm := (continuous_sectorVector n k).aestronglyMeasurable (μ := manuscriptMeasure n)
  have hi := integrable_rankOne_of_norm_sq hm (integrable_sectorVector_norm_sq n hn k)
  convert! hi using 1

private theorem integral_sectorRankOne_eq_one (n : ℕ) (hn : 4 ≤ n) (k : ℕ) :
    (∫ A, sectorRankOne n k A ∂manuscriptMeasure n) = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  have hi := inner_rankOne_integral (ψ := sectorVector n k)
    (by convert! integrable_sectorRankOne n hn k using 1) u v
  convert! hi.trans ((finiteSectorResolution n hn k k u v u.property v.property).2) using 1
  simp

private theorem integral_truncated_sectorRankOne (n : ℕ) (hn : 4 ≤ n) (k : ℕ)
    {η : ℝ} (hη : η < 1) :
    (∫ A, sectorRankOne n k A ∂truncatedMeasure n η) = sectorCompression n k η := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  have hi := inner_rankOne_integral (μ := truncatedMeasure n η) (ψ := sectorVector n k)
    (by convert! (integrable_sectorRankOne n hn k).restrict (s := truncatedDomain η) using 1) u v
  convert! hi.trans ?_ using 1
  change _ = inner ℂ u ((pairSector n k).orthogonalProjectionOnto (truncatedOperator n η v))
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    truncatedOperator_inner n (by omega) hη]
  apply integral_congr_ae
  filter_upwards [ae_mem_matrixBall_truncatedMeasure n hη] with A hA
  rw [inner_sector_normalizedCoherent n (by omega) k u u.property A hA]
  have hv := congrArg conj (inner_sector_normalizedCoherent n (by omega) k v v.property A hA)
  simp only [inner_conj_symm] at hv
  rw [hv]
  rfl

private theorem sectorDefect_eq_omittedSectorOperator (n : ℕ) (hn : 4 ≤ n) (k : ℕ)
    {η : ℝ} (hη : η < 1) : sectorDefect n k η = omittedSectorOperator n k η := by
  have hi := integral_add_compl (μ := manuscriptMeasure n) (measurableSet_truncatedDomain η) (f := sectorRankOne n k) (by convert! integrable_sectorRankOne n hn k using 1)
  rw [integral_sectorRankOne_eq_one n hn k] at hi
  change (∫ A, sectorRankOne n k A ∂truncatedMeasure n η) + omittedSectorOperator n k η = 1 at hi
  rw [integral_truncated_sectorRankOne n hn k hη] at hi
  unfold sectorDefect
  exact (eq_sub_of_add_eq' hi).symm
end CVQKD.Operator
end

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ENNReal ComplexConjugate CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory
open CVQKD
open CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution
open scoped CVQKD.Operator.LocalInst_CVQKD_Operator_SectorDefect

theorem solution (n : ℕ) (hn : 4 ≤ n) (k : ℕ)
    {η e : ℝ} (hη : η < 1)
    (he : (∫ A in (truncatedDomain η)ᶜ, ‖normalizedSector n k A‖ ^ 2 ∂manuscriptMeasure n) ≤ e)
    (u : PhysicalSpace n) (hu : u ∈ pairSector n k) :
    (1 - e) * ‖u‖ ^ 2 ≤ (inner ℂ u (truncatedOperator n η u)).re := by
  let v : pairSector n k := ⟨u, hu⟩
  have hd := diagonal_rankOne_integral (μ := (manuscriptMeasure n).restrict (truncatedDomain η)ᶜ)
    (ψ := sectorVector n k)
    (by convert! (integrable_sectorRankOne n hn k).restrict (s := (truncatedDomain η)ᶜ) using 1) v
  have hbound : (∫ A in (truncatedDomain η)ᶜ,
      ‖inner ℂ v (sectorVector n k A)‖ ^ 2 ∂manuscriptMeasure n) ≤ ‖u‖ ^ 2 * e := by
    calc
      _ ≤ ∫ A in (truncatedDomain η)ᶜ, ‖u‖ ^ 2 * ‖sectorVector n k A‖ ^ 2 ∂manuscriptMeasure n := by
        apply integral_mono_ae (integrable_sectorVector_diagonal n hn k v).restrict
          ((integrable_sectorVector_norm_sq n hn k).restrict.const_mul _)
        filter_upwards with A
        have h := norm_inner_le_norm (𝕜 := ℂ) v (sectorVector n k A)
        have hsq := pow_le_pow_left₀ (norm_nonneg (inner ℂ v (sectorVector n k A))) h 2
        rw [mul_pow] at hsq
        convert! hsq using 1
      _ = ‖u‖ ^ 2 * ∫ A in (truncatedDomain η)ᶜ, ‖normalizedSector n k A‖ ^ 2 ∂manuscriptMeasure n := by
        rw [integral_const_mul]
        rfl
      _ ≤ ‖u‖ ^ 2 * e := mul_le_mul_of_nonneg_left he (sq_nonneg _)
  have hd' : (inner ℂ v (sectorDefect n k η v)).re ≤ ‖u‖ ^ 2 * e := by
    rw [sectorDefect_eq_omittedSectorOperator n hn k hη]
    convert! hd.trans_le hbound using 1
  have hvalue : (inner ℂ v (sectorDefect n k η v)).re =
      ‖u‖ ^ 2 - (inner ℂ u (truncatedOperator n η u)).re := by
    change (inner ℂ v (v - (pairSector n k).orthogonalProjectionOnto
      (truncatedOperator n η u))).re = _
    rw [inner_sub_right, Complex.sub_re, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    have hv : (inner ℂ v v).re = ‖u‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) u).symm
    rw [hv]
  rw [hvalue] at hd'
  nlinarith
