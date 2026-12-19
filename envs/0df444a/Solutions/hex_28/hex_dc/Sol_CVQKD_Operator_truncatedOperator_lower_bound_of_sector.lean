-- Prove2me | solution 1 for CVQKD.Operator.truncatedOperator_lower_bound_of_sector
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:20:53.574178+00:00
-- url     : https://prove2.me/submissions/066fd4a7-e2af-4178-9412-7638dbb0e3b0

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_df.hex_24.Def_CVQKD_Resolution_SectorProjection
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_87.hex_4a.Thm_CVQKD_Operator_integral_coherent_sector_orthogonal_eq_zero
import Theorems.hex_13.hex_3a.Thm_CVQKD_Operator_truncatedOperator_diagonal
import Theorems.hex_bf.hex_1a.Thm_CVQKD_Operator_truncatedOperator_inner
import Theorems.hex_72.hex_be.Thm_CVQKD_Operator_truncatedOperator_isPositive
import Theorems.hex_dc.hex_31.Thm_CVQKD_Resolution_pairSector_inner_eq_zero
import Mathlib.Data.Finsupp.Encodable

noncomputable section

section
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators ComplexOrder ComplexConjugate CVQKD.Resolution Matrix.Norms.Elementwise Topology
open MeasureTheory Set Filter
namespace CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

private theorem pairCutoff_inner_map_orthogonal_eq_zero (n K : ℕ)
    (T : PhysicalSpace n →L[ℂ] PhysicalSpace n)
    (hcross : ∀ k ≤ K, ∀ u v : PhysicalSpace n,
      u ∈ pairSector n k → v ∈ (pairSector n k)ᗮ → inner ℂ u (T v) = 0)
    (u v : PhysicalSpace n) (hu : u ∈ pairCutoff n K) (hv : v ∈ (pairCutoff n K)ᗮ) :
    inner ℂ u (T v) = 0 := by
  obtain ⟨uk, huk, hus⟩ := pairCutoff_decomposition n K u hu
  rw [← hus, sum_inner]
  apply Finset.sum_eq_zero
  intro k hk
  have hkK : k ≤ K := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk
  exact hcross k hkK _ _ (huk k)
    (Submodule.orthogonal_le (pairSector_le_pairCutoff n K k hkK) hv)

private theorem pairSector_family_orthogonal (n : ℕ) :
    OrthogonalFamily ℂ (fun k => pairSector n k) (fun k => (pairSector n k).subtypeₗᵢ) := by
  intro k l hkl u v
  exact pairSector_inner_eq_zero hkl _ _ u.property v.property

private theorem pairCutoff_quadratic_lower_bound_of_sector (n K : ℕ)
    (T : PhysicalSpace n →L[ℂ] PhysicalSpace n) (a : ℝ)
    (hcross : ∀ k ≤ K, ∀ u v : PhysicalSpace n,
      u ∈ pairSector n k → v ∈ (pairSector n k)ᗮ → inner ℂ u (T v) = 0)
    (hlower : ∀ k ≤ K, ∀ u : PhysicalSpace n, u ∈ pairSector n k →
      a * ‖u‖ ^ 2 ≤ (inner ℂ u (T u)).re)
    (u : PhysicalSpace n) (hu : u ∈ pairCutoff n K) :
    a * ‖u‖ ^ 2 ≤ (inner ℂ u (T u)).re := by
  classical
  obtain ⟨uk, huk, hus⟩ := pairCutoff_decomposition n K u hu
  have hnorm : ‖u‖ ^ 2 = ∑ k ∈ Finset.range (K + 1), ‖uk k‖ ^ 2 := by
    rw [← hus]
    exact (pairSector_family_orthogonal n).norm_sum (fun k => ⟨uk k, huk k⟩) _
  have hdiag : inner ℂ u (T u) = ∑ k ∈ Finset.range (K + 1), inner ℂ (uk k) (T (uk k)) := by
    rw [← hus, map_sum, sum_inner]
    apply Finset.sum_congr rfl
    intro k hk
    rw [inner_sum]
    apply Finset.sum_eq_single k
    · intro l hl hkl
      have hv : uk l ∈ (pairSector n k)ᗮ := by
        apply (Submodule.mem_orthogonal _ _).mpr
        intro x hx
        exact pairSector_inner_eq_zero (Ne.symm hkl) x _ hx (huk l)
      exact hcross k (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk) _ _ (huk k) hv
    · exact fun h => (h hk).elim
  rw [hnorm, hdiag, Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  exact hlower k (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk) _ (huk k)

private theorem ambient_quadratic_lower_bound_of_sector (n K : ℕ)
    (T : PhysicalSpace n →L[ℂ] PhysicalSpace n) (hT : 0 ≤ T) (a : ℝ)
    (hcross : ∀ k ≤ K, ∀ u v : PhysicalSpace n,
      u ∈ pairSector n k → v ∈ (pairSector n k)ᗮ → inner ℂ u (T v) = 0)
    (hlower : ∀ k ≤ K, ∀ u : PhysicalSpace n, u ∈ pairSector n k →
      a * ‖u‖ ^ 2 ≤ (inner ℂ u (T u)).re)
    (h : PhysicalSpace n) :
    a * ‖pairCutoffProjection n K h‖ ^ 2 ≤ (inner ℂ h (T h)).re := by
  let V := pairCutoff n K
  let p := pairCutoffProjection n K h
  let q := h - p
  have hp : p ∈ V := V.starProjection_apply_mem h
  have hq : q ∈ Vᗮ := Submodule.sub_starProjection_mem_orthogonal h
  have hc : inner ℂ p (T q) = 0 := pairCutoff_inner_map_orthogonal_eq_zero n K T hcross p q hp hq
  have hpos := (ContinuousLinearMap.nonneg_iff_isPositive T).mp hT
  have hcr : inner ℂ q (T p) = 0 := by
    calc
      _ = inner ℂ (T q) p := (hpos.inner_left_eq_inner_right q p).symm
      _ = conj (inner ℂ p (T q)) := (inner_conj_symm _ _).symm
      _ = 0 := by rw [hc, map_zero]
  have he : (inner ℂ h (T h)).re = (inner ℂ p (T p)).re + (inner ℂ q (T q)).re := by
    have hh : h = p + q := by dsimp [q]; abel
    rw [hh, map_add, inner_add_left, inner_add_right, inner_add_right, hc, hcr,
      zero_add, add_zero, Complex.add_re]
  rw [he]
  exact (pairCutoff_quadratic_lower_bound_of_sector n K T a hcross hlower p hp).trans
    (le_add_of_nonneg_right (hpos.re_inner_nonneg_right q))

private theorem ambient_operator_lower_bound_of_quadratic (n K : ℕ)
    (T : PhysicalSpace n →L[ℂ] PhysicalSpace n) (hT : T.IsPositive) (a : ℝ)
    (hlower : ∀ h : PhysicalSpace n,
      a * ‖pairCutoffProjection n K h‖ ^ 2 ≤ (inner ℂ h (T h)).re) :
    a • pairCutoffProjection n K ≤ T := by
  apply (ContinuousLinearMap.le_def _ _).mpr
  apply ContinuousLinearMap.isPositive_def'.mpr
  refine ⟨hT.isSelfAdjoint.sub ((show IsSelfAdjoint a from rfl).smul
    (pairCutoff n K).starProjection_isSymmetric.isSelfAdjoint), ?_⟩
  intro h
  have hp : (inner ℂ (pairCutoffProjection n K h) h).re =
      ‖pairCutoffProjection n K h‖ ^ 2 :=
    (pairCutoff n K).re_inner_starProjection_eq_normSq h
  have ht : (inner ℂ (T h) h).re = (inner ℂ h (T h)).re :=
    congrArg Complex.re (hT.inner_left_eq_inner_right h h)
  change 0 ≤ (inner ℂ (T h - a • pairCutoffProjection n K h) h).re
  rw [inner_sub_left, Complex.sub_re, RCLike.real_smul_eq_coe_smul (K := ℂ),
    inner_smul_real_left, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  change 0 ≤ (inner ℂ (T h) h).re - ((a : ℂ) * inner ℂ (pairCutoffProjection n K h) h).re
  simpa only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    RCLike.ofReal_re, RCLike.ofReal_im, zero_mul,
    sub_zero, hp, ht] using sub_nonneg.mpr (hlower h)

private theorem truncatedOperator_sector_orthogonal (n : ℕ) (hn : 4 ≤ n)
    (k : ℕ) {η : ℝ} (hη : η < 1) (u v : PhysicalSpace n)
    (hu : u ∈ pairSector n k) (hv : v ∈ (pairSector n k)ᗮ) :
    inner ℂ u (truncatedOperator n η v) = 0 := by
  rw [truncatedOperator_inner n (by omega) hη]
  exact integral_coherent_sector_orthogonal_eq_zero n hn k η hη u v hu hv
end CVQKD.Operator
end

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate CVQKD.Resolution Matrix.Norms.Elementwise Topology
open MeasureTheory Set Filter
open CVQKD
open CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

theorem solution (n : ℕ) (hn : 4 ≤ n)
    (K : ℕ) {η : ℝ} (hη : η < 1) (a : ℝ)
    (hlower : ∀ k ≤ K, ∀ u : PhysicalSpace n, u ∈ pairSector n k →
      a * ‖u‖ ^ 2 ≤ (inner ℂ u (truncatedOperator n η u)).re) :
    a • pairCutoffProjection n K ≤ truncatedOperator n η ∧
    ∀ h : PhysicalSpace n, a * ‖pairCutoffProjection n K h‖ ^ 2 ≤
      ∫ A, ‖inner ℂ (normalizedCoherent n A) h‖ ^ 2 ∂truncatedMeasure n η := by
  have hpos := truncatedOperator_isPositive n (by omega) hη
  have hquad := ambient_quadratic_lower_bound_of_sector n K (truncatedOperator n η)
    ((ContinuousLinearMap.nonneg_iff_isPositive _).mpr hpos) a
    (fun k _ u v hu hv => truncatedOperator_sector_orthogonal n hn k hη u v hu hv) hlower
  refine ⟨ambient_operator_lower_bound_of_quadratic n K _ hpos a hquad, ?_⟩
  intro h
  have hb := hquad h
  rw [truncatedOperator_diagonal n (by omega) hη] at hb
  simpa only [norm_inner_symm h] using hb
