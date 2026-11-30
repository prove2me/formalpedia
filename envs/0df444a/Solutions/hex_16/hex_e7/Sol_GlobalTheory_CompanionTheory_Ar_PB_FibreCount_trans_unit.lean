-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FibreCount.trans_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:27:38.187302+00:00
-- url     : https://prove2.me/submissions/717a0f3a-1feb-4fdf-a448-7d2bc54d6510

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_ff.hex_77.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SameOrbitRefl
import Definitions.hex_15.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsImg
import Definitions.hex_b5.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishingStatement
import Definitions.hex_a5.hex_16.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPointsStatement
import Definitions.hex_1e.hex_08.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticFirstStatement
import Definitions.hex_db.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticThirdStatement
import Definitions.hex_4a.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsOverPt
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_ec.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Values
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_55.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticFifth
import Theorems.hex_36.hex_da.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibreCount_isValueAt_of_regAt
import Theorems.hex_80.hex_72.Thm_P2M_GlobalTheory_CompanionTheory_Ar_PB_FibreCount_isValueAt_sum__56e81b20b3bc
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_e8.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_isUnit
import Theorems.hex_e7.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_An_LocAn_det
import Theorems.hex_6b.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_An_LocAn_mul
import Theorems.hex_80.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_inv
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_b3.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isValueAt_mul_d91c22cfe178
import Theorems.hex_54.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isValueAt_one_841979791225
import Theorems.hex_8c.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isValueAt_zero_4d4e53901f14


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FibreCount
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} {N j : ℕ} {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)] {Φ' : Type} [Field Φ']
  {y' : (Σ k, ι' k) → Φ'}
namespace GlobalTheory.CompanionTheory.Ar.PB.FibreCount
theorem _root_.solution {M : FlagModel y Ψ N j} {M' : FlagModel y' Ψ N j} (Cv : FlagCover M' M)
    {b : (Σ k, baseIdx ι' M'.blk k) → ℂ} (hb : b ∈ mcPts (mCoordIdeal M'.x))
    {F' : FrameData ι' Ψ N M'.Ω M'.blk} {F : FrameData ι Ψ N M.Ω M.blk} (hF' : M'.IsFrame F') (hF : M.IsFrame F)
    (hg' : M'.GoodAt F' (mCoordIdeal b)) (hg : M.GoodAt F (mCoordIdeal (b ∘ Cv.v))) (τ : Ψ) :
    IsBlockDiag j (Cv.trans F' F b τ) ∧ (Cv.trans F' F b τ).det ≠ 0 := by
  set A := ((F.T τ).map Cv.φ)⁻¹ * F'.T τ with hA
  set B := (F'.T τ)⁻¹ * (F.T τ).map Cv.φ with hB
  have hd : IsUnit ((F.T τ).map Cv.φ).det := by
    have e : ((F.T τ).map Cv.φ).det = Cv.φ (F.T τ).det := (RingHom.map_det Cv.φ (F.T τ)).symm
    rw [e]
    exact ((map_ne_zero Cv.φ).2 (hF.1 τ).2).isUnit
  have hd' : IsUnit (F'.T τ).det := (hF'.1 τ).2.isUnit
  have hAB : A * B = 1 := by
    rw [hA, hB, Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hd', Matrix.nonsing_inv_mul _ hd]
  have hreg := Cv.agree b hb F' F hF' hF hg' hg τ
  have hvA : ∀ a c, IsValueAt M'.x (A a c) b (valAt M'.x (A a c) b) := fun a c => isValueAt_of_regAt hb (hreg a c).1
  have hvB : ∀ a c, IsValueAt M'.x (B a c) b (valAt M'.x (B a c) b) := fun a c => isValueAt_of_regAt hb (hreg a c).2
  constructor
  · intro a c h
    have hblk : IsBlockDiag j A := (((hF.1 τ).1.map Cv.φ).inv hd).mul (hF'.1 τ).1
    have h1 := hvA a c
    rw [hblk a c h] at h1
    show valAt M'.x (A a c) b = 0
    rw [hblk a c h]
    exact isValueAt_zero hb h1
  · have hinv : Cv.trans F' F b τ * Matrix.of (fun a c => valAt M'.x (B a c) b) = 1 := by
      ext a c
      have hv := isValueAt_sum' (x := M'.x) (z := b) Finset.univ (fun e => A a e * B e c)
        (fun e => valAt M'.x (A a e) b * valAt M'.x (B e c) b) (fun e => isValueAt_mul (hvA a e) (hvB e c))
      rw [← Matrix.mul_apply, hAB] at hv
      rw [Matrix.mul_apply]
      by_cases e : a = c
      · subst e
        rw [Matrix.one_apply_eq] at hv ⊢
        exact isValueAt_one hb hv
      · rw [Matrix.one_apply_ne e] at hv ⊢
        exact isValueAt_zero hb hv
    intro h0
    have h1 := congrArg Matrix.det hinv
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
end GlobalTheory.CompanionTheory.Ar.PB.FibreCount
