-- Prove2me | solution 1 for RootFieldNumerics.Sq.intNum_cmp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T12:27:41.00721+00:00
-- url     : https://prove2.me/submissions/8c8a1b62-cb73-4a55-8bdd-0f4722b4d7f4

import Definitions.hex_37.hex_3f.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushDim
import Definitions.hex_c4.hex_a9.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushUnit
import Definitions.hex_56.hex_23.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushNumEq
import Definitions.hex_a2.hex_4b.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushMap
import Definitions.hex_3b.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsArithVarOfBlockAlgebraic
import Definitions.hex_da.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BlockJoinInclusionsCompat
import Definitions.hex_ea.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsC2AtOfIsPotential
import Definitions.hex_9c.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DegreeGenericOfDegree
import Definitions.hex_45.hex_36.Def_Development_WeilBound_CoreStatements_FlagImmersions_AevalEqZeroOfMem
import Theorems.hex_00.hex_ed.Thm_RootFieldNumerics_Sq_valEq_of_lineIso
import Theorems.hex_3d.hex_72.Thm_RootFieldNumerics_Sq_exists_ratio
import Theorems.hex_3b.hex_c0.Thm_RootFieldNumerics_Sq_finrank_ratio
import Theorems.hex_61.hex_8e.Thm_RootFieldNumerics_Sq_num_pull
import Theorems.hex_35.hex_6b.Thm_RootFieldNumerics_Sq_isPt_of_birational
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_16.hex_1b.Thm_SheetDecomposition_ValEq_symm
import Theorems.hex_1c.hex_d4.Thm_SheetDecomposition_ValEq_trans
import Theorems.hex_a5.hex_c9.Thm_SheetDecomposition_ne_of_arith
import Theorems.hex_4e.hex_0e.Thm_SheetDecomposition_numEq
import Theorems.hex_f5.hex_48.Thm_SheetDecomposition_ptDim
import Theorems.hex_e3.hex_5f.Thm_SheetDecomposition_unitZero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics RootFieldNumerics.Sq
open MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp SheetDecomposition
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.CoordinateConeArithVar
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]
variable {K₁ : Type} [Fintype K₁] {ι₁ : K₁ → Type} [∀ k, Fintype (ι₁ k)]
variable {L : Type} [Field L] [CharZero L]
open Classical
namespace RootFieldNumerics.Sq
theorem _root_.solution (hP : NumPull) {K₂ : Type} [Fintype K₂] {ι₂ : K₂ → Type} [∀ k, Fintype (ι₂ k)] (y : (Σ k, ι k) → Ω)
    {κ₁ : K₁ → K} {v₁ : (Σ k, ι₁ k) → Σ k, ι k} {κ₂ : K₂ → K} {v₂ : (Σ k, ι₂ k) → Σ k, ι k} (h₁ : IsBlockMap κ₁ v₁)
    (h₂ : IsBlockMap κ₂ v₂) {d : ℕ} (hy : IsArithVar (mCoordIdeal y) (d + 1))
    (e₁ : IntermediateField.relfinrank (blockFnField (y ∘ v₁)) (blockFnField y) ≠ 0)
    (e₂ : IntermediateField.relfinrank (blockFnField (y ∘ v₂)) (blockFnField y) ≠ 0) (a₁ : Fin d → K₁ → ℤ) (a₂ : Fin d → K₂ → ℤ)
    (h : ∀ j, ∃ f g, IsLineIso (mCoordIdeal y) (pullDeg κ₁ (a₁ j)) (pullDeg κ₂ (a₂ j)) f g) :
    (IntermediateField.relfinrank (blockFnField (y ∘ v₁)) (blockFnField y) : ℤ) *
        NumbersDVR.intNum ℚ ((mCoordIdeal (y ∘ v₁)).map (MvPolynomial.map (Int.castRingHom ℚ))) a₁ =
      (IntermediateField.relfinrank (blockFnField (y ∘ v₂)) (blockFnField y) : ℤ) *
        NumbersDVR.intNum ℚ ((mCoordIdeal (y ∘ v₂)).map (MvPolynomial.map (Int.castRingHom ℚ))) a₂ := by
  choose c hc using ne_of_arith hy
  obtain ⟨L, _, _, φ, z, hφ, hr, hb, hI⟩ := exists_ratio y c hc
  rw [← hI] at hy h
  have hz : IsPt ℚ z d := isPt_of_birational hb hy
  refine (num_pull hP hI h₁ hz (finrank_ratio hc hφ hr h₁) e₁ a₁).symm.trans
    (Eq.trans ?_ (num_pull hP hI h₂ hz (finrank_ratio hc hφ hr h₂) e₂ a₂))
  refine numEq ptDim hP (unitZero ptDim) ℚ L K ι K ι z z d _ _ hz hz fun j => ?_
  obtain ⟨f, g, hfg⟩ := h j
  exact valEq_of_lineIso hz.1 hfg
end RootFieldNumerics.Sq
