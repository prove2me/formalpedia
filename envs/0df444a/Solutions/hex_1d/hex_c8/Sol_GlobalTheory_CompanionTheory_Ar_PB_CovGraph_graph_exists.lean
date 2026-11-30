-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.CovGraph.graph_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:27:35.811042+00:00
-- url     : https://prove2.me/submissions/2bb6af37-d949-4d46-a02a-c4d8555ef0c1

import Mathlib
import Definitions.hex_f7.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TransPtBase
import Definitions.hex_56.hex_97.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverTransferIdealEqStatement
import Definitions.hex_d9.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverBlockFieldEqStatement
import Definitions.hex_79.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ScaledCoordinatesValueAtPointStatement
import Definitions.hex_32.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CoordinateRatioValueAtPointStatement
import Definitions.hex_49.hex_38.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverFramesLiftPointStatement
import Definitions.hex_c2.hex_79.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverBaseBlockValueStatement
import Definitions.hex_0c.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverBasePointMapsToPointsStatement
import Definitions.hex_49.hex_23.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticNinth
import Theorems.hex_fc.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_imageZ_inl
import Theorems.hex_1e.hex_0e.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_imageZ_inr
import Theorems.hex_dd.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_pts
import Theorems.hex_e8.hex_d0.Thm_GlobalTheory_T_flag_cover_block_field_eq
import Theorems.hex_5f.hex_9c.Thm_GlobalTheory_T_flag_cover_transfer_ideal_eq
import Theorems.hex_dd.hex_36.Thm_P2M_GroundTheory_Heights__Heights_ConeTrdeg_proof_69ca55d428ae
import Theorems.hex_82.hex_08.Thm_P2M_GroundTheory_Heights__Heights_CoordConeArithVar_proof_c88814975c4f
import Theorems.hex_c9.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_CoordArithOfFnField_nonzero_of_relevant_a7807c583d25
import Theorems.hex_8e.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_CoordArithOfFnField_proof_0b345c655c4f
import Theorems.hex_61.hex_40.Thm_P2M_GroundTheory_Heights__Heights_IntDomainDim_proof_5fd7126bc8a9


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
open GlobalTheory.CompanionTheory.Ar.PB.CovGraph
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.CovGraph
namespace GlobalTheory.CompanionTheory.Ar.PB.CovGraph
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (K' : Type) [Fintype K'] (ι' : K' → Type) [∀ k, Fintype (ι' k)] (Φ' : Type) [Field Φ'] (y' : (Σ k, ι' k) → Φ') (M' : FlagModel y' Ψ N j) (Cv : FlagCover M' M) (d : ℕ), IsArithVar (mCoordIdeal y) (d + 2) → IsArithVar (mCoordIdeal y') (d + 2) → ∃ Pt : Ideal (MRing (Sum.elim ι ι')), IsArithVar Pt (d + 2) ∧ imageZ inlV Pt = mCoordIdeal y ∧ imageZ inrV Pt = mCoordIdeal y' ∧ ∀ z ∈ mcPts (mCoordIdeal y'), ∀ w ∈ mcPts (mCoordIdeal y), CovMap.IsImg Cv z w → ∃ zt ∈ mcPts Pt, (∀ p, zt (inlV p) = w p) ∧ ∀ q, zt (inrV q) = z q := by
  intro K _ ι _ Φ _ y Ψ _ _ N j M K' _ ι' _ Φ' _ y' M' Cv d hy hy'
  haveI : CharZero Φ' := charZero_of_injective_algebraMap (algebraMap M'.Ω Φ').injective
  have hid := GlobalTheory.T.flag_cover_transfer_ideal_eq K ι Φ y Ψ N j M K' ι' Φ' y' M' Cv
  obtain ⟨c', hc'⟩ := GroundTheory.Heights₂.Heights.HilbertSamuel.CoordArithOfFnField.nonzero_of_relevant y' hy'.2.1.2.2
  obtain ⟨c, hc⟩ := GroundTheory.Heights₂.Heights.HilbertSamuel.CoordArithOfFnField.nonzero_of_relevant (transPt Cv)
    (by rw [hid]; exact hy.2.1.2.2)
  have hnz : ∀ kk : K ⊕ K', ∃ i : Sum.elim ι ι' kk, pairV (transPt Cv) y' ⟨kk, i⟩ ≠ 0 := by
    rintro (k | k)
    · exact ⟨c k, hc k⟩
    · exact ⟨c' k, hc' k⟩
  obtain ⟨k₀⟩ := hy'.1
  refine ⟨mCoordIdeal (pairV (transPt Cv) y'), ?_, ?_, imageZ_inr _ _, fun z hz w hw himg =>
    ⟨pairV w z, pts K ι Φ y Ψ N j M K' ι' Φ' y' M' Cv z hz w hw himg, fun _ => rfl, fun _ => rfl⟩⟩
  · exact GroundTheory.Heights₂.Heights.HilbertSamuel.CoordArithOfFnField.proof K' ι' (K ⊕ K') (Sum.elim ι ι') Φ' y'
      (pairV (transPt Cv) y') (d + 2) ⟨Sum.inr k₀⟩ hnz
      (GlobalTheory.T.flag_cover_block_field_eq K ι Φ y Ψ N j M K' ι' Φ' y' M' Cv (fun k => ⟨c' k, hc' k⟩)) hy'
  · rw [imageZ_inl, hid]
end GlobalTheory.CompanionTheory.Ar.PB.CovGraph
