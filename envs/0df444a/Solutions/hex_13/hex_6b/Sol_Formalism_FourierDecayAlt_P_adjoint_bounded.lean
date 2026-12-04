-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.adjoint_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:53:49.916844+00:00
-- url     : https://prove2.me/submissions/a595d17a-8525-48c1-a177-8de60bf6f292

import Mathlib
import Definitions.hex_57.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhoAntitoneOfInterlacing
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a9.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResidueForm
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_4d.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EnergyEstimateFromParts
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_e0.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelWordsAssemble
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_8d.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarCommuteTransposedRMatrixEntry
import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_c8.hex_7c.Def_Formalism_HermitianCurvature_StatementR
import Definitions.hex_1c.hex_6e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PolyInMul
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Theorems.hex_11.hex_30.Thm_Formalism_FourierDecayAlt_P_MAx3_F_level_unique
import Theorems.hex_8f.hex_d6.Thm_Formalism_FourierDecayAlt_P_MAx3_F_cutWord_of
import Theorems.hex_c0.hex_29.Thm_Formalism_FourierDecayAlt_P_MAx3_F_ixOf_iotaOf
import Theorems.hex_4e.hex_b3.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_ipA_conj
import Theorems.hex_71.hex_b0.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_pair_sum
import Theorems.hex_dc.hex_58.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_F_mulF
import Theorems.hex_66.hex_d6.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_F_gmulF
import Theorems.hex_e8.hex_7b.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_F_dgX
import Theorems.hex_00.hex_64.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_F_gst
import Theorems.hex_d3.hex_3b.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_QA_left
import Theorems.hex_1b.hex_f6.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_QA_right
import Theorems.hex_2d.hex_45.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_ring_id
import Theorems.hex_43.hex_f8.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_pair_int
import Theorems.hex_1c.hex_40.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_swap_int
import Theorems.hex_ea.hex_7c.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_admissible_cutoff_product
import Theorems.hex_ad.hex_47.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_ipA_sum_j
import Theorems.hex_55.hex_f9.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_int_sum_j
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_bc.hex_01.Thm_Formalism_FourierDecayAlt_P_analytic_laws
import Theorems.hex_33.hex_da.Thm_Formalism_FourierDecayAlt_P_model_frame_analytic
import Theorems.hex_09.hex_43.Thm_Formalism_FourierDecayAlt_P_sites_admissible


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr MeasureTheory
open Formalism.FourierDecayAlt.P.MAx3.Z Formalism.FourierDecayAlt.P.MAx3.AD Formalism.FourierDecayAlt.P.MAx3.AB
open ComplexConjugate
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.MA.AdjBQ := by
  intro P l L j lam α β Lb c Ntot hH w hw hl Y hY ε ε₂ hε hε₂
  obtain ⟨⟨hOK, hl1, hlk, hML, hu, hu', hαβ, hcut⟩, hD, hA, hE, hN1, -⟩ := id hH
  have hTTp : 0 < P.TT := mul_pos hOK.T_pos hOK.T'_pos
  have hLaw := analytic_laws P.r P.TT hTTp.le
  have hcw : M.CutWord P l (wordP w) := MAx3.F.cutWord_of hH c w hw (by omega)
  obtain ⟨L', hL', -, -, hFC⟩ := model_frame_analytic P hOK l hl1 hlk
  have hLL := MAx3.F.level_unique P (DQ P) L' L hL' hML
  subst hLL
  have hS := sites_admissible P (DQ P) hLaw l
  have hFr : ∀ w' : List ℝ, M.CutWord P l (wordP w') → IsFrame L' (ofWord L' (startM P (DQ P) l) (wordP w')) :=
    fun w' h => (hFC _ _ h).1
  have hσ : (4 : ℝ) ≤ 4 * (Ntot : ℝ) := by
    have : (1 : ℝ) ≤ Ntot := by exact_mod_cast (show 1 ≤ Ntot by omega)
    linarith
  have hψ := admissible_cutoff_product c hε hε₂ hσ
  set ψ : ℝ → ℝ := fun y => c.sc ε₂ 1 y * LE.th ε (4 * (Ntot : ℝ)) y with hψdef
  have hm0 : w.length + (w.length + 2) ≤ 2 * Ntot + 2 := by omega
  have hm0' : (w.length + 1) + (w.length + 1) ≤ 2 * Ntot + 2 := by omega
  have QL := fun e => QA_left (Y := Y) hTTp hML hLaw hS hFr hcw hD hA hm0 hψ e
  have QR := fun b e => QA_right (Y := Y) hTTp hML hLaw hS hFr hcw hD hA hm0' hψ b e

  have hLHS : (∫ ω, LE.pr (baseQ P) (fun _ _ => 1)
      (gstL P l L' w Y (fun ω k => (dwW P l (Y :: w) ω k : ℂ) * gL P l L' w Y (Xw P l L' (ju P j) w) ω k))
      (LE.mulF (baseQ P) ψ (Xw P l L' (ju P j) w)) ω ∂(mu0 P.r P.TT)) =
      ∑ e, ipA P (actA P (zv P l L' w Y e) j) (actA P (vv P l L' w ψ e) j) := by
    refine pair_sum j _ _ _ _ (fun ω e π => ?_) (fun ω e π => ?_) (fun e π => swap_int ((QL e).1 π))
    · show ((1 : ℝ) : ℂ) * _ = _
      rw [Complex.ofReal_one, one_mul, F_gst hTTp hML hLaw hS hFr hcw, MAx3.G.ixOf_iotaOf]
    · rw [F_mulF hTTp hML hLaw hS hFr hcw hψ.1, MAx3.G.ixOf_iotaOf]

  have hRHS : (∫ ω, LE.pr (baseQ P) (dwW P l (Y :: w)) (gL P l L' w Y (Xw P l L' (ju P j) w))
      (gL P l L' w Y (LE.mulF (baseQ P) ψ (Xw P l L' (ju P j) w))) ω ∂(mu0 P.r P.TT)) =
      ∑ b, ∑ e, ipA P (actA P (uv P l L' w Y b e) j) (actA P (yv' P l L' w Y ψ b e) j) := by
    have hF : ∀ b ω e π, (fun ω i => (dwW P l (Y :: w) ω (b, i) : ℂ) * gL P l L' w Y (Xw P l L' (ju P j) w) ω (b, i))
        ω (iotaOf P w.length e π) = evQ P (actA P (uv P l L' w Y b e) j π) ω := fun b ω e π => by
      show _ * _ = _
      rw [F_dgX hTTp hML hLaw hS hFr hcw, MAx3.G.ixOf_iotaOf]
    have hG : ∀ b ω e π, (fun ω i => gL P l L' w Y (LE.mulF (baseQ P) ψ (Xw P l L' (ju P j) w)) ω (b, i))
        ω (iotaOf P w.length e π) = evQ P (actA P (yv' P l L' w Y ψ b e) j π) ω := fun b ω e π => by
      show gL P l L' w Y _ ω (b, _) = _
      rw [F_gmulF hTTp hML hLaw hS hFr hcw hψ.1, MAx3.G.ixOf_iotaOf]
    have hpt : ∀ ω : Qp P.r P.TT, LE.pr (baseQ P) (dwW P l (Y :: w)) (gL P l L' w Y (Xw P l L' (ju P j) w))
        (gL P l L' w Y (LE.mulF (baseQ P) ψ (Xw P l L' (ju P j) w))) ω =
        ∑ b : Bool, ∑ i : Iota P w.length, (fun ω i => (dwW P l (Y :: w) ω (b, i) : ℂ) *
          gL P l L' w Y (Xw P l L' (ju P j) w) ω (b, i)) ω i *
          conj ((fun ω i => gL P l L' w Y (LE.mulF (baseQ P) ψ (Xw P l L' (ju P j) w)) ω (b, i)) ω i) := by
      intro ω
      unfold LE.pr
      exact Fintype.sum_prod_type _
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
    rw [integral_finset_sum _ fun b _ => pair_int j _ _ _ _ (hF b) (hG b) (fun e π => swap_int ((QR b e).1 π))]
    exact Finset.sum_congr rfl fun b _ => pair_sum j _ _ _ _ (hF b) (hG b) (fun e π => swap_int ((QR b e).1 π))
  show (∫ ω, LE.pr (baseQ P) (fun _ _ => 1)
      (gstL P l L' w Y (fun ω k => (dwW P l (Y :: w) ω k : ℂ) * gL P l L' w Y (Xw P l L' (ju P j) w) ω k))
      (LE.mulF (baseQ P) ψ (Xw P l L' (ju P j) w)) ω ∂(mu0 P.r P.TT)) =
    ∫ ω, LE.pr (baseQ P) (dwW P l (Y :: w)) (gL P l L' w Y (Xw P l L' (ju P j) w))
      (gL P l L' w Y (LE.mulF (baseQ P) ψ (Xw P l L' (ju P j) w))) ω ∂(mu0 P.r P.TT)
  rw [hLHS, hRHS]
  have eL : ∀ e, ipA P (actA P (zv P l L' w Y e) j) (actA P (vv P l L' w ψ e) j) =
      conj (ipA P (actA P (star (zv P l L' w Y e) * vv P l L' w ψ e) j) j) := fun e => by
    rw [Formalism.FourierDecayAlt.P.MAx3.AB.ipA_conj, (QL e).2.2]
  have eR : ∀ b e, ipA P (actA P (uv P l L' w Y b e) j) (actA P (yv' P l L' w Y ψ b e) j) =
      conj (ipA P (actA P (star (uv P l L' w Y b e) * yv' P l L' w Y ψ b e) j) j) := fun b e => by
    rw [Formalism.FourierDecayAlt.P.MAx3.AB.ipA_conj, (QR b e).2.2]
  simp only [eL, eR, ← map_sum]
  congr 1
  rw [ipA_sum_j Finset.univ _ j (fun e _ => (QL e).2.1)]
  have inner : ∀ b, ∑ e, ipA P (actA P (star (uv P l L' w Y b e) * yv' P l L' w Y ψ b e) j) j =
      ipA P (actA P (∑ e, star (uv P l L' w Y b e) * yv' P l L' w Y ψ b e) j) j :=
    fun b => ipA_sum_j Finset.univ _ j (fun e _ => (QR b e).2.1)
  simp only [inner]
  rw [ipA_sum_j Finset.univ _ j (fun b _ => int_sum_j Finset.univ _ j (fun e _ => (QR b e).2.1)), ring_id]
end Formalism.FourierDecayAlt.P
