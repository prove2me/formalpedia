-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.Z.T_memZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:19:47.356177+00:00
-- url     : https://prove2.me/submissions/cc9508ce-786e-41e8-a9ab-7503128592b8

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
import Theorems.hex_48.hex_44.Thm_Formalism_FourierDecayAlt_P_MAx3_PG_d_g_sum
import Theorems.hex_83.hex_df.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_gRw_NF
import Theorems.hex_f0.hex_9b.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_normal_form_two_le_degree
import Theorems.hex_e1.hex_ee.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_admissible_cutoff
import Theorems.hex_61.hex_4f.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_sandwich_span
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.Z
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr MeasureTheory Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.AD
open Formalism.FourierDecayAlt.P.MAx3.L
open ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.MAx3.Z
theorem _root_.solution {P : M.Par} {l : ℕ} {L : LevelData (A P (DQ P)) P.r} {j : M.Ty P → SmQ P.r P.TT}
    {lam : Fin (P.k + 2 * P.r + 1) → ℝ} {α β Lb : ℝ} {c : LE.Cut} {Ntot : ℕ} (hH : Hyps P l L j lam α β Lb Ntot)
    {N : ℕ} (Y : Fin N → ℝ) (hN : N ≤ Ntot) (hB : (sysQ P l L j lam α β Lb c Ntot).OnBoxes (List.ofFn Y))
    {ε : ℝ} (hε : 0 < ε) :
    Ph P (PG.chi c ε) * (∑ e, ∑ e', star (gRing P l L Y e) * dRing P l L Y e e' * gRing P l L Y e') *
      Ph P (PG.chi c ε) ∈ Z P L ((List.ofFn Y).length + (List.ofFn Y).length) := by
  obtain ⟨⟨hOK, hl1, hlk, hML, hu, hu', hαβ, hcut⟩, hD, hA, hE, hN1, -⟩ := id hH
  have hTTp : 0 < P.TT := mul_pos hOK.T_pos hOK.T'_pos
  have hLaw := analytic_laws P.r P.TT hTTp.le
  have hcw : M.CutWord P l (wordP (List.ofFn Y)) := MAx3.F.cutWord_of hH c (List.ofFn Y) hB (by simpa using hN)
  obtain ⟨L', hL', -, -, hFC⟩ := model_frame_analytic P hOK l hl1 hlk
  have hLL := MAx3.F.level_unique P (DQ P) L' L hL' hML
  subst hLL
  have hFCw := hFC (Fin (List.ofFn Y).length) (wordP (List.ofFn Y)) hcw
  have hS := sites_admissible P (DQ P) hLaw l
  have hFr : ∀ w' : List ℝ, M.CutWord P l (wordP w') → IsFrame L' (ofWord L' (startM P (DQ P) l) (wordP w')) :=
    fun w' h => (hFC _ _ h).1
  set cs0 : Ix (Fin (List.ofFn Y).length) → M.Ty P → ℂ := fun e π => cs (M.x0 P l π) (M.qC P) (wordP (List.ofFn Y)) e
    with hcs0
  have hd : dRing P l L' Y = (wt L' : SlopeTestRemainingChoices (Fin (List.ofFn Y).length) (A P (DQ P))) ^ (List.ofFn Y).length *
      Matrix.diagonal (fun e => kap P (DQ P) (cs0 e)) := by
    unfold dRing frW
    rw [hFCw.2.2.1]
  have hT : (∑ e, ∑ e', star (gRing P l L' Y e) * dRing P l L' Y e e' * gRing P l L' Y e') =
      ∑ e, star (gRing P l L' Y e) * ((L'.ζ * L'.ζb * L'.GGi) ^ (List.ofFn Y).length * kap P (DQ P) (cs0 e) *
        gRing P l L' Y e) := by
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← PG.d_g_sum hTTp hML hLaw, Finset.mul_sum, hd]
    exact Finset.sum_congr rfl fun e' _ => by rw [mul_assoc]
  have hg : ∀ e, gRing P l L' Y e ∈ NFD L' (List.ofFn Y).length := fun e =>
    normal_form_two_le_degree hML hLaw _ (gRw_NF hML hLaw hS hFr (List.ofFn Y) hcw e)
  rw [hT, Finset.mul_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun e _ => ?_
  rw [← mul_assoc]
  exact sandwich_span hTTp hML hLaw (admissible_cutoff c hε) _ (cs0 e) (hg e) (hg e)
end Formalism.FourierDecayAlt.P.MAx3.Z
