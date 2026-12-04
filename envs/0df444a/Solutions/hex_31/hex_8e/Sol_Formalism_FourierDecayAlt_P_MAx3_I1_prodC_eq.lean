-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.I1.prodC_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T13:24:15.54524+00:00
-- url     : https://prove2.me/submissions/d806ca18-c044-4d73-a358-4e987dd2496d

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
import Theorems.hex_e5.hex_48.Thm_Formalism_FourierDecayAlt_P_MAx3_F_plusWord_length
import Theorems.hex_b6.hex_a5.Thm_Formalism_FourierDecayAlt_P_MAx3_F_sandwich
import Theorems.hex_8f.hex_d6.Thm_Formalism_FourierDecayAlt_P_MAx3_F_cutWord_of
import Theorems.hex_f5.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx3_F_good_of_cut
import Theorems.hex_b9.hex_c6.Thm_Formalism_FourierDecayAlt_P_MAx3_F_prod_eq
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_bc.hex_01.Thm_Formalism_FourierDecayAlt_P_analytic_laws
import Theorems.hex_33.hex_da.Thm_Formalism_FourierDecayAlt_P_model_frame_analytic
import Theorems.hex_8e.hex_10.Thm_Formalism_FourierDecayAlt_P_model_words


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.I1
open Finset Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd MeasureTheory ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.MAx3.I1
theorem _root_.solution {P : M.Par} {l : ℕ} {L : LevelData (A P (DQ P)) P.r} {j : M.Ty P → SmQ P.r P.TT}
    {lam : Fin (P.k + 2 * P.r + 1) → ℝ} {α β Lb : ℝ} {c : LE.Cut} {Ntot : ℕ} (hH : Hyps P l L j lam α β Lb Ntot)
    {N : ℕ} (Y : Fin N → ℝ) (hN : N ≤ Ntot) (hB : (sysQ P l L j lam α β Lb c Ntot).OnBoxes (List.ofFn Y)) :
    prodC P l Y = ∑ e, ∑ e', star (gRing P l L Y e) * dRing P l L Y e e' * gRing P l L Y e' := by
  obtain ⟨⟨hOK, hl1, hlk, hML, hu, hu', hαβ, hcut⟩, _⟩ := id hH
  have hTT : 0 ≤ P.TT := (mul_pos hOK.T_pos hOK.T'_pos).le
  have hcw := F.cutWord_of hH c (List.ofFn Y) hB (by simpa using hN)
  obtain ⟨L', hL', -, -, hFC⟩ := model_frame_analytic P hOK l hl1 hlk
  have hLL := F.level_unique P (DQ P) L' L hL' hML
  subst hLL
  have hFr := (hFC (Fin (List.ofFn Y).length) (wordP (List.ofFn Y)) hcw).2.1
  have hMW := (model_words P hOK (DQ P) (analytic_laws P.r P.TT hTT) l (Fin (List.ofFn Y).length)
    (wordP (List.ofFn Y)) (F.good_of_cut _ hcw)).1
  rw [F.prod_eq] at hMW
  rw [hFr, F.plusWord_length] at hMW
  have hp : prodC P l Y = ((LE.plus (List.ofFn Y)).reverse.map fun x =>
      C0 (startM P (DQ P) l).QQ (sites P (DQ P)) ((x.2 : ℝ) : ℂ)).prod := by
    simp [prodC, LE.plus, List.map_reverse, List.map_ofFn, Function.comp_def]
  rw [hp, ← hMW, F.sandwich]
  rfl
end Formalism.FourierDecayAlt.P.MAx3.I1
