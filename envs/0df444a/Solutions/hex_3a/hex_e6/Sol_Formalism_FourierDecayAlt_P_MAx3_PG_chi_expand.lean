-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.PG.chi_expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:45:25.502701+00:00
-- url     : https://prove2.me/submissions/cfdb269f-4dfd-48fb-a1b7-6a30f282b2f6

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
import Theorems.hex_69.hex_fa.Thm_Formalism_FourierDecayAlt_P_MAx3_PG_act_leibniz
import Theorems.hex_3c.hex_20.Thm_Formalism_FourierDecayAlt_P_MAx3_PG_polynomial_control_of_normal_form
import Theorems.hex_7e.hex_0d.Thm_Formalism_FourierDecayAlt_P_MAx3_PG_smoothLog_chi
import Theorems.hex_4f.hex_98.Thm_Formalism_FourierDecayAlt_P_MAx3_PG_chiJ_eq
import Theorems.hex_1c.hex_7f.Thm_Formalism_FourierDecayAlt_P_MAx3_PG_normal_form_two_jet
import Theorems.hex_cf.hex_04.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_evQ_mul
import Theorems.hex_2d.hex_a3.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_evQ_sum
import Theorems.hex_ca.hex_77.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_ev_Phi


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.PG
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.G
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r} (hTTp : 0 < P.TT) (hL : IsModelLevel P (DQ P) L)
  (hLaw : (DQ P).Laws P.TT)
include hTTp hL hLaw
namespace Formalism.FourierDecayAlt.P.MAx3.PG
theorem _root_.solution (j : M.Ty P → SmQ P.r P.TT) (c : LE.Cut) (ε : ℝ) {N : ℕ} {x : A P (DQ P)}
    (hx : x ∈ NormalFormTwo L (I4.SB L) N N) : ∃ (K : ℕ) (cc : ℕ → A P (DQ P)), (∀ k, cc k ∈ NormalFormTwo L (I4.SB L) N N) ∧
      ∀ π q, evQ P (actA P x (chiJ P j c ε) π) q =
        ∑ p ∈ Finset.range (K + 1), ((LE.ld p (chi c ε) (Gq P q) : ℝ) : ℂ) * evQ P (actA P (cc p) j π) q := by
  obtain ⟨K, cc, hcc, hconj⟩ := polynomial_control_of_normal_form hTTp.le hL hLaw hx
  refine ⟨K, cc, hcc, fun π q => ?_⟩
  rw [chiJ_eq, act_leibniz P x (normal_form_two_jet hL hLaw hx) K cc hconj j (chi c ε) (smoothLog_chi c ε) π,
    MAx2.Jet.evQ_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [MAx2.Jet.evQ_mul, MAx2.Jet.ev_Phi P (smoothLog_chi c ε)]
end Formalism.FourierDecayAlt.P.MAx3.PG
