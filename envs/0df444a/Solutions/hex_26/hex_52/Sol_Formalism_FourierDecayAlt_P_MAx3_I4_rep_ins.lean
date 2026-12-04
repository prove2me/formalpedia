-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.I4.rep_ins
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T12:10:26.300667+00:00
-- url     : https://prove2.me/submissions/e898aa43-cbb6-4502-a1ae-8cffe2fa3601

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
import Theorems.hex_6a.hex_de.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_eU_B
import Theorems.hex_52.hex_83.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_rep_add
import Theorems.hex_76.hex_af.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_rep_lmul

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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.I4
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx1.An
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r} {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.MAx3.I4
theorem _root_.solution {G : Set ℂ} (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT) (a : S)
    (E : ℂ → Matrix (Fin 2) (Fin 2) (SlopeTestRemainingChoices S (A P (DQ P)))) (hE : ∀ i j, Rep L G (fun Y => E Y i j)) :
    Rep L G (fun Y => ins a (E Y)) := by
  unfold ins
  have h2 : ∀ i : Fin 2, Rep L G (fun Y => ∑ j, eU a i j * E Y i j) := fun i => by
    have e : (fun Y => ∑ j, eU a i j * E Y i j) = fun Y => eU a i 0 * E Y i 0 + eU a i 1 * E Y i 1 :=
      funext fun Y => Fin.sum_univ_two (fun j => eU a i j * E Y i j)
    rw [e]
    exact rep_add (rep_lmul _ (eU_B hL hLaw a i 0) (hE i 0)) (rep_lmul _ (eU_B hL hLaw a i 1) (hE i 1))
  have e : (fun Y => ∑ i, ∑ j, eU a i j * E Y i j) = fun Y => (∑ j, eU a 0 j * E Y 0 j) + ∑ j, eU a 1 j * E Y 1 j :=
    funext fun Y => Fin.sum_univ_two (fun i => ∑ j, eU a i j * E Y i j)
  rw [e]
  exact rep_add (h2 0) (h2 1)
end Formalism.FourierDecayAlt.P.MAx3.I4
