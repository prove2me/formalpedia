-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.F.third_identity_frame_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T14:13:48.550401+00:00
-- url     : https://prove2.me/submissions/0b8d4506-3611-454d-90b2-b9a33fd67a4f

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
import Theorems.hex_13.hex_b2.Thm_Formalism_FourierDecayAlt_P_MAx3_F_cut_tail
import Theorems.hex_bd.hex_77.Thm_Formalism_FourierDecayAlt_P_MAx3_F_core3
import Theorems.hex_b7.hex_b8.Thm_Formalism_FourierDecayAlt_P_MAx3_F_core4
import Theorems.hex_28.hex_25.Thm_Formalism_FourierDecayAlt_P_MAx3_F_vecmul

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
set_option maxHeartbeats 1000000
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.F
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.MA Formalism.YangianSpanCharacter.T Matrix
noncomputable section
local notation "sn" => Fin.snoc (α := fun _ => Fin 2)
variable {P : M.Par} {l : ℕ} {L : LevelData (A P (DQ P)) P.r}
namespace Formalism.FourierDecayAlt.P.MAx3.F
theorem _root_.solution (hL : IsModelLevel P (DQ P) L) (hOK : P.OK)
    (hS : SitesOK (K := ℂ) (startM P (DQ P) l).QQ (sites P (DQ P)))
    (hFC : ∀ (S : Type) [Fintype S] [DecidableEq S] (w : List (Letter ℂ S)), M.CutWord P l w →
      FrameConcl P (DQ P) l L w)
    (Y : ℝ) (w : List ℝ) (hcw : M.CutWord P l (wordP (Y :: w))) (e : Ix (Fin w.length)) :
    ∑ e'', (Kop L (ofWord L (startM P (DQ P) l) (wordP w)) w.length ((Y : ℝ) : ℂ) *
        (ofWord L (startM P (DQ P) l) (wordP w)).F) e e'' * uw (sites P (DQ P)) (wordP w) e'' =
      (∑ e'', (wt L ^ w.length * (ofWord L (startM P (DQ P) l) (wordP w)).c * (ofWord L (startM P (DQ P) l) (wordP w)).F :
        SlopeTestRemainingChoices (Fin w.length) (A P (DQ P))) e e'' * uw (sites P (DQ P)) (wordP w) e'') *
        C0 (startM P (DQ P) l).QQ (sites P (DQ P)) ((Y : ℝ) : ℂ) := by
  have hFr := (hFC (Fin w.length) (wordP w) (cut_tail Y w hcw)).1
  have hKF : Kop L (ofWord L (startM P (DQ P) l) (wordP w)) w.length ((Y : ℝ) : ℂ) *
      (ofWord L (startM P (DQ P) l) (wordP w)).F =
      (wt L ^ w.length * (ofWord L (startM P (DQ P) l) (wordP w)).c * (ofWord L (startM P (DQ P) l) (wordP w)).F) *
        CwR L l Y w := by
    rw [core3 hL hFC Y w hcw, mul_assoc _ (ofWord L (startM P (DQ P) l) (wordP w)).Fi, hFr.Fi_F, mul_one]
  rw [hKF]
  exact vecmul _ _ _ _ (core4 hL hOK hS Y w hcw) e
end Formalism.FourierDecayAlt.P.MAx3.F
