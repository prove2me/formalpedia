-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.R.Nrm_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:57:48.026856+00:00
-- url     : https://prove2.me/submissions/903f736a-c333-45dd-96cb-489c1a9bd663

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

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Finset
noncomputable section
namespace Formalism.FourierDecayAlt.P.MAx3.R
theorem _root_.solution (P : M.Par) (π : M.Ty P) (l : ℕ) (hl : l ∈ Icc 1 (P.k - 1)) :
    M.Nrm P l π = P.T * P.T' *
      resA (Icc 1 P.k) (Icc 1 (P.k - 1)) (fun i => -(1 / 2) - P.u i) (fun j => -M.rho P π j - 1) l *
      ratF (Icc 1 P.k) (Icc 1 (P.k - 1)) (fun i => -(1 / 2) - P.u' i) (fun j => -M.rho P π j)
        (-M.rho P π l - 1) := by
  unfold M.Nrm resA ratF I.qpoly
  simp only []
  rw [← mul_prod_erase (Icc 1 (P.k - 1)) (fun j => -M.rho P π l - 1 - -M.rho P π j) hl]
  have e1 : ∏ m ∈ (Icc 1 (P.k - 1)).erase l, ((-M.rho P π l - 1) - (-M.rho P π m - 1)) =
      ∏ m ∈ (Icc 1 (P.k - 1)).erase l, (M.rho P π m - M.rho P π l) :=
    prod_congr rfl fun m _ => by ring
  have e2 : ∏ m ∈ (Icc 1 (P.k - 1)).erase l, ((-M.rho P π l - 1) - -M.rho P π m) =
      ∏ m ∈ (Icc 1 (P.k - 1)).erase l, (M.rho P π m - M.rho P π l - 1) :=
    prod_congr rfl fun m _ => by ring
  have e3 : ∏ i ∈ Icc 1 P.k, ((-M.rho P π l - 1 + 1 / 2 + P.u i) * (-M.rho P π l - 1 + 1 / 2 + P.u' i)) =
      (∏ i ∈ Icc 1 P.k, ((-M.rho P π l - 1) - (-(1 / 2) - P.u i))) *
        ∏ i ∈ Icc 1 P.k, ((-M.rho P π l - 1) - (-(1 / 2) - P.u' i)) := by
    rw [← prod_mul_distrib]; exact prod_congr rfl fun i _ => by ring
  rw [e1, e2, e3, show (-M.rho P π l - 1) - -M.rho P π l = -1 by ring]
  ring
end Formalism.FourierDecayAlt.P.MAx3.R
