-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.F.embM_eU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:58:53.455309+00:00
-- url     : https://prove2.me/submissions/08916427-be50-40c1-b847-54bf665d9e2c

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
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.F
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd
variable {A : Type} [Ring A] {N : ℕ}
namespace Formalism.FourierDecayAlt.P.MAx3.F
theorem _root_.solution (a : Fin N) (i j : Fin 2) : embM (eU a i j : SlopeTestRemainingChoices (Fin N) A) = eU a.castSucc i j := by
  ext E E'
  simp only [embM_apply, eU, Matrix.of_apply]
  have key : (E a.castSucc = i ∧ E' a.castSucc = j ∧ ∀ b, b ≠ a.castSucc → E b = E' b) ↔
      (E (Fin.last N) = E' (Fin.last N) ∧ (Fin.init E a = i ∧ Fin.init E' a = j ∧ ∀ b, b ≠ a → Fin.init E b = Fin.init E' b)) := by
    simp only [Fin.init]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h3 _ (Fin.castSucc_lt_last a).ne', h1, h2, fun b hb => h3 _ ?_⟩
      exact fun e => hb (Fin.castSucc_injective _ e)
    · rintro ⟨h0, h1, h2, h3⟩
      refine ⟨h1, h2, fun b hb => ?_⟩
      induction b using Fin.lastCases with
      | last => exact h0
      | cast b => exact h3 b (fun e => hb (by rw [e]))
  by_cases h : E a.castSucc = i ∧ E' a.castSucc = j ∧ ∀ b, b ≠ a.castSucc → E b = E' b
  · rw [if_pos h]
    obtain ⟨h0, h1⟩ := key.1 h
    rw [if_pos h0, if_pos h1]
  · rw [if_neg h]
    by_cases h0 : E (Fin.last N) = E' (Fin.last N)
    · rw [if_pos h0, if_neg (fun h1 => h (key.2 ⟨h0, h1⟩))]
    · rw [if_neg h0]
end Formalism.FourierDecayAlt.P.MAx3.F
