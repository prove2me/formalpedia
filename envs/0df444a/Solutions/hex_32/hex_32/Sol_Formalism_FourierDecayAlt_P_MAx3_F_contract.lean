-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.F.contract
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T12:11:12.14387+00:00
-- url     : https://prove2.me/submissions/23057171-59f4-4c84-b9a6-2ad17616eab7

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
import Theorems.hex_f6.hex_3b.Thm_Formalism_FourierDecayAlt_P_MAx3_F_star_io
import Theorems.hex_89.hex_4f.Thm_Formalism_FourierDecayAlt_P_MAx3_F_contractR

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
variable {A : Type} [Ring A] [StarRing A] {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.MAx3.F
theorem _root_.solution (Λ Q : M2 (SlopeTestRemainingChoices S A)) (vv : Fin 2 → A) (hQ1 : Q 0 1 = 0) (hQ2 : Q 1 0 = 0) :
    ∑ b, star ((Λ *ᵥ fun c => (io (vv c) : SlopeTestRemainingChoices S A)) b) * Q b b * (Λ *ᵥ fun c => (io (vv c) : SlopeTestRemainingChoices S A)) b =
      ∑ c, ∑ c', io (star (vv c)) * (Λᴴ * Q * Λ) c c' * io (vv c') := by
  have hQ : ∀ b b', b ≠ b' → Q b b' = 0 := by
    intro b b' h; fin_cases b <;> fin_cases b' <;> simp_all
  have hE : ∀ c c', (Λᴴ * Q * Λ) c c' = ∑ b, star (Λ b c) * Q b b * Λ b c' := by
    intro c c'
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single b (fun b'' _ hb => by rw [hQ b'' b hb, mul_zero]) (by simp),
      Matrix.conjTranspose_apply]
  have hS : ∀ b, star ((Λ *ᵥ fun c => (io (vv c) : SlopeTestRemainingChoices S A)) b) = ∑ c, io (star (vv c)) * star (Λ b c) := by
    intro b
    simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, star_io]
  simp only [hS, hE]
  exact contractR (fun b c => Λ b c) (fun b c => star (Λ b c)) (fun b => Q b b) (fun c => io (star (vv c)))
    (fun c => io (vv c))
end Formalism.FourierDecayAlt.P.MAx3.F
