-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.AB.QA_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:20:39.547362+00:00
-- url     : https://prove2.me/submissions/1eec4476-ba36-4073-afb2-0269954ab284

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
import Theorems.hex_89.hex_50.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_QA_R
import Theorems.hex_34.hex_44.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_rc1
import Theorems.hex_41.hex_8d.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_rc2
import Theorems.hex_76.hex_90.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_rc3
import Theorems.hex_25.hex_f5.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_xv_NFD
import Theorems.hex_23.hex_78.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_ee_BA
import Theorems.hex_2b.hex_5b.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_yv_NFD
import Theorems.hex_04.hex_a7.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_gb_apply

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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.AB
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr MeasureTheory
open Formalism.FourierDecayAlt.P.MAx3.Z Formalism.FourierDecayAlt.P.MAx3.AD
open ComplexConjugate
noncomputable section
variable {P : M.Par} {l : ℕ} {L : LevelData (A P (DQ P)) P.r} {w : List ℝ} {Y : ℝ} {j : M.Ty P → SmQ P.r P.TT}
variable (hTTp : 0 < P.TT) (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
  (hS : SitesOK (K := ℂ) (startM P (DQ P) l).QQ (sites P (DQ P)))
  (hFr : ∀ w : List ℝ, M.CutWord P l (wordP w) → IsFrame L (ofWord L (startM P (DQ P) l) (wordP w)))
  (hcw : M.CutWord P l (wordP w))
include hTTp hL hLaw hS hFr hcw
namespace Formalism.FourierDecayAlt.P.MAx3.AB
theorem _root_.solution {m0 : ℕ} (hD : JDecay P L j m0) (hA : JAdj P L j m0) (hm0 : (w.length + 1) + (w.length + 1) ≤ m0)
    {ψ : ℝ → ℝ} (hψ : admitted ψ) (b : Bool) (e : Ix (Fin w.length)) :
    QA L j (yv' P l L w Y ψ b e) (uv P l L w Y b e) := by
  refine QA_R hTTp hL hLaw hD hA hm0 ?_ _ (yv_NFD hTTp hL hLaw hS hFr hcw b e)
  unfold yv'
  rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun e' _ => ?_
  have hx := xv_NFD hTTp hL hLaw hS hFr hcw e'
  rw [gb_apply hTTp hL hLaw hS hFr hcw]
  cases b
  · simp only [Bool.false_eq_true, if_false]
    by_cases h : e = e'
    · rw [if_pos h]; exact rc1 hTTp hL hLaw hψ hx (Y : ℂ)
    · rw [if_neg h, zero_mul, mul_zero]; exact Submodule.zero_mem _
  · simp only [if_true]
    rw [add_mul, mul_add]
    refine Submodule.add_mem _ ?_ (rc3 hTTp hL hLaw hψ hx (Y : ℂ) (ee_BA hTTp hL hLaw hS hFr hcw e e'))
    by_cases h : e = e'
    · rw [if_pos h]; exact rc2 hTTp hL hLaw hψ hx (Y : ℂ)
    · rw [if_neg h, zero_mul, mul_zero]; exact Submodule.zero_mem _
end Formalism.FourierDecayAlt.P.MAx3.AB
