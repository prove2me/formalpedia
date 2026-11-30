-- Prove2me | solution 1 for Formalism.MainNotions.InterlacingSignCuts.stWaveLetters_of_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:48:07.413182+00:00
-- url     : https://prove2.me/submissions/cb4e732d-d67a-4095-b0d9-17dbe1f43c4b

import Definitions.hex_46.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialChainStatements
import Definitions.hex_26.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEstimateTheorem
import Definitions.hex_e1.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_HereditaryPositivity
import Definitions.hex_93.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialLemmaE
import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_60.hex_b2.Def_Formalism_YangianSpanCharacter_YangianRelationFirst
import Definitions.hex_6e.hex_32.Def_Formalism_FormalDegreeBessel_FinalWR
import Definitions.hex_18.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BoxOne
import Definitions.hex_5b.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualVolumePowerIdentity
import Definitions.hex_a7.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChebyshevExtremalPolynomials
import Definitions.hex_f3.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FacSuccOfNotMem
import Definitions.hex_cf.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdditiveCharacterPsi
import Definitions.hex_6e.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AffineChangeOfVariables
import Definitions.hex_4a.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerBlockPoint
import Definitions.hex_d3.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousInvUpper
import Definitions.hex_a5.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralConvergesAbs
import Definitions.hex_dc.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Markov
import Definitions.hex_50.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneLevelInequality
import Definitions.hex_4d.hex_e4.Def_Formalism_LatticeTheta_ThetaShiftInversion
import Mathlib
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_79.hex_ca.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalDataRealPlace
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_c7.hex_4e.Def_Formalism_LatticeRigidity_RecursionUnrestrictedFalse
import Definitions.hex_bd.hex_7a.Def_Formalism_HermitianCurvature_StatementTA
import Definitions.hex_f5.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OscillatoryIntegralBounds
import Theorems.hex_2b.hex_4f.Thm_Formalism_MainNotions_InterlacingSignCuts_Umat_inv
import Theorems.hex_f6.hex_3a.Thm_Formalism_MainNotions_InterlacingSignCuts_pOp_fs
import Theorems.hex_1e.hex_c1.Thm_Formalism_MainNotions_InterlacingSignCuts_pbOp_fs
import Theorems.hex_6e.hex_d1.Thm_Formalism_YangianSpanCharacter_Final_T_UJU


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ContDiff
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.InterlacingSignCuts
open Formalism.QuantumDeterminants Formalism.YangianSpanCharacter.T
variable {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
open Formalism.QuantumDeterminants.WirtingerDerivatives
variable {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.MainNotions.InterlacingSignCuts
theorem _root_.solution : Formalism.MainNotions.S.UnitaryLevelOperators.stWaveLetters := by
  refine ⟨fun m E _ _ l s Y f hf a b => ⟨?_, ?_⟩, fun s => ?_⟩
  · funext x
    rw [Umat_inv]
    have h00 : opMatMul (Tmat (E := E) l Y) (Formalism.MainNotions.S.UnitaryLevelOperators.scalMat (Formalism.MainNotions.S.UnitaryLevelOperators.fsFun s l) !![1, 0; s, 1]) 0 0 f x =
        Formalism.MainNotions.S.UnitaryLevelOperators.mulAfter (Formalism.MainNotions.S.UnitaryLevelOperators.fsFun s l) (Tmat l Y) 0 0 f x := by
      show (∑ c : Fin 2, Tmat (E := E) l Y 0 c (Formalism.MainNotions.S.UnitaryLevelOperators.scalMat (Formalism.MainNotions.S.UnitaryLevelOperators.fsFun s l) !![1, 0; s, 1] c 0 f)) x = _
      rw [Fin.sum_univ_two]
      show Y • (((1 : ℂ) * Formalism.MainNotions.S.UnitaryLevelOperators.fsFun s l x) • f x) + pOp l (fun y => ((1 : ℂ) * Formalism.MainNotions.S.UnitaryLevelOperators.fsFun s l y) • f y) x +
        -(x l • ((s * Formalism.MainNotions.S.UnitaryLevelOperators.fsFun s l x) • f x)) = Formalism.MainNotions.S.UnitaryLevelOperators.fsFun s l x • (Y • f x + pOp l f x)
      rw [pOp_fs s 1 l hf x]; module
    have h01 : opMatMul (Tmat (E := E) l Y) (Formalism.MainNotions.S.UnitaryLevelOperators.scalMat (Formalism.MainNotions.S.UnitaryLevelOperators.fsFun s l) !![1, 0; s, 1]) 0 1 f x =
        Formalism.MainNotions.S.UnitaryLevelOperators.mulAfter (Formalism.MainNotions.S.UnitaryLevelOperators.fsFun s l) (Tmat l Y) 0 1 f x := by
      show (∑ c : Fin 2, Tmat (E := E) l Y 0 c (Formalism.MainNotions.S.UnitaryLevelOperators.scalMat (Formalism.MainNotions.S.UnitaryLevelOperators.fsFun s l) !![1, 0; s, 1] c 1 f)) x = _
      rw [Fin.sum_univ_two]
      show Y • (((0 : ℂ) * Formalism.MainNotions.S.UnitaryLevelOperators.fsFun s l x) • f x) + pOp l (fun y => ((0 : ℂ) * Formalism.MainNotions.S.UnitaryLevelOperators.fsFun s l y) • f y) x +
        -(x l • (((1 : ℂ) * Formalism.MainNotions.S.UnitaryLevelOperators.fsFun s l x) • f x)) = Formalism.MainNotions.S.UnitaryLevelOperators.fsFun s l x • (-(x l • f x))
      rw [pOp_fs s 0 l hf x]; module
    have h10 : opMatMul (Tmat (E := E) l Y) (Formalism.MainNotions.S.UnitaryLevelOperators.scalMat (Formalism.MainNotions.S.UnitaryLevelOperators.fsFun s l) !![1, 0; s, 1]) 1 0 f x =
        Formalism.MainNotions.S.UnitaryLevelOperators.mulAfter (Formalism.MainNotions.S.UnitaryLevelOperators.fsFun s l) (Tmat l Y) 1 0 f x := by
      show (∑ c : Fin 2, Tmat (E := E) l Y 1 c (Formalism.MainNotions.S.UnitaryLevelOperators.scalMat (Formalism.MainNotions.S.UnitaryLevelOperators.fsFun s l) !![1, 0; s, 1] c 0 f)) x = _
      rw [Fin.sum_univ_two]
      show (x l)⁻¹ • (((1 : ℂ) * Formalism.MainNotions.S.UnitaryLevelOperators.fsFun s l x) • f x) + 0 = Formalism.MainNotions.S.UnitaryLevelOperators.fsFun s l x • ((x l)⁻¹ • f x)
      module
    have h11 : opMatMul (Tmat (E := E) l Y) (Formalism.MainNotions.S.UnitaryLevelOperators.scalMat (Formalism.MainNotions.S.UnitaryLevelOperators.fsFun s l) !![1, 0; s, 1]) 1 1 f x =
        Formalism.MainNotions.S.UnitaryLevelOperators.mulAfter (Formalism.MainNotions.S.UnitaryLevelOperators.fsFun s l) (Tmat l Y) 1 1 f x := by
      show (∑ c : Fin 2, Tmat (E := E) l Y 1 c (Formalism.MainNotions.S.UnitaryLevelOperators.scalMat (Formalism.MainNotions.S.UnitaryLevelOperators.fsFun s l) !![1, 0; s, 1] c 1 f)) x = _
      rw [Fin.sum_univ_two]
      show (x l)⁻¹ • (((0 : ℂ) * Formalism.MainNotions.S.UnitaryLevelOperators.fsFun s l x) • f x) + 0 = Formalism.MainNotions.S.UnitaryLevelOperators.fsFun s l x • (0 : E)
      module
    fin_cases a <;> fin_cases b
    · exact h00
    · exact h01
    · exact h10
    · exact h11
  · funext x
    rw [Umat_inv]
    have h00 : opMatMul (TmatV (E := E) l Y) (Formalism.MainNotions.S.UnitaryLevelOperators.scalMat (Formalism.MainNotions.S.UnitaryLevelOperators.fsFun s l) !![1, 0; star s, 1]) 0 0 f x =
        Formalism.MainNotions.S.UnitaryLevelOperators.mulAfter (Formalism.MainNotions.S.UnitaryLevelOperators.fsFun s l) (TmatV l Y) 0 0 f x := by
      show (∑ c : Fin 2, TmatV (E := E) l Y 0 c (Formalism.MainNotions.S.UnitaryLevelOperators.scalMat (Formalism.MainNotions.S.UnitaryLevelOperators.fsFun s l) !![1, 0; star s, 1] c 0 f)) x = _
      rw [Fin.sum_univ_two]
      show Y • (((1 : ℂ) * Formalism.MainNotions.S.UnitaryLevelOperators.fsFun s l x) • f x) - pbOp l (fun y => ((1 : ℂ) * Formalism.MainNotions.S.UnitaryLevelOperators.fsFun s l y) • f y) x +
        -(star (x l) • ((star s * Formalism.MainNotions.S.UnitaryLevelOperators.fsFun s l x) • f x)) = Formalism.MainNotions.S.UnitaryLevelOperators.fsFun s l x • (Y • f x - pbOp l f x)
      rw [pbOp_fs s 1 l hf x]; module
    have h01 : opMatMul (TmatV (E := E) l Y) (Formalism.MainNotions.S.UnitaryLevelOperators.scalMat (Formalism.MainNotions.S.UnitaryLevelOperators.fsFun s l) !![1, 0; star s, 1]) 0 1 f x =
        Formalism.MainNotions.S.UnitaryLevelOperators.mulAfter (Formalism.MainNotions.S.UnitaryLevelOperators.fsFun s l) (TmatV l Y) 0 1 f x := by
      show (∑ c : Fin 2, TmatV (E := E) l Y 0 c (Formalism.MainNotions.S.UnitaryLevelOperators.scalMat (Formalism.MainNotions.S.UnitaryLevelOperators.fsFun s l) !![1, 0; star s, 1] c 1 f)) x = _
      rw [Fin.sum_univ_two]
      show Y • (((0 : ℂ) * Formalism.MainNotions.S.UnitaryLevelOperators.fsFun s l x) • f x) - pbOp l (fun y => ((0 : ℂ) * Formalism.MainNotions.S.UnitaryLevelOperators.fsFun s l y) • f y) x +
        -(star (x l) • (((1 : ℂ) * Formalism.MainNotions.S.UnitaryLevelOperators.fsFun s l x) • f x)) = Formalism.MainNotions.S.UnitaryLevelOperators.fsFun s l x • (-(star (x l) • f x))
      rw [pbOp_fs s 0 l hf x]; module
    have h10 : opMatMul (TmatV (E := E) l Y) (Formalism.MainNotions.S.UnitaryLevelOperators.scalMat (Formalism.MainNotions.S.UnitaryLevelOperators.fsFun s l) !![1, 0; star s, 1]) 1 0 f x =
        Formalism.MainNotions.S.UnitaryLevelOperators.mulAfter (Formalism.MainNotions.S.UnitaryLevelOperators.fsFun s l) (TmatV l Y) 1 0 f x := by
      show (∑ c : Fin 2, TmatV (E := E) l Y 1 c (Formalism.MainNotions.S.UnitaryLevelOperators.scalMat (Formalism.MainNotions.S.UnitaryLevelOperators.fsFun s l) !![1, 0; star s, 1] c 0 f)) x = _
      rw [Fin.sum_univ_two]
      show (star (x l))⁻¹ • (((1 : ℂ) * Formalism.MainNotions.S.UnitaryLevelOperators.fsFun s l x) • f x) + 0 = Formalism.MainNotions.S.UnitaryLevelOperators.fsFun s l x • ((star (x l))⁻¹ • f x)
      module
    have h11 : opMatMul (TmatV (E := E) l Y) (Formalism.MainNotions.S.UnitaryLevelOperators.scalMat (Formalism.MainNotions.S.UnitaryLevelOperators.fsFun s l) !![1, 0; star s, 1]) 1 1 f x =
        Formalism.MainNotions.S.UnitaryLevelOperators.mulAfter (Formalism.MainNotions.S.UnitaryLevelOperators.fsFun s l) (TmatV l Y) 1 1 f x := by
      show (∑ c : Fin 2, TmatV (E := E) l Y 1 c (Formalism.MainNotions.S.UnitaryLevelOperators.scalMat (Formalism.MainNotions.S.UnitaryLevelOperators.fsFun s l) !![1, 0; star s, 1] c 1 f)) x = _
      rw [Fin.sum_univ_two]
      show (star (x l))⁻¹ • (((0 : ℂ) * Formalism.MainNotions.S.UnitaryLevelOperators.fsFun s l x) • f x) + 0 = Formalism.MainNotions.S.UnitaryLevelOperators.fsFun s l x • (0 : E)
      module
    fin_cases a <;> fin_cases b
    · exact h00
    · exact h01
    · exact h10
    · exact h11
  · exact Formalism.YangianSpanCharacter.Final.T_UJU ℂ ℂ s
end Formalism.MainNotions.InterlacingSignCuts
