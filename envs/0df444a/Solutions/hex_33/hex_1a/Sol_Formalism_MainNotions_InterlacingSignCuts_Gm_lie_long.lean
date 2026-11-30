-- Prove2me | solution 1 for Formalism.MainNotions.InterlacingSignCuts.Gm.lie_long
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:37:58.807165+00:00
-- url     : https://prove2.me/submissions/fae9858b-6c12-4022-9513-4f4dd0cb9822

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
import Theorems.hex_16.hex_aa.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_stabU_long
import Theorems.hex_84.hex_43.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_SUk_strictUpper
import Theorems.hex_bd.hex_99.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_upperUni_exp
import Theorems.hex_63.hex_00.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_entry_zero_of_const
import Theorems.hex_bc.hex_6a.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_strictUpper_smul
import Theorems.hex_f4.hex_2e.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_strictUpper_coordU
import Theorems.hex_20.hex_cb.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_emb_eL
import Theorems.hex_d0.hex_a2.Thm_Formalism_FourierDecayAlt_P_G7_strictUpper_smul
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.InterlacingSignCuts Formalism.MainNotions.InterlacingSignCuts.Gm
open Formalism.MainNotions.S Formalism.MainNotions.S.UnitaryLevelOperators Formalism.FourierDecayAlt.G Formalism.FourierDecayAlt.P
namespace Formalism.MainNotions.InterlacingSignCuts.Gm
theorem _root_.solution (d : ℕ) (z : ℂ) (hz : z ≠ 0) : lieOf (stabU (gZW d z)) = Set.range (emb (eL d)) := by
  ext X
  constructor
  · intro hX
    have hs : IsStrictUpper X := by
      intro i j hij
      rcases hij.lt_or_eq with h | h
      · exact entry_zero_of_const X i j 0 fun t => ((hX t).1 i j).1 h
      · exact entry_zero_of_const X i j 1 fun t => ((hX t).1 i j).2 h.symm
    exact ⟨coordU X, by rw [emb_eL, strictUpper_coordU hs]⟩
  · rintro ⟨v, rfl⟩ t
    rw [emb_eL, strictUpper_smul]
    exact stabU_long z hz _ (upperUni_exp (SUk_strictUpper _))
end Formalism.MainNotions.InterlacingSignCuts.Gm
