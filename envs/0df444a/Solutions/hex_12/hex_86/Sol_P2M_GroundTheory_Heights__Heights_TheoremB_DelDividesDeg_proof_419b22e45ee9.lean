-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_DelDividesDeg_proof_419b22e45ee9
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:48:58.277276+00:00
-- url     : https://prove2.me/submissions/739bcf1c-4323-49f6-a360-38d9d3642e56

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_fb.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_Imports
import Definitions.hex_4f.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PDelDividesDeg
import Theorems.hex_2a.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_FlagVandermondeDvd_full_0d1503408a8a
import Theorems.hex_53.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_degPoly_isBlockAlternating_c160a44f29ac
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxSynthPendingDepth 1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial
theorem solution (hAnti : DegAntisym.Statement) (hEval : DegPolyEval.Statement) :
    DelDividesDeg.Statement := by
  exact fun d =>
  RestTerms.FlagVandermondeDvd.full d.f d.N (degPoly d) (degPoly_isBlockAlternating hAnti hEval d)
