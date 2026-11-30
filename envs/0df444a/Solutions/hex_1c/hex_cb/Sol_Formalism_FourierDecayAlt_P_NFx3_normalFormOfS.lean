-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx3.normalFormOfS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:39:56.88264+00:00
-- url     : https://prove2.me/submissions/626268d3-c443-4cba-8cd2-47c1f0b49e85

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx3
open Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.M Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P.NFx3
theorem _root_.solution : NormalFormOfS := by
  intro hT hPre hH Wp Wq _ _ _ _ _ _ P z z' π π' hpl X
  obtain ⟨L0, hL0⟩ := hPre Wp Wq P z z' π π' hpl X
  obtain ⟨κ, hS⟩ := hH Wp Wq P z z' π π' hpl X L0 hL0
  obtain ⟨d, hE, -, hst, hrel, hq⟩ := hT P _ L0 X.QQ κ hpl.1 hS
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13⟩ := hE
  refine ⟨d, ?_, hst, hrel, hq⟩
  unfold Q.IsActualLevel
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13]
  exact hL0
end Formalism.FourierDecayAlt.P.NFx3
