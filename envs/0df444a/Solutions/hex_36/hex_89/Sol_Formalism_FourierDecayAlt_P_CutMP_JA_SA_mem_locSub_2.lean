-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.CutMP.JA.SA.mem_locSub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:11:45.815139+00:00
-- url     : https://prove2.me/submissions/551b53f8-2dfc-4e03-9204-a081c9b80374

import Definitions.hex_b5.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOp2
import Definitions.hex_0b.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAIsAdj
import Definitions.hex_a0.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOpModelAdj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SA
noncomputable section
variable (P : M.Par)
theorem solution {a : (DQ P).Pr} : a ∈ locSub P ↔ IsLoc a.1 ∧ IsLoc a.2.unop := by 
  exact Iff.rfl
