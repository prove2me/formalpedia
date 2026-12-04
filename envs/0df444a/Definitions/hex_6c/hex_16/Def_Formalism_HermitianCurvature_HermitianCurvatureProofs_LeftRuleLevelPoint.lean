-- Prove2me | Definitions.hex_6c.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftRuleLevelPoint
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftRuleLevelPoint
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:51:47.982751+00:00
-- url     : https://prove2.me/theorems/6c16cee0-9fc4-5108-8d3e-ea883c68fea8
-- title:
--   Left Rule Level Point
-- statement:
--   Definitions and structural lemmas for Left Rule Level Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LeftRuleLevelPoint.lean

import Definitions.hex_da.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointCornerScaledSingleComm
import Definitions.hex_60.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HpkMulSingleEsI
import Definitions.hex_22.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivativeKeepsCharacter
import Definitions.hex_14.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHL2
import Definitions.hex_f3.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocOfSmoothOnH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.LevelPointCoordinates
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
section hpart
variable {k r j : ℕ}
end hpart
section deriv
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r j : ℕ}
end deriv
end Formalism.FourierDecayAlt.P.LevelPointCoordinates


