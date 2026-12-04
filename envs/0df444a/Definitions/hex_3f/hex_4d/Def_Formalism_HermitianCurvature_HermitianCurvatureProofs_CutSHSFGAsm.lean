-- Prove2me | Definitions.hex_3f.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSFGAsm
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSFGAsm
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T01:40:07.297803+00:00
-- url     : https://prove2.me/theorems/3f4d9eae-3449-58d0-b550-54f8e53b377e
-- title:
--   Cut SHSFGAsm
-- statement:
--   Definitions and structural lemmas for Cut SHSFGAsm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSHSFGAsm.lean

import Definitions.hex_34.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSFG
import Definitions.hex_f7.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSH_SFG_PtGV
import Definitions.hex_2b.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSFGCkExt
import Definitions.hex_fa.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Tower
import Definitions.hex_05.hex_d1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AsmCastVCastV
import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_e8.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PartialBesselSmoothCompactSupport
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ComplexConjugate ContDiff
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutSH.SFG
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P.PBH
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end Formalism.FourierDecayAlt.P.CutSH.SFG
namespace Formalism.FourierDecayAlt.P.CutSH
end Formalism.FourierDecayAlt.P.CutSH


