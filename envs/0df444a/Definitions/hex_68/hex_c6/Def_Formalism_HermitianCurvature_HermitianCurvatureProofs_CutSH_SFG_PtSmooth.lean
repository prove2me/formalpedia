-- Prove2me | Definitions.hex_68.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSH_SFG_PtSmooth
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSH_SFG_PtSmooth
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T21:05:05.323129+00:00
-- url     : https://prove2.me/theorems/68c6ed18-5e87-5502-8385-0b0ff8c471dc
-- title:
--   Cut SH SFG Pt Smooth
-- statement:
--   Definitions and structural lemmas for Cut SH SFG Pt Smooth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSH_SFG_PtSmooth.lean

import Definitions.hex_34.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSFG
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_ae.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartCoefficientHasCompactSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ComplexConjugate ContDiff Matrix
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutSH.SFG
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P.PBH Formalism.FourierDecayAlt.P.PBI Formalism.FourierDecayAlt.P.PBI.Sm
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end Formalism.FourierDecayAlt.P.CutSH.SFG


