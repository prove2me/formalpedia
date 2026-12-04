-- Prove2me | Definitions.hex_8c.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomInvSqrt
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomInvSqrt
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T18:23:14.314483+00:00
-- url     : https://prove2.me/theorems/8cfc7522-95af-572c-b4f1-b2475bc9c8ab
-- title:
--   Cut JASSn Geom Inv Sqrt
-- statement:
--   Definitions and structural lemmas for Cut JASSn Geom Inv Sqrt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnGeomInvSqrt.lean

import Definitions.hex_ed.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.AdmissibleLieWords
open scoped ContDiff Topology
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
def phiS (c t : ℝ) : ℝ := sc c t * (Real.sqrt t)⁻¹
def PhiS (c : ℝ) (w : ℂ) : ℂ := ((phiS c w.re : ℝ) : ℂ)
end
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom


