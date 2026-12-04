-- Prove2me | Definitions.hex_86.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvBlock
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvBlock
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T18:03:01.885741+00:00
-- url     : https://prove2.me/theorems/86ba5224-3a0f-5a6b-9439-3eea0c0d3da2
-- title:
--   Cut GCore GTCCurv Block
-- statement:
--   Definitions and structural lemmas for Cut GCore GTCCurv Block, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTCCurvBlock.lean

import Definitions.hex_e0.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section
open Formalism.FourierDecayAlt.P.NFx4.NO
section Curv
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] (d : Q.NFData P A)
def curvTh0 : A := d.L.ζ * d.L.nab + d.L.ζb * d.L.nabs
def curvK : A := d.κ (fun ρ => ((absTy P ρ : ℝ) : ℂ)) +
    algebraMap ℂ A (P.TT : ℂ) * d.L.GGi * d.κ (fun ρ => ((-2 * M.aC P ρ : ℝ) : ℂ))
end Curv
end
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC


