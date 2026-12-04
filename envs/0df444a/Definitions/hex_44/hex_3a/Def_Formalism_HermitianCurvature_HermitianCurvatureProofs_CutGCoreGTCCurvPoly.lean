-- Prove2me | Definitions.hex_44.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvPoly
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvPoly
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T18:16:18.385029+00:00
-- url     : https://prove2.me/theorems/443ae799-884e-5ffb-a4e4-2d3d27fbdc4e
-- title:
--   Cut GCore GTCCurv Poly
-- statement:
--   Definitions and structural lemmas for Cut GCore GTCCurv Poly, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTCCurvPoly.lean

import Definitions.hex_e6.hex_b0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvPolyCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvPoly
noncomputable section
section PLT
variable {R : Type} [Ring R] [Algebra ℂ R]
def PLT (N : ℕ) (f : ℂ → R) : Prop := ∃ a : ℕ → R, ∀ s, f s = ∑ k ∈ Finset.range N, s ^ k • a k
end PLT
section NF
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] (d : Q.NFData P A)
end NF
end
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvPoly
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvPoly
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
section NormalFormTwo
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] (d : Q.NFData P A)
end NormalFormTwo
end
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvPoly
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC


