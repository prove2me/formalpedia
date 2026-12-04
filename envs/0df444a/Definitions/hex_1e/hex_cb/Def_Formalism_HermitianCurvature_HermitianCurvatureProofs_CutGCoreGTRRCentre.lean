-- Prove2me | Definitions.hex_1e.hex_cb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRCentre
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRCentre
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T04:43:29.108068+00:00
-- url     : https://prove2.me/theorems/1ecbce09-bfff-5d47-9ad2-d6512cc4c121
-- title:
--   Cut GCore GTRRCentre
-- statement:
--   Definitions and structural lemmas for Cut GCore GTRRCentre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRRCentre.lean

import Definitions.hex_55.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRotCut
import Definitions.hex_bd.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedA
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
namespace RRCentre
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
variable {k r : ℕ}
def genW (k r : ℕ) (w : Fin (k + 1) → ℝ) : Q.Mx k r :=
  Matrix.diagonal fun i =>
    if h : r ≤ i.val ∧ i.val ≤ r + k then Complex.I * ((w ⟨i.val - r, by omega⟩ : ℝ) : ℂ) else 0
def dW (k : ℕ) (w : Fin (k + 1) → ℝ) (t : ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  Matrix.diagonal fun j => Complex.exp (Complex.I * ((t * w j : ℝ) : ℂ))
end
end RRCentre
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC


