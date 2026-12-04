-- Prove2me | Definitions.hex_c6.hex_53.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ApproxId
-- name    : Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ApproxId
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T10:47:37.985598+00:00
-- url     : https://prove2.me/theorems/c653f9d5-4c4e-5c15-a3cc-f7ed467769fa
-- title:
--   Approx Id
-- statement:
--   Definitions and structural lemmas for Approx Id, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/ApproxId.lean

import Definitions.hex_18.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_GvPairOfOrbitDerivCont
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Metric Topology
open scoped ContDiff
namespace Formalism.IndefR.Eqv.KerDiag
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
def qdist (m : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ i, ∑ j, ((m i j - (1 : Matrix (Fin n) (Fin n) ℂ) i j).re ^ 2 + (m i j - (1 : Matrix (Fin n) (Fin n) ℂ) i j).im ^ 2)
def bumpQ (r : ℝ) (m : Matrix (Fin n) (Fin n) ℂ) : ℝ := Real.smoothTransition (1 - qdist m / r ^ 2)
end Formalism.IndefR.Eqv.KerDiag
end


