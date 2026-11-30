-- Prove2me | Definitions.hex_97.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_ClosureBound
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_ClosureBound
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T15:45:40.944774+00:00
-- url     : https://prove2.me/theorems/976fd23a-0ace-5c66-8d78-305e8d857ea2
-- title:
--   Closure Bound
-- statement:
--   Definitions and structural lemmas for Closure Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/ClosureBound.lean

import Mathlib
import Definitions.hex_30.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_AEConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
namespace PositivityTheory.KB.SpectralGap.HilbertPairing
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
def q (W : Submodule ℝ H) [W.HasOrthogonalProjection] (x : H) : H := x - W.starProjection x
section One
variable (W : Submodule ℝ H) [W.HasOrthogonalProjection]
end One
end PositivityTheory.KB.SpectralGap.HilbertPairing
namespace PositivityTheory.KB.SpectralGap
end PositivityTheory.KB.SpectralGap
end


