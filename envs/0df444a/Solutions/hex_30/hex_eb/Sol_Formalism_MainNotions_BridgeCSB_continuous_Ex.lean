-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCSB.continuous_Ex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:15:06.609426+00:00
-- url     : https://prove2.me/submissions/f2c2ba96-a989-4713-9551-c8178b015898

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.style.haveILetI false
open MeasureTheory Matrix
open scoped ENNReal NNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSB
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
namespace Formalism.MainNotions.BridgeCSB
theorem _root_.solution : Continuous (Ex (k := k) (r := r)) := by
  have h1 : Continuous fun x : Ix k r → ℝ => Lc (k := k) (r := r) x := LinearMap.continuous_of_finiteDimensional _
  have h2 : Continuous fun M : Mat k r => NormedSpace.exp M := NormedSpace.exp_continuous
  exact h2.comp h1
end Formalism.MainNotions.BridgeCSB
