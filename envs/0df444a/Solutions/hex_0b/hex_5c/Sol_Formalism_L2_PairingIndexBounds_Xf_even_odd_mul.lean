-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.even_odd_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:16:35.774354+00:00
-- url     : https://prove2.me/submissions/2716b634-7a22-4482-80e5-78d1f0e69c0d

import Definitions.hex_63.hex_55.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_RecursiveLatticeMembership_MemLamOfIff
import Definitions.hex_8a.hex_3c.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_NegOneZpowEqOfParity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Xf
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta
variable {D : D7} {N N' : ℕ}
namespace Formalism.L2.PairingIndexBounds.Xf
theorem _root_.solution {u m : ℤ} (hu : Odd u) : (Even (u * m) ↔ Even m) := by
  rw [Int.even_mul]
  constructor
  · rintro (h | h)
    · exact absurd h (Int.not_even_iff_odd.mpr hu)
    · exact h
  · exact Or.inr
end Formalism.L2.PairingIndexBounds.Xf
