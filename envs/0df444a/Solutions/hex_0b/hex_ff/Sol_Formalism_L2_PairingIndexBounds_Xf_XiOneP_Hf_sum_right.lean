-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiOneP.Hf_sum_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:18:54.092029+00:00
-- url     : https://prove2.me/submissions/b8047a98-b80b-4eee-8b72-d1db49e46205

import Definitions.hex_8a.hex_3c.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_NegOneZpowEqOfParity
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_08.hex_5b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopNorm
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat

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
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Xf Formalism.L2.PairingIndexBounds.Xf.XiOneP
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta
variable (D : D7)
variable {p : ℕ} [hp : Fact p.Prime]
variable {D : D7} {N N' : ℕ}
namespace Formalism.L2.PairingIndexBounds.Xf.XiOneP
theorem _root_.solution (T : Tor D) {ι : Type*} (s : Finset ι) (x : VC D N N') (f : ι → VC D N N') :
    Hf D T x (∑ i ∈ s, f i) = ∑ i ∈ s, Hf D T x (f i) :=
  map_sum (HfR T x) f s
end Formalism.L2.PairingIndexBounds.Xf.XiOneP
