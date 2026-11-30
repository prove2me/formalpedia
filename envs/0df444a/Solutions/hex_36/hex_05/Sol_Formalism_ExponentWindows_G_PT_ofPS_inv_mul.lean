-- Prove2me | solution 1 for Formalism.ExponentWindows.G.PT.ofPS_inv_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:39:23.95292+00:00
-- url     : https://prove2.me/submissions/7ac3ddf3-0809-444a-b829-867ac25da4e4

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
open Formalism.ExponentWindows.G.PT
variable {LL Ks D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]
namespace Formalism.ExponentWindows.G.PT
theorem _root_.solution (ε : (PowerSeries Ks)ˣ) :
    HahnSeries.ofPowerSeries ℤ Ks ((ε⁻¹ : (PowerSeries Ks)ˣ) : PowerSeries Ks) *
      HahnSeries.ofPowerSeries ℤ Ks (ε : PowerSeries Ks) = 1 := by
  rw [← map_mul, Units.inv_mul, map_one]
end Formalism.ExponentWindows.G.PT
