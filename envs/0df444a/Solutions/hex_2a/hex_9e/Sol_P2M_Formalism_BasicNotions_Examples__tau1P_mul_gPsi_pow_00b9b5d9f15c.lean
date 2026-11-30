-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__tau1P_mul_gPsi_pow_00b9b5d9f15c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:17:57.216441+00:00
-- url     : https://prove2.me/submissions/d8830f74-337c-4a70-a15e-0e88e19e620b

import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_20.hex_5e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatTies
import Definitions.hex_06.hex_23.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatAdd
import Theorems.hex_d7.hex_ba.Thm_P2M_Formalism_BasicNotions_Examples__iotaH_nsmul_be0ec465c564
import Theorems.hex_c7.hex_27.Thm_P2M_Formalism_BasicNotions_Examples__iotaH_hP_5444f81e0d6d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open Formalism.MainNotions.G Formalism.FrobeniusOrbits NumberField LevelValuationRings
variable (D : D7) {p : ℕ}
namespace Formalism.BasicNotions.Examples₂
theorem _root_.solution (S : Served D.host p) (t0 : HH D) (s : ℕ) :
    tau1P D.R.toFrame t0 * gPsi S ^ s = tau1P D.R.toFrame (t0 + s • hP D p) := by
  apply Subtype.ext
  have hg : ((gPsi S ^ s : ↥(D.R.Psi)) : D.R.GG) =
      (1, hOf D.host p ^ s) := by
    unfold gPsi
    rw [← map_pow]
    rfl
  show D.R.tau1 t0 * ((gPsi S ^ s : ↥(D.R.Psi)) : D.R.GG) = D.R.tau1 (t0 + s • hP D p)
  unfold Formalism.HC.Frame.tau1
  rw [hg, Prod.mk_mul_mk, mul_one, iotaH_nsmul, iotaH_hP D S]
end Formalism.BasicNotions.Examples₂
