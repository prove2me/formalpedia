-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.Loc.dP_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T05:46:28.110953+00:00
-- url     : https://prove2.me/submissions/132bcbba-fc2c-422e-b14e-4a0cedc49c54

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_91.hex_1c.Def_Formalism_GelfandTransference_EnergyIdentity
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts
open Formalism.BasicNotions NumberField
attribute [instance] CF.fld CF.ultra CF.ac CF.cpl CF.ch0
attribute [instance] Loc.ylAdd Loc.ylMod Loc.ylFree Loc.ylFin Loc.secAdd Loc.atAdd Loc.atFin Loc.thGrp Loc.snAdd
  Loc.snMod Loc.jAdd Loc.jMod Loc.lgAdd
  Loc.lbAdd Loc.ltAdd Loc.tpAdd Loc.omAdd Loc.omMod
variable {D : Formalism.BasicNotions.D7}
open Formalism.MainNotions.ModuliIntegralCharts.Loc
variable {r j p : ℕ} (L : Loc D r j p)
namespace Formalism.MainNotions.ModuliIntegralCharts.Loc
theorem _root_.solution (h1 : 1 ≤ j) (h2 : j + 1 ≤ r) {Z : L.Mdl} (y : L.Pt Z) : L.dP y ≤ 2 * D.R.f * min j (r - j) := by
  obtain ⟨ρ, h, hb⟩ := L.yl_rank y
  obtain ⟨h3, h4⟩ := hb h1 h2
  rw [dP, h]
  exact Nat.mul_le_mul_left _ (le_min h3 (by omega))
end Formalism.MainNotions.ModuliIntegralCharts.Loc
