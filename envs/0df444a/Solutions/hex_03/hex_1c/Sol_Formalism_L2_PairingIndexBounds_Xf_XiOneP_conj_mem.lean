-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiOneP.conj_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:58:02.371387+00:00
-- url     : https://prove2.me/submissions/64e43466-bb9e-4fe7-ab3c-9cd99db40752

import Definitions.hex_8a.hex_3c.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_NegOneZpowEqOfParity
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_08.hex_5b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopNorm
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Theorems.hex_68.hex_37.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_K_coords
import Theorems.hex_c2.hex_4f.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_conj_coords
import Theorems.hex_38.hex_eb.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_bet_mem
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj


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
variable (D : D7)
namespace Formalism.L2.PairingIndexBounds.Xf.XiOneP
theorem _root_.solution {x : D.host.E} (hx : x ∈ D.host.K) : D.host.conj x ∈ D.host.K := by
  obtain ⟨a, b, rfl⟩ := K_coords D hx
  rw [conj_coords]
  exact sub_mem (SubfieldClass.ratCast_mem D.host.K a)
    (mul_mem (SubfieldClass.ratCast_mem D.host.K b) (bet_mem D))
end Formalism.L2.PairingIndexBounds.Xf.XiOneP
