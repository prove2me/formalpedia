-- Prove2me | solution 1 for Formalism.L2.SG.EvalTOntoPhi.inner_reg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:29:38.793057+00:00
-- url     : https://prove2.me/submissions/c8ff7a03-104c-4aac-af99-0f96c3dd1a11

import Mathlib
import Definitions.hex_bd.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EvalTOntoEqv
import Definitions.hex_11.hex_0f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EvalTOnto
import Definitions.hex_cc.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DstarIdxPf
import Definitions.hex_2c.hex_a8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EvalTOntoPhi
import Theorems.hex_dd.hex_ee.Thm_Formalism_L2_SG_EvalTOntoPhi_regAlg
import Theorems.hex_52.hex_8f.Thm_Formalism_L2_SG_Pf_inner_orbit
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.L2.Theta Formalism.L2.SG.RowDict
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.EvalTOntoPhi
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.SG.EvalTOntoPhi
theorem _root_.solution (a : X.B.I.GA) (x z : L2X X) : ⟪x, X.B.R a z⟫_ℂ = ⟪X.B.R a⁻¹ x, z⟫_ℂ := by
  obtain ⟨hmul, hone, hiso⟩ := regAlg X
  have := Formalism.L2.SG.Pf.inner_orbit X.B.R hmul hiso a⁻¹ 1 x z
  rw [hone, ContinuousLinearMap.one_apply, inv_inv, mul_one] at this
  exact this.symm
end Formalism.L2.SG.EvalTOntoPhi
