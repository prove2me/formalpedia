-- Prove2me | solution 1 for Formalism.L2.Host.CharEx.continuous_of_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:20:40.545229+00:00
-- url     : https://prove2.me/submissions/47afd38d-8ff5-443a-8101-0fa05e2da9fd

import Definitions.hex_a8.hex_f3.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExHost
import Definitions.hex_25.hex_5d.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExEta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.L2.Host.CharEx
variable (L : Type) [Field L] [NumberField L]
variable {L}
namespace Formalism.L2.Host.CharEx
theorem _root_.solution (hO : OpenUnits L) (Φ : Ideles L →* ℂˣ) (h : ∀ u ∈ unitIdeles L, Φ u = 1) : Continuous Φ := by
  refine continuous_of_continuousAt_one Φ ?_
  refine (continuousAt_const (y := (1 : ℂˣ))).congr ?_
  exact Filter.mem_of_superset (hO.mem_nhds (one_mem _)) fun u hu => (h u hu).symm
end Formalism.L2.Host.CharEx
