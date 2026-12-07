-- Prove2me | solution 1 for P2M_GroundTheory_Global_Modulus_dvd_refl__171ad38dddbd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:48:16.296488+00:00
-- url     : https://prove2.me/submissions/9a9c41c7-8d84-4fab-841c-f2652ee7f496

import Mathlib
import Definitions.hex_3b.hex_9e.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassField
import Definitions.hex_7a.hex_0d.Def_GroundTheory_GlobalFields_IdeleGroups_LocalConditionIndex
import Definitions.hex_23.hex_d0.Def_GroundTheory_GlobalFields_TateThesis_LocalConductor
import Definitions.hex_58.hex_a9.Def_GroundTheory_GlobalFields_TateThesis_ConductorIdeal
import Definitions.hex_51.hex_6c.Def_GroundTheory_GlobalFields_ClassFieldConsequences_ConductorLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup SemiLocal WithZero Function Topology Filter
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open GroundTheory.Global.Modulus
omit [NumberField K]
namespace GroundTheory.Global.Modulus
theorem _root_.solution (𝔪 : Modulus K) : 𝔪 ∣ 𝔪 :=
  ⟨dvd_rfl, subset_rfl⟩
end GroundTheory.Global.Modulus
