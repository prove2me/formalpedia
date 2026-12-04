-- Prove2me | solution 1 for DiscreteGroups.sglob.DzTw.norm_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T04:33:17.863482+00:00
-- url     : https://prove2.me/submissions/169fc2ee-824b-4c61-a3aa-91f7050ee34f

import Mathlib
import Definitions.hex_13.hex_6b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzMatchCut
import Definitions.hex_6d.hex_d7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzIsoRes
import Definitions.hex_ad.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_EmbedsLevelZeroDepthZero
import Definitions.hex_e0.hex_23.Def_Development_DiscreteGroups_GlobalIrreducibility_DzTwChar
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.SmGL GlobalTheory.SplitWeil
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzTw
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {g : ℕ} [Fact g.Prime]
  (i : ℚ_[g] ≃+* w.adicCompletion E) (hi : Continuous i)
include hi
namespace DiscreteGroups.sglob.DzTw
theorem _root_.solution (u : ℤ_[g]ˣ) : ‖((u : ℤ_[g]) : ℚ_[g])‖ = 1 := by
  rw [← PadicInt.norm_def]
  exact PadicInt.isUnit_iff.1 u.isUnit
end DiscreteGroups.sglob.DzTw
