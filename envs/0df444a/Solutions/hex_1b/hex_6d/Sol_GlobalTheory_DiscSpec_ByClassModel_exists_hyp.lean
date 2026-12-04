-- Prove2me | solution 1 for GlobalTheory.DiscSpec.ByClassModel.exists_hyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:56:11.187639+00:00
-- url     : https://prove2.me/submissions/b020ecd7-135c-4526-bdfc-f0155b503453

import Mathlib
import Definitions.hex_86.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ResidualSpectrumByClass_ddb5f91ade2d48c9
import Definitions.hex_75.hex_72.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DegreesPos_87e90d87123b4ca3
import Definitions.hex_22.hex_ea.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsSpehOfOfIsQuotOf_748c7605b929c844
import Theorems.hex_12.hex_3d.Thm_GlobalTheory_DiscSpec_Model_exists_discrete_speh
import Theorems.hex_dd.hex_8e.Thm_GlobalTheory_DiscSpec_Model_isUnitary_of_isNormalised
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.DiscSpec GlobalTheory.DiscSpec.ByClassModel
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ}
namespace GlobalTheory.DiscSpec.ByClassModel
theorem _root_.solution : ∃ (V : Submodule ℂ (Sm E 1)) (π : CuspSub E 1),
    GlobalTheory.UnitaryBC.IsDiscrete V ∧ π.IsUnitary ∧ IsNormalised π ∧ IsSpehOf V π 1 :=
  let ⟨V, π, h1, h2, h3⟩ := Model.exists_discrete_speh (E := E)
  ⟨V, π, h1, Model.isUnitary_of_isNormalised h2, h2, h3⟩
end GlobalTheory.DiscSpec.ByClassModel
