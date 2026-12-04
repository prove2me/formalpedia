-- Prove2me | solution 1 for GlobalTheory.DiscSpec.ByClassModel.exhaustion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:39:28.845581+00:00
-- url     : https://prove2.me/submissions/bda65b14-60c3-499d-9072-015f9de47f3a

import Mathlib
import Definitions.hex_86.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ResidualSpectrumByClass_ddb5f91ade2d48c9
import Definitions.hex_75.hex_72.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DegreesPos_87e90d87123b4ca3
import Definitions.hex_22.hex_ea.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsSpehOfOfIsQuotOf_748c7605b929c844
import Theorems.hex_78.hex_46.Thm_GlobalTheory_DiscSpec_ByClassModel_exists_map_eq
import Theorems.hex_91.hex_7d.Thm_GlobalTheory_DiscSpec_ByClassModel_isSpehOf_of_isQuotOf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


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
theorem _root_.solution (H : Clauses E N) {V : Submodule ℂ (Sm E N)} (hV : GlobalTheory.UnitaryBC.IsDiscrete V) :
    ∃ (a d : ℕ) (π : CuspSub E a), π.IsUnitary ∧ IsNormalised π ∧ IsSpehOf V π d := by
  obtain ⟨⟨J, hJ, hle⟩, -⟩ := H
  obtain ⟨_, ⟨a, d, π, h, hu, hn, rfl⟩, hq⟩ := exists_map_eq (act (E := E) (a := N))
    (s := {S | ∃ (a d : ℕ) (π : CuspSub E a), d * a = N ∧ π.IsUnitary ∧ IsNormalised π ∧ S = J a π d})
    (by
      rintro _ ⟨a, d, π, h, hu, hn, rfl⟩
      have := (hJ a d π h hu hn).1
      exact ⟨this.stable, this.ne_bot, this.irred⟩) ⟨hV.stable, hV.ne_bot, hV.irred⟩
    ((hle V hV).trans (iSup_le fun a => iSup_le fun d => iSup_le fun π => iSup_le fun h =>
      le_sSup ⟨a, d, π, h.1, h.2.1, h.2.2, rfl⟩))
  exact ⟨a, d, π, hu, hn, isSpehOf_of_isQuotOf hq (hJ a d π h hu hn).2⟩
end GlobalTheory.DiscSpec.ByClassModel
