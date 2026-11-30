-- Prove2me | solution 1 for PI.NRCW.coefX_of_mem_spanO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:14:14.435323+00:00
-- url     : https://prove2.me/submissions/84f4dc5f-0661-489c-b6da-f68b4f6b8dbf

import Mathlib
import Definitions.hex_84.hex_12.Def_Formalism_PeriodIntegrals_PairValDefs
import Definitions.hex_9b.hex_96.Def_Formalism_PeriodIntegrals_NormRepChange
import Definitions.hex_a9.hex_ec.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_Development
import Definitions.hex_05.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_NlamFrameMem
import Definitions.hex_4e.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_CoefXOfMemXS
import Definitions.hex_67.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_CoefXOfMemSpanO
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c7.hex_d8.Thm_PI_NRCW_coefX_add
import Theorems.hex_3b.hex_0b.Thm_PI_NRCW_coefX_e
import Theorems.hex_45.hex_dd.Thm_PI_NRCW_coefX_smul
import Theorems.hex_34.hex_e9.Thm_PI_NRCW_coefX_zero
import Theorems.hex_b7.hex_06.Thm_PI_NRCW_e_mem_X


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.NRCW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat PI.PairValDefs IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
namespace PI.NRCW
theorem _root_.solution (F : FlagG S r T) {u : S.V} (hu : u ∈ Submodule.span (𝓞 E) (Set.range F.e)) :
    u ∈ F.X ∧ ∀ a, F.coefX u a ∈ (algebraMap (𝓞 E) E).range := by
  induction hu using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a', rfl⟩ := hy
    refine ⟨e_mem_X F a', fun a => ?_⟩
    rw [coefX_e]
    split_ifs
    · exact Subring.one_mem _
    · exact Subring.zero_mem _
  | zero => exact ⟨zero_mem _, fun a => by rw [coefX_zero]; exact Subring.zero_mem _⟩
  | add v w _ _ hv hw =>
    exact ⟨add_mem hv.1 hw.1, fun a => by rw [coefX_add _ hv.1 hw.1]; exact Subring.add_mem _ (hv.2 a) (hw.2 a)⟩
  | smul o v _ hv =>
    have e : o • v = (algebraMap (𝓞 E) E o) • v := (algebraMap_smul E o v).symm
    refine ⟨by rw [e]; exact Submodule.smul_mem _ _ hv.1, fun a => ?_⟩
    rw [e, coefX_smul _ hv.1]
    exact Subring.mul_mem _ ⟨o, rfl⟩ (hv.2 a)
end PI.NRCW
