-- Prove2me | solution 1 for PoleLengthBounds.fkFilt_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:10:40.422396+00:00
-- url     : https://prove2.me/submissions/42c2adbc-5caa-4ea2-a5ec-de997c00a633

import Definitions.hex_b9.hex_67.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_MonoCount
import Definitions.hex_c0.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_FkFilt
import Theorems.hex_1e.hex_8d.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_toWK_eq_zero_iff
import Theorems.hex_84.hex_b1.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_toWK_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps
open PoleLengthBounds
namespace PoleLengthBounds
theorem _root_.solution : FkFilt := by
  intro D B P j X ka wL wF G la T
  refine ⟨?_, ?_, ?_⟩
  · intro k l hkl
    unfold Fk
    apply Submodule.span_mono
    apply Set.image_mono
    exact SetLike.coe_subset_coe.2 (Submodule.smul_mono_left (Ideal.pow_le_pow_right hkl))
  · unfold Fk
    rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul, Submodule.top_coe, Set.image_univ,
      (toWK_surjective X la G.w wF (a0 D j T)).range_eq, Submodule.span_univ]
  · unfold Fk
    rw [Submodule.span_eq_bot]
    rintro _ ⟨x, hx, rfl⟩
    exact (toWK_eq_zero_iff X la G.w wF _ x).2 hx
end PoleLengthBounds
