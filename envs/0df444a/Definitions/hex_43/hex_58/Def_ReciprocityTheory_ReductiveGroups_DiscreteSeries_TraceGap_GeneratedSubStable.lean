-- Prove2me | Definitions.hex_43.hex_58.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_GeneratedSubStable
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_GeneratedSubStable
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-30T16:20:04.939524+00:00
-- url     : https://prove2.me/theorems/4358b773-83a9-5602-bfd9-9d2a1cfe087e
-- title:
--   Generated Sub Stable
-- statement:
--   Definitions and structural lemmas for Generated Sub Stable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/GeneratedSubStable.lean

import Definitions.hex_ba.hex_0d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_LoweringSpanDiagStable
import Definitions.hex_0a.hex_3d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_Transported
import Definitions.hex_89.hex_2c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_SecondKernelCoupled
import Definitions.hex_76.hex_c1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasimirGapAtNoncompactWeight
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Theorems.hex_9a.hex_f5.Thm_ReciprocityTheory_ChartRestriction_DS_tform_add_right
import Theorems.hex_3f.hex_f8.Thm_ReciprocityTheory_ChartRestriction_DS_tform_smul_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ}
section SlopeTestRemainingChoices
variable {N : Type*} [AddCommGroup N] [Module ℂ N]
end SlopeTestRemainingChoices
section Form
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
def tensorFormRight (w : TensorProduct ℂ M (Fock n)) : TensorProduct ℂ M (Fock n) →ₗ[ℂ] ℂ where
  toFun := tform w
  map_add' := tform_add_right w
  map_smul' c y := by rw [tform_smul_right]; rfl
end Form
end ReciprocityTheory.ChartRestriction.DS.TRGap


