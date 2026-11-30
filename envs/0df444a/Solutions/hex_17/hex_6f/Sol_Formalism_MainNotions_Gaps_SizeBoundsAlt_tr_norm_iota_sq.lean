-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.SizeBoundsAlt.tr_norm_iota_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:49:06.746522+00:00
-- url     : https://prove2.me/submissions/8e62343b-c62c-4c62-9d15-c6e85cf1a397

import Mathlib
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_b5.hex_8b.Def_Formalism_FilteredPoleLength_LocalDescentLevels_InvFromBlocksApplyZero
import Definitions.hex_b9.hex_08.Def_Formalism_PeriodIntegrals_Transference
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_1f.hex_5c.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxBase
import Definitions.hex_51.hex_a1.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxDet
import Definitions.hex_cc.hex_69.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PairedCharacterCondition
import Definitions.hex_be.hex_9d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LogSupSumLeOfNonvanishingDetLimit
import Theorems.hex_3d.hex_e5.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_tr_comp_iota
import Theorems.hex_2d.hex_7d.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_tr_norm_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.SizeBoundsAlt
variable {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module K V]
variable {N2 : (K →+* ℂ) → V → ℝ} {dH : ℕ}
namespace Formalism.MainNotions.Gaps.SizeBoundsAlt
theorem _root_.solution (Hm : Herm N2 dH) (f : V) : ‖tr_iota Hm f‖ ^ 2 = ∑ σ : K →+* ℂ, N2 σ f ^ 2 := by
  rw [tr_norm_sq]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [tr_comp_iota, Hm.norm_e]
end Formalism.MainNotions.Gaps.SizeBoundsAlt
