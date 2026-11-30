-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.SizeBoundsAlt.log_norm_eq_neg_valuation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:53:09.640129+00:00
-- url     : https://prove2.me/submissions/3319cbdb-9ecf-4337-a2f8-0c549796785f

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
variable {K : Type} [Field K] [NumberField K]
namespace Formalism.MainNotions.Gaps.SizeBoundsAlt
theorem _root_.solution (la : HeightOneSpectrum (𝓞 K)) {a : K} (ha : a ≠ 0) :
    Real.log ‖NumberField.FinitePlace.embedding la a‖ = -((vAdd la a : ℝ) * lnN la) := by
  have h0 : la.valuation K a ≠ 0 := (map_ne_zero _).2 ha
  rw [NumberField.FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ h0]
  have h1 : (WithZero.unzero h0).toAdd = WithZero.log (la.valuation K a) := by
    conv_rhs => rw [← WithZero.coe_unzero h0]
    rfl
  rw [h1]
  push_cast
  rw [Real.log_zpow]
  unfold vAdd lnN
  push_cast
  ring
end Formalism.MainNotions.Gaps.SizeBoundsAlt
