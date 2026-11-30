-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.SizeBoundsAlt.det_sum_rows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:45:07.605737+00:00
-- url     : https://prove2.me/submissions/561de7fd-cf62-45fa-9844-c25640274e98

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
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] {ι : Type}
namespace Formalism.MainNotions.Gaps.SizeBoundsAlt
theorem _root_.solution {R α : Type} [CommRing R] [DecidableEq α] {ρ : ℕ} (g : Fin ρ → α → Fin ρ → R) (A : Fin ρ → Finset α) :
    Matrix.det (fun i => ∑ j ∈ A i, g i j) = ∑ r ∈ Fintype.piFinset A, Matrix.det (fun i => g i (r i)) :=
  (Matrix.detRowAlternating (n := Fin ρ) (R := R)).toMultilinearMap.map_sum_finset g A
end Formalism.MainNotions.Gaps.SizeBoundsAlt
