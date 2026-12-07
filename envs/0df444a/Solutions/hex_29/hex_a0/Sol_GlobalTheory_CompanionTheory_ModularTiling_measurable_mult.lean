-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ModularTiling.measurable_mult
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:12:35.803314+00:00
-- url     : https://prove2.me/submissions/0359f3c2-aeb9-4d2b-b1f3-6975fa4a7978

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_02.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsWeightGamma0NeZero
import Theorems.hex_b7.hex_d0.Thm_GlobalTheory_CompanionTheory_ModularTiling_continuous_smul_const
import Theorems.hex_0c.hex_70.Thm_GlobalTheory_CompanionTheory_ModularTiling_isClosed_tile

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularGroup CongruenceSubgroup Complex
open scoped MatrixGroups Modular Pointwise ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ModularTiling
attribute [local instance] countableSL
variable (Γ : Subgroup SL(2, ℤ))
variable {Γ}
namespace GlobalTheory.CompanionTheory.ModularTiling
theorem _root_.solution [Γ.FiniteIndex] : Measurable (mult Γ) := by
  refine Measurable.ennreal_tsum fun γ => ?_
  exact (measurable_const.indicator isClosed_tile.measurableSet).comp
    (continuous_smul_const _).measurable
end GlobalTheory.CompanionTheory.ModularTiling
