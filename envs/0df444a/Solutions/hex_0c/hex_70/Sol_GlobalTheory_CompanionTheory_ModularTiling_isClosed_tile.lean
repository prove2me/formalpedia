-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ModularTiling.isClosed_tile
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:07:39.133791+00:00
-- url     : https://prove2.me/submissions/e9747589-9687-4f2b-81ec-5ed9c9ed175f

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_02.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsWeightGamma0NeZero
import Theorems.hex_b7.hex_d0.Thm_GlobalTheory_CompanionTheory_ModularTiling_continuous_smul_const
import Theorems.hex_d8.hex_41.Thm_GlobalTheory_CompanionTheory_ModularTiling_isClosed_fd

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
theorem _root_.solution [Γ.FiniteIndex] : IsClosed (tile Γ) := by
  have : Finite (SL(2, ℤ) ⧸ Γ) := Subgroup.finite_quotient_of_finiteIndex
  exact isClosed_iUnion_of_finite fun x => isClosed_fd.preimage (continuous_smul_const _)
end GlobalTheory.CompanionTheory.ModularTiling
