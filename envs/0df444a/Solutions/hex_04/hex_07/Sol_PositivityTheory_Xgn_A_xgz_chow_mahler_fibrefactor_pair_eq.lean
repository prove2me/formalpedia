-- Prove2me | solution 1 for PositivityTheory.Xgn.A_xgz_chow_mahler_fibrefactor.pair_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:56:37.058338+00:00
-- url     : https://prove2.me/submissions/f2831c2d-62e6-4477-9111-5c7f99f86a45

import Mathlib
import Definitions.hex_5a.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsSigmaCompactConeInter
import Definitions.hex_44.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChowFormSpecializationProportionalStatement
import Definitions.hex_a9.hex_df.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XXgzChowMahlerFibrefactor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_xgz_chow_mahler_fibrefactor
namespace PositivityTheory.Xgn.A_xgz_chow_mahler_fibrefactor
theorem _root_.solution {n : ℕ} (h : HermNorm n) (p : Fin n → ℂ) (y : EuclideanSpace ℂ (Fin n)) :
    ∑ j, ((h.mat)⁻¹ *ᵥ p) j * h.pointOf y j = ∑ j, p j * y j := by
  have h1 : ((h.mat)⁻¹ *ᵥ p) ⬝ᵥ (h.matᵀ *ᵥ fun i => y i) = p ⬝ᵥ fun i => y i := by
    rw [Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ h.isUnit_det, Matrix.one_mulVec, dotProduct_comm]
  exact h1
end PositivityTheory.Xgn.A_xgz_chow_mahler_fibrefactor
