-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.hs_norm_sq_le_rank_mul_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:40:24.418333+00:00
-- url     : https://prove2.me/submissions/d1da7312-b468-4bed-8666-1f5d89351622

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_f7.hex_64.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_LatticeSumBounds
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_3e.hex_0d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_AbsPointwiseMonoConstant
import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
import Theorems.hex_87.hex_e5.Thm_Formalism_MainNotions_BridgeLemma_hs_norm_sq_eq_sum_basis
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Formalism.HermitianLatticeCounting.LatticeSumBounds
open scoped InnerProductSpace
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {Wp Wq : Type*} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] (A : Wq →L[ℂ] Wp) :
    hsNormSq A ≤ (Module.finrank ℂ Wp : ℝ) * ‖A‖ ^ 2 := by
  have := FiniteDimensional.complete ℂ Wp
  have := FiniteDimensional.complete ℂ Wq
  rw [hs_norm_sq_eq_sum_basis]
  have h1 : ∀ i, ‖A (stdOrthonormalBasis ℂ Wq i)‖ ^ 2 =
      ∑ j, ‖⟪stdOrthonormalBasis ℂ Wp j, A (stdOrthonormalBasis ℂ Wq i)⟫_ℂ‖ ^ 2 := fun i =>
    ((stdOrthonormalBasis ℂ Wp).sum_sq_norm_inner_right _).symm
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ j, ∑ i, ‖⟪stdOrthonormalBasis ℂ Wp j, A (stdOrthonormalBasis ℂ Wq i)⟫_ℂ‖ ^ 2 =
      ‖ContinuousLinearMap.adjoint A (stdOrthonormalBasis ℂ Wp j)‖ ^ 2 := fun j => by
    rw [← (stdOrthonormalBasis ℂ Wq).sum_sq_norm_inner_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
  simp_rw [h2]
  have h3 : ∀ j, ‖ContinuousLinearMap.adjoint A (stdOrthonormalBasis ℂ Wp j)‖ ^ 2 ≤ ‖A‖ ^ 2 := fun j => by
    have := (ContinuousLinearMap.adjoint A).le_opNorm (stdOrthonormalBasis ℂ Wp j)
    rw [(stdOrthonormalBasis ℂ Wp).orthonormal.1 j, mul_one, LinearIsometryEquiv.norm_map] at this
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  refine (Finset.sum_le_sum fun j _ => h3 j).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
end Formalism.MainNotions.BridgeLemma
