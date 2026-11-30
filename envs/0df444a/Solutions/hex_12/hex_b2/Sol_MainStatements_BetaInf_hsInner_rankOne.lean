-- Prove2me | solution 1 for MainStatements.BetaInf.hsInner_rankOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:45:42.506402+00:00
-- url     : https://prove2.me/submissions/15c50aa5-24e4-4ab4-bed5-c779d1943385

import Definitions.hex_25.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousMulMt
import Definitions.hex_7d.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UhMeasurableSet
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_a2.hex_18.Def_Development_WeilBound_CoreStatements_BetaInfinityCoefficients_MatrixCoefficientRankOneSchur
import Theorems.hex_03.hex_80.Thm_Formalism_FourierDecayAlt_P_B6_hilbert_schmidt_inner_basis_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MainStatements MainStatements.BetaInf
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Formalism.QuantumDeterminants MeasureTheory Matrix
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
namespace MainStatements.BetaInf
theorem _root_.solution (A : Wp →L[ℂ] Wp) (A' : Wq →L[ℂ] Wq) (a : Wp) (a' : Wq) (x y : ℂ) (c : ℝ) :
    B.hsInner (A.comp (((c : ℂ) • (innerSL ℂ a').smulRight (x • a)).comp A'))
        ((c : ℂ) • (innerSL ℂ a').smulRight (y • a)) =
      (c : ℂ) ^ 2 * (x * star y) * (⟪a, A a⟫_ℂ * ⟪a', A' a'⟫_ℂ) := by
  rw [P.B6.hilbert_schmidt_inner_basis_sum]
  have hs : ⟪a', A' a'⟫_ℂ = ∑ i, ⟪stdOrthonormalBasis ℂ Wq i, a'⟫_ℂ * ⟪a', A' (stdOrthonormalBasis ℂ Wq i)⟫_ℂ := by
    conv_lhs => rw [← (stdOrthonormalBasis ℂ Wq).sum_repr' a']
    conv_lhs => enter [2]; rw [(stdOrthonormalBasis ℂ Wq).sum_repr' a']
    rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, inner_smul_right]
  rw [hs, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_conj_symm,
    Complex.star_def]
  ring
end MainStatements.BetaInf
