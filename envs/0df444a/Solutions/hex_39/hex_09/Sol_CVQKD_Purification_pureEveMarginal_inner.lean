-- Prove2me | solution 1 for CVQKD.Purification.pureEveMarginal_inner
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:28:50.527464+00:00
-- url     : https://prove2.me/submissions/cfdcdb43-9717-4f0c-a668-cdde0b5ab0b1

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_7b.hex_30.Def_CVQKD_Heterodyne_RetainedResolution
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_02.hex_c8.Def_CVQKD_Purification_PureMarginals
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase

noncomputable section

/-! Full countable pure-state marginals and their exact optical resolution.
All occupation indices are retained. The marginal is constructed by the
existing positive density integral in ambient bounded operators. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Purification
open CVQKD.Fock CVQKD.Heterodyne CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap InnerProductSpace
variable {M E : Type*} [Fintype M] [DecidableEq M]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]
open scoped CVQKD.Purification.LocalInst_CVQKD_Purification_PureMarginals
omit [DecidableEq M]

theorem solution (ψ : EveSpace (Occupation M) E) (u v : E) :
    inner ℂ u (operator (pureEveMarginal ψ) v) =
      inner ℂ (eveCoordinate v ψ) (eveCoordinate u ψ) := by
  have hi := pureColumns_integrable ψ
  rw [pureEveMarginal, densityIntegral_operator hi
    (Eventually.of_forall fun _ => rankOneHermitian_positive _), ambientIntegral_inner hi]
  have hs := (((ContinuousLinearMap.apply ℂ E v).integrable_comp (ambient_integrable hi)).const_inner
    (𝕜 := ℂ) u)
  change Integrable (fun d => inner ℂ u (operator (rankOneHermitian (ψ d)) v)) Measure.count at hs
  rw [integral_countable hs, lp.inner_eq_tsum]
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul, rankOneHermitian_operator,
    inner_right_rankOne_apply, eveCoordinate_apply, RCLike.inner_apply, inner_conj_symm]
