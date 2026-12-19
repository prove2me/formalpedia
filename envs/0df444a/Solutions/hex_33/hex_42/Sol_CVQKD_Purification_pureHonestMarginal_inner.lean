-- Prove2me | solution 1 for CVQKD.Purification.pureHonestMarginal_inner
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:29:23.48452+00:00
-- url     : https://prove2.me/submissions/e994e0ad-a3f4-46fc-91bb-413270293d01

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b2.hex_0c.Def_CVQKD_Fock_Separable
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_7b.hex_30.Def_CVQKD_Heterodyne_RetainedResolution
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_02.hex_c8.Def_CVQKD_Purification_PureMarginals
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
import Theorems.hex_39.hex_09.Thm_CVQKD_Purification_pureEveMarginal_inner

noncomputable section

section
open scoped CVQKD.Purification.LocalInst_CVQKD_Purification_PureMarginals
/-! Full countable pure-state marginals and their exact optical resolution.
All occupation indices are retained. The marginal is constructed by the
existing positive density integral in ambient bounded operators. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Purification
open CVQKD.Fock CVQKD.Heterodyne CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap InnerProductSpace
variable {M E : Type*} [Fintype M] [DecidableEq M]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

section Swap
variable {N : Type*} [Fintype N] [DecidableEq N]

omit [Fintype M] [DecidableEq M] [Fintype N] in
private theorem eveCoordinate_swap (ψ : EveSpace (Occupation M) (Space N)) (u : Space M) :
    eveCoordinate u (pureTensorSwap ψ) = eveBra u ψ := by
  apply lp.ext
  funext e
  rw [eveCoordinate_apply, ← occupationKet_inner_vector e, inner_eveBra]
  congr 1
  apply lp.ext
  funext d
  rw [eveCoordinate_apply, occupationKet_inner_vector, pureTensorSwap_apply]
end Swap
end CVQKD.Purification
end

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
variable {N : Type*} [Fintype N] [DecidableEq N]
open scoped CVQKD.Purification.LocalInst_CVQKD_Purification_PureMarginals
omit [DecidableEq M]

theorem solution (ψ : EveSpace (Occupation M) (Space N)) (u v : Space M) :
    inner ℂ u (operator (pureHonestMarginal ψ) v) = inner ℂ (eveBra v ψ) (eveBra u ψ) := by
  rw [pureHonestMarginal, pureEveMarginal_inner, eveCoordinate_swap, eveCoordinate_swap]
