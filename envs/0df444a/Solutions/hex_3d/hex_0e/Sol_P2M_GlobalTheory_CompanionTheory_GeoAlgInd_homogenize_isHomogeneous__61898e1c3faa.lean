-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_GeoAlgInd_homogenize_isHomogeneous__61898e1c3faa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:01:03.423891+00:00
-- url     : https://prove2.me/submissions/9b8b3d5c-4382-4dc8-8862-09fbebd1b0c5

import Mathlib
import Definitions.hex_a3.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_GeoDefs
import Definitions.hex_0d.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemHomogeneousIdealOfEvalZero
import Definitions.hex_12.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraicallyIndependentCoords
import Theorems.hex_5a.hex_47.Thm_GlobalTheory_CompanionTheory_GeoAlgInd_shiftE_zero
import Theorems.hex_f5.hex_66.Thm_GlobalTheory_CompanionTheory_GeoAlgInd_shiftE_succ
import Theorems.hex_2a.hex_3e.Thm_GlobalTheory_CompanionTheory_GeoAlgInd_degree_le_of_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison.Pb
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GeoAlgInd
open MvPolynomial
namespace GlobalTheory.CompanionTheory.GeoAlgInd
theorem _root_.solution {K : Type} [Field K] {d D : ℕ} {P : MvPolynomial (Fin d) K} (hD : P.totalDegree ≤ D) :
    (homogP D P).IsHomogeneous D := by
  refine IsHomogeneous.sum _ _ _ fun α hα => isHomogeneous_monomial _ ?_
  have h := degree_le_of_mem hD hα
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ, shiftE_zero]
  simp only [shiftE_succ]
  rw [← Finsupp.degree_eq_sum]
  omega
end GlobalTheory.CompanionTheory.GeoAlgInd
