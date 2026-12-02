-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_LocalBranchedCovering_isolated_of_finite_faf262020cf8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:14:42.572932+00:00
-- url     : https://prove2.me/submissions/4ceb6df3-ab38-4b12-9569-f94b28347890

import Mathlib
import Definitions.hex_ea.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StLocalBranchedCovering
import Definitions.hex_a1.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StDiscriminantSheetCover
import Definitions.hex_02.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StIsolatedFibreOpen
import Definitions.hex_88.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PLinearNoetherNormalization
import Definitions.hex_0b.hex_3a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PBranchOffHypersurface
import Definitions.hex_e3.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PManifoldZerosComplementConnected
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IrreducibleConnected_BasicOpenSteps
import Definitions.hex_0a.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PLocalBranchedCovering

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets
open MvPolynomial Topology Matrix
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets.LocalBranchedCovering
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets.LocalBranchedCovering
theorem _root_.solution {E : Type*} [TopologicalSpace E] [T1Space E] {F : Set E} (hF : F.Finite) (z : E) :
    ∃ N ∈ 𝓝 z, ∀ z' ∈ N, z' ∈ F → z' = z := by
  refine ⟨(F \ {z})ᶜ, (hF.subset Set.sdiff_subset).isClosed.compl_mem_nhds (fun h => h.2 rfl),
    fun z' h1 h2 => ?_⟩
  by_contra hne
  exact h1 ⟨h2, hne⟩
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets.LocalBranchedCovering
