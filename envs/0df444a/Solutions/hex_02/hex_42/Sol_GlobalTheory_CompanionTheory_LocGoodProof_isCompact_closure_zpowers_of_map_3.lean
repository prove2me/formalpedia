-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.LocGoodProof.isCompact_closure_zpowers_of_map
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-06T03:17:08.28689+00:00
-- url     : https://prove2.me/submissions/3df47423-34b6-49f3-b1b2-b5f3a1882726

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_12.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularTwistedOrbitLocalFiniteness
import Definitions.hex_07.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfIsCompactClosureZpowersStatement
import Definitions.hex_a3.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedOfIsIntegralStatement
import Definitions.hex_22.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactGLBoundedEntriesCompletionFinitePlaceStatement
import Definitions.hex_64.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedCentralizerIsNormOneTorus
import Definitions.hex_a8.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerLocalUnitaryCommOfSeparable
import Definitions.hex_5b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTwistContinuousInvolutionIntegralProperties
import Definitions.hex_47.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGoodReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host
open GlobalTheory.BCT
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocGoodProof
variable {G G' : Type} [Group G] [Group G']
variable [TopologicalSpace G] [TopologicalSpace G']
theorem solution [T2Space G'] (φ : G →* G') (hφ : Continuous φ) (t : G)
    (ht : IsCompact (closure (Subgroup.zpowers t : Set G))) :
    IsCompact (closure (Subgroup.zpowers (φ t) : Set G')) := by
  have hc := ht.image hφ
  refine hc.of_isClosed_subset isClosed_closure (closure_minimal ?_ hc.isClosed)
  intro z hz
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
  exact ⟨t ^ n, subset_closure (Subgroup.mem_zpowers_iff.mpr ⟨n, rfl⟩), by simp⟩
