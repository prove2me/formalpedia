-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisRk1.norm_infC_moduleSection
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:21:42.211417+00:00
-- url     : https://prove2.me/submissions/3a9163a7-a1ee-4dba-a2f4-d1f24cd1f33b

import Mathlib
import Definitions.hex_9c.hex_b3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_RankOneEisenstein_Theta2Integral
import Definitions.hex_66.hex_71.Def_GroundTheory_GlobalFields_TateThesis_TateThetaDecay
import Definitions.hex_a5.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormLeNormInfCModuleSectionMul
import Theorems.hex_c2.hex_71.Thm_GroundTheory_Global_infiniteModule_moduleSection
import Theorems.hex_61.hex_3a.Thm_GroundTheory_Global_mixedEmbedding_norm_toInfinite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open NumberField NumberField.mixedEmbedding IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical nonZeroDivisors Pointwise
open PositivityTheory.EisRk1 GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Adele2
  GroundTheory.Automorphic.GodementSection IdeleGroup
set_option synthInstance.maxSize 1000
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisRk1
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GlobalTheory.CompanionTheory.EisRk1
theorem _root_.solution (w : InfinitePlace K) (t : {x : ℝ // 0 < x}) :
    mixedEmbedding.norm (infC ((moduleSection w t : IdeleGroup K) : 𝔸[K])) = t := by
  have h := mixedEmbedding_norm_toInfinite (moduleSection w t)
  rw [infiniteModule_moduleSection] at h
  exact h
end GlobalTheory.CompanionTheory.EisRk1
