-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.smallSections_upper_of_use
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:31:29.121518+00:00
-- url     : https://prove2.me/submissions/f2eb8f2d-801b-4998-a135-9fad837aefca

import Mathlib
import Definitions.hex_1e.hex_db.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_HilbertSamuelApplications_SmallGeneratedCountUpperOfUse
import Definitions.hex_84.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HilbertSamuelG7sOfStatements
import Definitions.hex_fa.hex_a7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_HilbertSamuelApplications_SmallSectionsUpperOfUse
import Theorems.hex_d2.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_Giv_degreeGeneric_of_degree
import Theorems.hex_8c.hex_05.Thm_GlobalTheory_CompanionTheory_Ar_Giv_degree_of_system
import Theorems.hex_63.hex_6c.Thm_GlobalTheory_T_embedding_pieces_of_intersection_and_resolution
import Theorems.hex_fb.hex_3f.Thm_P2M_GlobalTheory_T_packing__7035a89c5d2c
import Theorems.hex_f9.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeNefDual_proof_9a95d450165e
import Theorems.hex_f1.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_proof_b2c9ea2c170a
import Theorems.hex_d3.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NonvanishingDense_full_2bef73e25aa8
import Theorems.hex_68.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwistIntersectionAnyDegree_proof_ecc15e9fc89c
import Theorems.hex_26.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwistMetric_proof_f53476e52f1d
import Theorems.hex_6f.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_UnitApprox_proof_4d9665342e8d
import Theorems.hex_fe.hex_13.Thm_PositivityTheory_MbHsUse_HSUse_g7p
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
theorem solution :
    ReciprocityTheory.ChartRestriction.G.Geo.ArithIntersectionSystemStatement → PositivityTheory.MbHsUse.HSUse →
      ReciprocityTheory.ChartRestriction.G.Geo.ResK.ResKStatement → ArithmeticHilbertSamuelUpperBoundNumberField := by
  intro hAIS hU hRes
  have hDG : GroundTheory.Heights₂.Heights.Inter.DegreeGeneric.Statement :=
    degreeGeneric_of_degree (degree_of_system hAIS)
  have a0 := GroundTheory.Heights₂.Heights.HilbertSamuel.TwistIntersectionAnyDegree.proof (GlobalTheory.T.embedding_pieces_of_intersection_and_resolution hAIS hRes) hDG
  have a1 := GroundTheory.Heights₂.Heights.HilbertSamuel.TwistMetric.proof
    GroundTheory.Heights₂.Heights.HilbertSamuel.EmbeddingWeight.proof a0
  exact GroundTheory.Heights₂.Heights.HilbertSamuel.ArithmeticVolumeNefDual.proof hU.g7p GlobalTheory.T.packing'
    GroundTheory.Heights₂.Heights.HilbertSamuel.UnitApprox.proof
    GroundTheory.Heights₂.Heights.HilbertSamuel.NonvanishingDense.full a1
