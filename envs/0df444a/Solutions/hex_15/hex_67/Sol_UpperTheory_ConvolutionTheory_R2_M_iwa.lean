-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.R2.M.iwa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:17:41.728222+00:00
-- url     : https://prove2.me/submissions/51b48552-d658-4daf-ab64-dc0d0a635f30

import Definitions.hex_3c.hex_f9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_ContinuousEntry
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_1e.hex_ec.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_FromGL
import Definitions.hex_f7.hex_20.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_Iwa
import Theorems.hex_7f.hex_90.Thm_GroundTheory_Automorphic_Reduction_exists_adelicBorel_mul_maxCompact
import Theorems.hex_fe.hex_18.Thm_UpperTheory_ConvolutionTheory_R2_M_fromGL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix
open scoped Classical ENNReal NNReal Pointwise
open UpperTheory.ConvolutionTheory.R2
namespace UpperTheory.ConvolutionTheory.R2.M
theorem _root_.solution :
    ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F], ∀ g : G1 F, ∃ (b : A F) (a : (A F)ˣ), ∃ k ∈ KK F, g = nU b * mD a * k := by
  intro F _ _ _ g
  obtain ⟨b, hb, k, hk, e⟩ := Reduction.exists_adelicBorel_mul_maxCompact (K := F) (n := 2) (gl g)
  obtain ⟨x, a, k', hk', hg, -, -⟩ := UpperTheory.ConvolutionTheory.R2.M.fromGL F g b hb k hk e
  exact ⟨x, a, k', hk', hg⟩
end UpperTheory.ConvolutionTheory.R2.M
