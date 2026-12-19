-- Prove2me | Definitions.hex_76.hex_d8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_SplitMatch
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_SplitMatch
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T02:40:48.200604+00:00
-- url     : https://prove2.me/theorems/76d890c2-798e-5e7d-adaf-e80c0948c335
-- title:
--   Split Match
-- statement:
--   Definitions and structural lemmas for Split Match, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TraceSplitting/SplitMatch.lean

import Mathlib
import Definitions.hex_57.hex_83.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_SplitStable
import Definitions.hex_4a.hex_21.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_MatchProd
import Definitions.hex_22.hex_97.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_SplitLoc
import Definitions.hex_eb.hex_84.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_MatchOne
import Definitions.hex_f8.hex_99.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_QuotLin
import Theorems.hex_5e.hex_6f.Thm_Formalism_FourierDecayAlt_P_LEx1_L1
import Theorems.hex_ff.hex_81.Thm_Formalism_FourierDecayAlt_P_LEx2_L1
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Global GroundTheory.Global.SemiLocal
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.L1
namespace UpperTheory.ConvolutionTheory.T
section Vol
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] (U : Subgroup G)
end Vol
section Scale
variable {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] [TopologicalSpace R]
  [MeasurableSpace (GL (Fin n) R)] [MeasurableSpace (GL (Fin n) S)]
end Scale
end UpperTheory.ConvolutionTheory.T


