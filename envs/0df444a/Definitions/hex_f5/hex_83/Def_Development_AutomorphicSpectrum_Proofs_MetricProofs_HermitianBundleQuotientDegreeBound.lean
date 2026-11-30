-- Prove2me | Definitions.hex_f5.hex_83.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HermitianBundleQuotientDegreeBound
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_HermitianBundleQuotientDegreeBound
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T09:48:34.458617+00:00
-- url     : https://prove2.me/theorems/f583aebf-bcaf-562e-bfcc-7457fefdc5cc
-- title:
--   Hermitian Bundle Quotient Degree Bound
-- statement:
--   Definitions and structural lemmas for Hermitian Bundle Quotient Degree Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HermitianBundleQuotientDegreeBound.lean

import Mathlib
import Definitions.hex_6d.hex_51.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsOrthFull
import Definitions.hex_8c.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PExactSequence
import Definitions.hex_ed.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeExact
import Definitions.hex_15.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_Slopes
import Definitions.hex_c9.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SlopeBoundComparableMetricStatement
import Definitions.hex_c7.hex_41.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NormalizedDegreeFullRankSublatticeStatement
import Definitions.hex_2d.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NormalizedDegreeBoundedMapStatement
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Heights₂.Heights NumberField TensorProduct ComplexAt GlobalTheory.CompanionTheory.Ar Matrix
open scoped BigOperators ComplexOrder
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.PtBoundary
variable {K : Type} [Field K] [NumberField K]
def barMap (E E' : HermitianBundle.{0} K) (P : Submodule (𝓞 K) E.carrier) (hP : E.Saturated P)
    (q : E.carrier →ₗ[𝓞 K] E'.carrier) (hq : P ≤ LinearMap.ker q) :
    (E.quot P hP).carrier →ₗ[𝓞 K] E'.carrier :=
  P.liftQ q hq
end GlobalTheory.CompanionTheory.Ar.PtBoundary
end


