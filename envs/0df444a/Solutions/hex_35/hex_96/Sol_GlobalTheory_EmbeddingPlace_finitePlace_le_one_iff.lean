-- Prove2me | solution 1 for GlobalTheory.EmbeddingPlace.finitePlace_le_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T21:25:36.936936+00:00
-- url     : https://prove2.me/submissions/7b159a24-6983-43e2-9f25-4db92a361094

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_aa.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPlaceOfValuationRing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions
open GlobalTheory GlobalTheory.EmbeddingPlace
open NumberField IsDedekindDomain
namespace GlobalTheory.EmbeddingPlace
namespace _root_.GlobalTheory.EmbeddingPlace
theorem _root_.solution {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    FinitePlace.mk v x ≤ 1 ↔ v.valuation K x ≤ 1 := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding, NumberField.HeightOneSpectrum.adicAbv_def,
    NNReal.coe_le_one]
  exact WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)
end _root_.GlobalTheory.EmbeddingPlace
end GlobalTheory.EmbeddingPlace
