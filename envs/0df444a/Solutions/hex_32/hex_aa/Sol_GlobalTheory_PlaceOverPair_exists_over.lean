-- Prove2me | solution 1 for GlobalTheory.PlaceOverPair.exists_over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T22:35:17.066159+00:00
-- url     : https://prove2.me/submissions/e4485605-e3e0-41c9-9f25-42a9d48f21f5

import Mathlib
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_d8.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderSmulOfFix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host Formalism.FrobeniusOrbits
open scoped Pointwise
open GlobalTheory GlobalTheory.PlaceOverPair
namespace GlobalTheory.PlaceOverPair
theorem _root_.solution {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra K E]
    (v : HeightOneSpectrum (𝓞 K)) : ∃ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 K) = v := by
  haveI := v.isMaximal
  obtain ⟨Q, hQ, hl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) v.asIdeal
  exact ⟨⟨Q, hQ.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩, HeightOneSpectrum.ext hl.over.symm⟩
end GlobalTheory.PlaceOverPair
