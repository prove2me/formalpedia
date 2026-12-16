-- Prove2me | solution 1 for GlobalTheory.ConjugateMultiplicity.emb_rt_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:44:08.577113+00:00
-- url     : https://prove2.me/submissions/fcf9f60d-66f0-4fc2-b5ef-3bc4ea035cc1

import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_5e.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EmbRtSq
import Theorems.hex_4f.hex_90.Thm_GlobalTheory_FullSiegel_rt_sq
import Theorems.hex_2d.hex_7a.Thm_GlobalTheory_FullSpread_rt_sq
import Theorems.hex_5e.hex_5d.Thm_GlobalTheory_TripleTheta_rt_sq
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.ConjugateMultiplicity
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E]
namespace GlobalTheory.ConjugateMultiplicity
theorem _root_.solution (H : Host E) (τ : E →+* ℂ) : (τ (H.rt : E)) ^ 2 = H.rt0 ^ 2 := by
  have h : (H.rt : E) ^ 2 = -(H.d : E) := by
    have h' := congrArg ((↑) : 𝓞 E → E) H.rt_sq
    push_cast at h'
    exact h'
  rw [← map_pow, h, map_neg, map_natCast, H.sqrt_neg_disc_sq]
end GlobalTheory.ConjugateMultiplicity
