-- Prove2me | solution 1 for GlobalTheory.SW.Lev.loc_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:21:43.312802+00:00
-- url     : https://prove2.me/submissions/ad8dc7d5-117d-46d2-aa5e-3e16b4bb5567

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_08.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsIntMulIntegral
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (omegaStd)
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.Lev
variable {O : Type} [CommRing O] {𝔞 𝔟 : Ideal O} {s t : O}
variable {M : Type} [AddCommGroup M] [Module O M]
namespace GlobalTheory.SW.Lev
theorem _root_.solution {L : Submodule O M} {v : M} (hs : IsCoprime (Ideal.span {s}) 𝔞)
    (h : s • v ∈ loc 𝔞 L) : v ∈ loc 𝔞 L := by
  obtain ⟨t, ht, hv⟩ := h
  exact ⟨t * s, cop_mul ht hs, by rwa [mul_smul]⟩
end GlobalTheory.SW.Lev
