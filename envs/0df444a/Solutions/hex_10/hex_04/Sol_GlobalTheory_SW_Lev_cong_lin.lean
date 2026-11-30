-- Prove2me | solution 1 for GlobalTheory.SW.Lev.cong_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T15:46:40.65316+00:00
-- url     : https://prove2.me/submissions/89eb6d9e-09ae-411b-a065-1448cfba93b8

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_08.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsIntMulIntegral
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Theorems.hex_85.hex_50.Thm_GlobalTheory_SW_Lev_smul_map_mem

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
variable (D : Level X)
namespace GlobalTheory.SW.Lev
theorem _root_.solution {𝔪 : Ideal (𝓞 E)} {γ : GL (Fin r) E} {s : 𝓞 E}
    (hs : IsCoprime (Ideal.span {s}) 𝔪) (h : ∀ v ∈ X.Λ, s • lin γ v ∈ X.Λ) {u v : Fin r → E}
    (H : Cong X 𝔪 u v) : Cong X 𝔪 (lin γ u) (lin γ v) := by
  obtain ⟨t, ht, H⟩ := H
  refine ⟨s * t, cop_mul hs ht, ?_⟩
  rw [← map_sub, mul_smul, ← map_smul]
  exact smul_map_mem _ h H
end GlobalTheory.SW.Lev
