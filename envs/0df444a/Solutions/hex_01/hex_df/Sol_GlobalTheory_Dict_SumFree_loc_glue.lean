-- Prove2me | solution 1 for GlobalTheory.Dict.SumFree.loc_glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:39:38.685133+00:00
-- url     : https://prove2.me/submissions/465a4efe-8f80-49a7-a132-7cd8e6083e69

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_be.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariant
import Definitions.hex_6b.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProjProjOfGood
import Definitions.hex_52.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SumMovedVacuumTranslatesEqFreeRowTestFunction
import Theorems.hex_be.hex_30.Thm_GlobalTheory_SW_Lev_cop_glue


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.Dict
open scoped ComplexConjugate Real Classical
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.SumFree
open GlobalTheory.SW.TensLat GlobalTheory.SW.RecSum
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
variable {M : ℕ} {Λ Λ₁ Λ₂ : Lt E n} {𝔪 𝔞 𝔟 : Ideal (𝓞 E)} {N : Lt E r}
  {y : Matrix (Fin n) (Fin r) E}
omit [IsCMField E]
namespace GlobalTheory.Dict.SumFree
theorem _root_.solution (h : IsCoprime 𝔞 𝔟) {u : Fin r → E} (hu : u ∈ Lev.loc 𝔞 N)
    (hu' : u ∈ Lev.loc 𝔟 N) : u ∈ Lev.loc (𝔞 * 𝔟) N := by
  obtain ⟨s, hs, hu⟩ := hu
  obtain ⟨t, ht, hu'⟩ := hu'
  obtain ⟨a, b, hab⟩ := Lev.cop_glue h hs ht
  refine ⟨_, hab, ?_⟩
  rw [add_smul, mul_smul, mul_smul]
  exact add_mem (N.smul_mem _ hu) (N.smul_mem _ hu')
end GlobalTheory.Dict.SumFree
