-- Prove2me | solution 1 for GlobalTheory.Dict.SumFree.loc_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:46:29.127958+00:00
-- url     : https://prove2.me/submissions/cedbc434-3c12-4726-9e44-531029efca74

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_be.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariant
import Definitions.hex_6b.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProjProjOfGood
import Definitions.hex_52.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SumMovedVacuumTranslatesEqFreeRowTestFunction
import Theorems.hex_d9.hex_28.Thm_GlobalTheory_Dict_SumFree_exists_one
import Theorems.hex_da.hex_bc.Thm_GlobalTheory_SW_RecSum_cop_mul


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
theorem _root_.solution (h : IsCoprime 𝔟 𝔪) {u : Fin r → E} (hu : u ∈ Lev.loc 𝔪 N) :
    u ∈ Lev.loc 𝔪 (𝔟 • N) := by
  obtain ⟨c, hc, -, hc'⟩ := exists_one h
  obtain ⟨s, hs, hu⟩ := hu
  exact ⟨c * s, Lev.cop_mul hc' hs, by rw [mul_smul]; exact Submodule.smul_mem_smul hc hu⟩
end GlobalTheory.Dict.SumFree
