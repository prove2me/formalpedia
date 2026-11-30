-- Prove2me | solution 1 for GlobalTheory.Dict.SumFree.loc_tens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:49:49.948881+00:00
-- url     : https://prove2.me/submissions/febaabd8-fea8-4fb4-89d0-d628d7dc9c9a

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_be.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariant
import Definitions.hex_6b.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProjProjOfGood
import Definitions.hex_52.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SumMovedVacuumTranslatesEqFreeRowTestFunction
import Theorems.hex_da.hex_bc.Thm_GlobalTheory_SW_RecSum_cop_mul
import Theorems.hex_d7.hex_81.Thm_GlobalTheory_SW_RecSum_ctr_smul
import Theorems.hex_f3.hex_19.Thm_GlobalTheory_SW_RecSum_mul_smul_mem
import Theorems.hex_88.hex_78.Thm_GlobalTheory_SW_TensLat_mem_tens_iff
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4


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
namespace GlobalTheory.Dict.SumFree
theorem _root_.solution (hΛ : Λ ∈ Vset E n M) (hM : (M : 𝓞 E) ∈ 𝔪) (hN : Near X 𝔪 N)
    (hk : ∀ k, y k ∈ Lev.loc 𝔪 (𝔟 • X.Λ)) :
    ∃ s : 𝓞 E, IsCoprime (Ideal.span {s}) 𝔪 ∧ (s : E) • y ∈ tens Λ (𝔟 • N) := by
  obtain ⟨s, hs, h⟩ := what₂ (r := r) hΛ hM
  obtain ⟨t, ht, -, h1⟩ := hN
  choose p hp hq using hk
  have hP : IsCoprime (Ideal.span {∏ k, p k}) 𝔪 := by
    rw [← Ideal.prod_span_singleton]
    exact IsCoprime.prod_left fun k _ => hp k
  refine ⟨t * (s * ∏ k, p k), cop_mul ht (cop_mul hs hP), (mem_tens_iff hΛ _ _).2 fun w hw => ?_⟩
  have h2 := (h (𝔟 • X.Λ) (((∏ k, p k : 𝓞 E) : E) • y)).2 (fun k => by
    change (∏ k, p k) • y k ∈ _
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k), mul_smul]
    exact Submodule.smul_mem _ _ (hq k)) w hw
  rw [ctr_smul] at h2 ⊢
  change (t * (s * ∏ k, p k)) • ctr y w ∈ _
  rw [mul_smul, mul_smul]
  exact mul_smul_mem h1 𝔟 h2
end GlobalTheory.Dict.SumFree
