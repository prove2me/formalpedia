-- Prove2me | solution 1 for GlobalTheory.Dict.SumFree.ip_unitv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:33:49.522649+00:00
-- url     : https://prove2.me/submissions/25532edf-4716-428e-9ef4-86e5cc59ccc1

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_be.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariant
import Definitions.hex_6b.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProjProjOfGood
import Definitions.hex_52.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SumMovedVacuumTranslatesEqFreeRowTestFunction
import Theorems.hex_a5.hex_b7.Thm_GlobalTheory_SW_RecSum_unitv_proj
import Theorems.hex_b8.hex_64.Thm_GlobalTheory_SW_TensVac_vacua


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
variable {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} (idx : Fin g ≃ X.Ψ × Fin r) (hs : IsSympl X bas)
  (he : Even n)
include idx hs he
namespace GlobalTheory.Dict.SumFree
theorem _root_.solution {D : SW.Level X} {M : ℕ} {Λ : Lt E n} (hΛ : Λ ∈ Vset E n M) {S : Lt E r}
    (hS : SelfD X S) {v₀ : TF n g} (h0 : IsVac X bas D.w (tens (stdL E n) S) v₀) :
    ∃ a : ℝ, 0 < a ∧ projA X bas D.w (tens Λ S) v₀ =
      (a : ℂ) • unitv (projA X bas D.w (tens Λ S) v₀) := by
  obtain ⟨v, hv⟩ := (TensVac.vacua E r X g bas idx n hs he D.w D.w_int D.w_tr S hS M Λ hΛ).1
  obtain ⟨h1, h2⟩ := unitv_proj idx hs he hΛ hS h0 hv
  refine ⟨‖SW.ip v₀ v‖, norm_pos_iff.2 h1, ?_⟩
  have h3 : ((‖SW.ip v₀ v‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h1
  rw [h2, smul_smul, mul_div_cancel₀ _ h3]
  exact (TensVac.vacua E r X g bas idx n hs he D.w D.w_int D.w_tr S hS M Λ hΛ).2.2.1 v₀ h0.1 v hv
end GlobalTheory.Dict.SumFree
