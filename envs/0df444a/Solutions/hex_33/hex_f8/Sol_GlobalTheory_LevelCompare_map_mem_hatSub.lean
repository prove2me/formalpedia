-- Prove2me | solution 1 for GlobalTheory.LevelCompare.map_mem_hatSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:17:34.961665+00:00
-- url     : https://prove2.me/submissions/79a10998-5371-405b-a197-c7512fa6fc7c

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_ee.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_RelativeGroupHatForm
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_d5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SimilitudesCorrespond
import Theorems.hex_f6.hex_85.Thm_GlobalTheory_LevelCompare_mem_of_tmul
import Theorems.hex_16.hex_61.Thm_GlobalTheory_LevelCompare_hatMul_tmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke.RelativeGroupHatForm
open scoped TensorProduct
open GlobalTheory GlobalTheory.LevelCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
variable {l l₂ : Level H}
namespace GlobalTheory.LevelCompare
theorem _root_.solution {u : Lhat D ≃ₗ[Zhat] Lhat D} (hu : ∀ c x, u (hatMul D c x) = hatMul D c (u x))
    {𝔞 : Ideal (𝓞 E)} {x : Lhat D} (hx : x ∈ hatSub D 𝔞) : u x ∈ hatSub D 𝔞 := by
  have : hatSub D 𝔞 ≤ (hatSub D 𝔞).comap u.toLinearMap := Submodule.span_le.2 (by
    rintro _ ⟨a, ha, rfl⟩
    show u (1 ⊗ₜ a) ∈ hatSub D 𝔞
    refine Submodule.smul_induction_on ha (fun c hc a _ => ?_) fun a b ha hb => ?_
    · rw [← hatMul_tmul, hu]
      refine mem_of_tmul _ _ (fun b => ?_) _
      rw [hatMul_tmul]
      exact Submodule.subset_span ⟨_, Submodule.smul_mem_smul hc trivial, rfl⟩
    · rw [TensorProduct.tmul_add, map_add]
      exact Submodule.add_mem _ ha hb)
  exact this hx
end GlobalTheory.LevelCompare
