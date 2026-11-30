-- Prove2me | solution 1 for GlobalTheory.DetIdeal.mem_Ln_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:34:06.557828+00:00
-- url     : https://prove2.me/submissions/87ee6d9e-a47e-4c2e-9718-5791b9b0c496

import Mathlib
import Definitions.hex_8c.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IntMIffInt
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_6c.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ThetaSpanAdjoint
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_92.hex_21.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIndexIdeal
import Definitions.hex_e4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DetIdealSelfDualLatticeAndInterStandard
import Theorems.hex_c7.hex_16.Thm_GlobalTheory_DetIdeal_single_mem_std
import Theorems.hex_cf.hex_18.Thm_GlobalTheory_BetaEx_mem_std


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DetIdeal
open NumberField Formalism.L2.Pj GlobalTheory.BetaEx
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable [IsCMField E]
namespace GlobalTheory.DetIdeal
theorem _root_.solution (Λ : GenLat E n) (hΛ : Λ.Unimod) (v : Fin n → E) :
    v ∈ Λ.Ln ↔ (fun j => IsCMField.complexConj E (v j)) ∈ bdual (stdLat E n ⊔ Λ.La) := by
  constructor
  · rintro ⟨h1, h2⟩ w hw
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hw
    rw [dotProduct_add]
    refine add_mem (Submodule.sum_mem _ fun j _ => ?_) (Submodule.mem_one.2 ((hΛ v).1 h1 b hb))
    obtain ⟨x, hx⟩ := (mem_std _).1 h2 j
    obtain ⟨y, hy⟩ := (mem_std _).1 ha j
    refine Submodule.mem_one.2 ⟨IsCMField.ringOfIntegersComplexConj E x * y, ?_⟩
    change _ = IsCMField.complexConj E (v j) * a j
    rw [← hx, ← hy, ← IsCMField.coe_ringOfIntegersComplexConj, map_mul]
  · intro h
    refine ⟨(hΛ v).2 fun w hw => Submodule.mem_one.1 (h w (Submodule.mem_sup_right hw)), (mem_std _).2 fun j => ?_⟩
    obtain ⟨b, hb⟩ := Submodule.mem_one.1 (h _ (Submodule.mem_sup_left (single_mem_std j)))
    rw [dotProduct_single, mul_one] at hb
    refine ⟨IsCMField.ringOfIntegersComplexConj E b, ?_⟩
    rw [IsCMField.coe_ringOfIntegersComplexConj]
    change IsCMField.complexConj E (algebraMap (𝓞 E) E b) = _
    rw [hb, IsCMField.complexConj_apply_apply]
end GlobalTheory.DetIdeal
