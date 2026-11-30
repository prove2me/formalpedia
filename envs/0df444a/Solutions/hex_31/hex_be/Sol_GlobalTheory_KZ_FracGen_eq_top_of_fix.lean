-- Prove2me | solution 1 for GlobalTheory.KZ.FracGen.eq_top_of_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:43:54.323374+00:00
-- url     : https://prove2.me/submissions/d61ea977-fafe-4b96-aa5a-764a174730fe

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_88.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerSlActionRowVector
import Definitions.hex_bd.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitIndexAddIntVector
import Definitions.hex_73.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerMemAdjoinJOfSlTwoIntInvariantStatement
import Definitions.hex_f1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelInvarianceImpliesCongruenceStatement
import Definitions.hex_25.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalCongruenceFunctionMemAdjoinJSiegelUnits
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.FracGen
namespace GlobalTheory.KZ.FracGen
theorem _root_.solution {E : Type} [Field E] (G : Type) [Group G] [Finite G] [MulSemiringAction G E]
    (L : Subfield E) (hL : FixedPoints.subfield G E ≤ L)
    (hfix : ∀ g : G, (∀ x ∈ L, g • x = x) → ∀ x : E, g • x = x) : L = ⊤ := by
  let L' : IntermediateField (FixedPoints.subfield G E) E :=
    { L with algebraMap_mem' := fun x => hL x.2 }
  have hb : L'.fixingSubgroup = ⊥ := by
    rw [eq_bot_iff]
    intro σ hσ
    obtain ⟨g, rfl⟩ := FixedPoints.toAlgAut_surjective G E σ
    rw [Subgroup.mem_bot]
    ext x
    have := hfix g (fun y hy => (IntermediateField.mem_fixingSubgroup_iff L' _).1 hσ y hy) x
    simpa using this
  have h := IsGalois.fixedField_fixingSubgroup L'
  rw [hb, IntermediateField.fixedField_bot] at h
  ext x
  simp only [Subfield.mem_top, iff_true]
  have hx : x ∈ L' := h ▸ IntermediateField.mem_top
  exact hx
end GlobalTheory.KZ.FracGen
