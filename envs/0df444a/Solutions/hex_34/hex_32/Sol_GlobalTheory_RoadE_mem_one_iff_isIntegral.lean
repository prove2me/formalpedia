-- Prove2me | solution 1 for GlobalTheory.RoadE.mem_one_iff_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:23:16.747868+00:00
-- url     : https://prove2.me/submissions/0e17f610-e9db-4207-bb89-6d4bfb321b8b

import Mathlib
import Definitions.hex_db.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemPass
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasLevelStd
import Definitions.hex_64.hex_f7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModDefs
import Definitions.hex_72.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDenominatorOfAdelicLattice
import Definitions.hex_35.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOneIffIsIntegral
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_ab.hex_7c.Thm_GlobalTheory_SectionAut_mem_one
import Theorems.hex_ce.hex_72.Thm_GlobalTheory_ZH_LocThetaConv_mem_one
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
open NumberField GlobalTheory.CMVal
open GlobalTheory GlobalTheory.RoadE
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.RoadE
theorem _root_.solution (a : maximalRealSubfield E) :
    a ∈ (1 : Submodule (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) ↔ IsIntegral ℤ (a : E) := by
  rw [Submodule.mem_one]
  have e : IsIntegral ℤ (a : E) ↔ IsIntegral ℤ a :=
    isIntegral_algebraMap_iff (R := ℤ) (A := maximalRealSubfield E) (B := E) (x := a) Subtype.val_injective
  rw [e]
  exact ⟨fun ⟨b, hb⟩ => hb ▸ b.isIntegral_coe, fun h => ⟨⟨a, h⟩, rfl⟩⟩
end GlobalTheory.RoadE
