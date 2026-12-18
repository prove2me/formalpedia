-- Prove2me | solution 1 for GlobalTheory.T.exists_free_submodule_finite_index_numberField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T01:27:09.383492+00:00
-- url     : https://prove2.me/submissions/adf9fe41-a233-42f8-8555-d44b7efd7656

import Mathlib
import Definitions.hex_0b.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFreeSubmoduleFiniteIndexNumberField
import Mathlib
import Definitions.hex_9a.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemBalBil
import Definitions.hex_cb.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFreeSubmoduleFiniteIndexNumberFieldStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_49.hex_39.Thm_GlobalTheory_latt_free_sub_full_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PolFan
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Free ℤ X] [Module.Finite ℤ X], ∃ (f : (Fin (Module.finrank (𝓞 E) X) → 𝓞 E) →ₗ[𝓞 E] X) (m : ℕ), 0 < m ∧ Function.Injective f ∧ ∀ x : X, m • x ∈ LinearMap.range f := by
  first | exact @GlobalTheory.latt_free_sub_full_rank | exact GlobalTheory.latt_free_sub_full_rank | (intros; apply GlobalTheory.latt_free_sub_full_rank <;> assumption)
end _root_.GlobalTheory.T
