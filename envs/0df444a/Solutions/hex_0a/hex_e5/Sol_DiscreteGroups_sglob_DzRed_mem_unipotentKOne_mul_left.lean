-- Prove2me | solution 1 for DiscreteGroups.sglob.DzRed.mem_unipotentKOne_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T03:19:37.10375+00:00
-- url     : https://prove2.me/submissions/6420355a-cf1d-45de-aeb1-0881fec871aa

import Mathlib
import Definitions.hex_3c.hex_81.Def_Development_DiscreteGroups_GlobalIrreducibility_DzIsoKO
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_11.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasExponentZeroIff_7c7b69a025385da3
import Definitions.hex_16.hex_11.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedInt
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.GLp GlobalTheory.GLq GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocLanglands
open scoped Pointwise
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzRed
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
local notation "NK₁[" k ", " m "]" =>
  ((unipB k (Fin m) : Set (GL (Fin m) k)) * (KOne k (Fin m) : Set (GL (Fin m) k)))
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}
namespace DiscreteGroups.sglob.DzRed
theorem _root_.solution {u x : GL (Fin m) k} (hu : u ∈ unipB k (Fin m)) :
    u * x ∈ NK₁[k, m] ↔ x ∈ NK₁[k, m] := by
  constructor
  · intro h
    obtain ⟨a, ha, b, hb, e⟩ := Set.mem_mul.1 h
    refine Set.mem_mul.2 ⟨u⁻¹ * a, (unipB k (Fin m)).mul_mem ((unipB k (Fin m)).inv_mem hu) ha, b, hb, ?_⟩
    rw [mul_assoc, e, inv_mul_cancel_left]
  · intro h
    obtain ⟨a, ha, b, hb, e⟩ := Set.mem_mul.1 h
    refine Set.mem_mul.2 ⟨u * a, (unipB k (Fin m)).mul_mem hu ha, b, hb, ?_⟩
    rw [mul_assoc, e]
end DiscreteGroups.sglob.DzRed
