-- Prove2me | solution 1 for DiscreteGroups.sglob.DzRed.unipB_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:09:23.694875+00:00
-- url     : https://prove2.me/submissions/f34c540f-07bc-47c0-8857-fa101e0a467a

import Mathlib
import Definitions.hex_3c.hex_81.Def_Development_DiscreteGroups_GlobalIrreducibility_DzIsoKO
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_11.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasExponentZeroIff_7c7b69a025385da3
import Definitions.hex_16.hex_11.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedInt
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_90.hex_3c.Thm_GlobalTheory_SmGL_mem_unipB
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
variable {m : ℕ}
namespace DiscreteGroups.sglob.DzRed
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {x : GL (Fin m) R}
    (hx : x ∈ unipB R (Fin m)) : Matrix.GeneralLinearGroup.map f x ∈ unipB S (Fin m) := by
  rw [mem_unipB] at hx ⊢
  refine ⟨fun a b hab => ?_, fun a => ?_⟩
  · show f ((x : Matrix (Fin m) (Fin m) R) a b) = 0
    rw [hx.1 a b hab, map_zero]
  · show f ((x : Matrix (Fin m) (Fin m) R) a a) = 1
    rw [hx.2 a, map_one]
end DiscreteGroups.sglob.DzRed
