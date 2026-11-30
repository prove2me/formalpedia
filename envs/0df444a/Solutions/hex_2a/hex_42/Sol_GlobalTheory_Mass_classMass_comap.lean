-- Prove2me | solution 1 for GlobalTheory.Mass.classMass_comap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:52:22.78305+00:00
-- url     : https://prove2.me/submissions/201b54d1-1c1d-4e75-aafd-bdcee74b6a07

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCompactLatticeStabilizerBoundedReal
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Theorems.hex_60.hex_51.Thm_GlobalTheory_Mass_classMass_eq_finsum_out
import Theorems.hex_0c.hex_c4.Thm_GlobalTheory_Mass_bijective_classMap
import Theorems.hex_80.hex_e9.Thm_GlobalTheory_Mass_nonempty_stabAt_equiv
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG
open GlobalTheory GlobalTheory.Mass
variable {G : Type} [Group G]
variable {Γ K K' : Subgroup G}
variable {G' : Type} [Group G'] (π : G →* G') (Γ : Subgroup G) (L : Subgroup G')
namespace GlobalTheory.Mass
theorem _root_.solution (hπ : Function.Surjective π) (hΓ : Set.InjOn π Γ) :
    classMass Γ (L.comap π) = classMass (Γ.map π) L := by
  rw [classMass_eq_finsum_out, classMass, ← finsum_comp _ (bijective_classMap π Γ L hπ)]
  refine finsum_congr fun c => ?_
  obtain ⟨e⟩ := nonempty_stabAt_equiv π Γ L hΓ c.out
  rw [stabOrder_mk, Nat.card_congr e]
end GlobalTheory.Mass
