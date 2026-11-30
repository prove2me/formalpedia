-- Prove2me | solution 1 for GroundTheory.LocalField.hasHerbrandQuotient_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T00:35:09.321006+00:00
-- url     : https://prove2.me/submissions/b6b40b29-31da-42d5-bddf-4320d00e512e

import Mathlib
import Definitions.hex_8d.hex_5b.Def_GroundTheory_TateCohomology_HerbrandAbstract
import Definitions.hex_63.hex_35.Def_GroundTheory_GlobalFields_HerbrandQuotients_CycTate
import Definitions.hex_54.hex_47.Def_GroundTheory_LocalFields_CompleteTrivial
import Definitions.hex_eb.hex_6e.Def_GroundTheory_LocalFields_HerbrandCyclic
import Theorems.hex_c7.hex_fa.Thm_GroundTheory_LocalField_natCard_tateZero_eq
import Theorems.hex_35.hex_30.Thm_GroundTheory_LocalField_natCard_tateNegOne_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
section
namespace GroundTheory.LocalField
open GroundTheory.GroupCoh GroundTheory.Global
variable {G M : Type*} [Group G] [Fintype G] [CommGroup M] [MulDistribMulAction G M]
variable {σ : G}
private theorem finite_iff_natCard_ne_zero {X : Type*} [Nonempty X] :
    Finite X ↔ Nat.card X ≠ 0 := by
  rw [Nat.card_ne_zero]
  exact ⟨fun h => ⟨inferInstance, h⟩, fun h => h.2⟩
section Injective
variable {N : Type*} [CommGroup N] [MulDistribMulAction G N]
end Injective
end GroundTheory.LocalField
end

set_option autoImplicit false
open GroundTheory GroundTheory.LocalField
open GroundTheory.GroupCoh GroundTheory.Global
variable {G M : Type*} [Group G] [Fintype G] [CommGroup M] [MulDistribMulAction G M]
variable {σ : G}
namespace GroundTheory.LocalField
theorem _root_.solution (hσ : ∀ g, g ∈ Subgroup.zpowers σ) :
    HasHerbrandQuotient (cycSubOne (Representation.ofMulDistribMulAction G M) σ)
        (cycNorm (Representation.ofMulDistribMulAction G M)) ↔
      Finite (TateZero G M) ∧ Finite (TateNegOne G M) := by
  rw [HasHerbrandQuotient, finite_iff_natCard_ne_zero, finite_iff_natCard_ne_zero,
    finite_iff_natCard_ne_zero (X := TateZero G M), finite_iff_natCard_ne_zero (X := TateNegOne G M),
    natCard_tateZero_eq hσ, natCard_tateNegOne_eq hσ]
end GroundTheory.LocalField
