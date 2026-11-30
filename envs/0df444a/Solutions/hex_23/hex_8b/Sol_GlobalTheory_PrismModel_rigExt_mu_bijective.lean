-- Prove2me | solution 1 for GlobalTheory.PrismModel.rigExt_mu_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:16:56.044419+00:00
-- url     : https://prove2.me/submissions/42028cc8-9b2e-4969-be94-3c7ddf44e69a

import Mathlib
import Definitions.hex_b0.hex_98.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonneAt_6d5b8d090c035a09
import Definitions.hex_0c.hex_90.Def_ReciprocityTheory_DualLattices_ExistsPrimitiveRoot
import Definitions.hex_eb.hex_a8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCobOneOfIntegral_e8a0983066bf6169
import Theorems.hex_24.hex_57.Thm_GlobalTheory_PrismModel_subsingleton_vecExt_mu
import Theorems.hex_b2.hex_38.Thm_GlobalTheory_PDivGroup_exact_rigOfOmega_rigToExt
import Theorems.hex_14.hex_87.Thm_GlobalTheory_PDivGroup_rigOfOmega_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory WittVector Ideal TensorProduct Coalgebra
open GlobalTheory GlobalTheory.PrismModel
open GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published
variable {O A : Type} [CommRing O] [CommRing A] [Bialgebra O A]
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.PrismModel
theorem _root_.solution [IsDomain O] [IsAdicComplete (span {(p : O)}) O] (hp : (p : O) ≠ 0) :
    Function.Bijective
      ((PDivGroup.mu p O).rigOfOmega ∘ₗ LinearMap.toSpanSingleton O _ (dlogT p O)) := by
  have hd := toSpanSingleton_dlogT_bijective p O
  have := subsingleton_vecExt_mu hp
  refine ⟨((PDivGroup.mu p O).rigOfOmega_injective hp).comp hd.1, fun x => ?_⟩
  obtain ⟨w, hw⟩ := ((PDivGroup.mu p O).exact_rigOfOmega_rigToExt x).1 (Subsingleton.elim _ _)
  obtain ⟨a, rfl⟩ := hd.2 w
  exact ⟨a, hw⟩
end GlobalTheory.PrismModel
