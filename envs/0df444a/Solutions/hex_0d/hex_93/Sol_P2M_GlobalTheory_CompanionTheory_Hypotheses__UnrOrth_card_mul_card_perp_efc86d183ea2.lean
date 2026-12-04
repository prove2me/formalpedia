-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_card_mul_card_perp_efc86d183ea2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T11:59:36.070489+00:00
-- url     : https://prove2.me/submissions/1108de30-4401-4f7c-a1cd-50253a33f437

import Mathlib
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_75.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardDualZmodModuleEqCard
import Definitions.hex_39.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedDualEvalBidualApply
import Definitions.hex_ab.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ContinuousCompOfIsOpenKer
import Theorems.hex_22.hex_cc.Thm_GlobalTheory_ZModDual_card_dual_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.Gal Representation
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.UnrOrth
namespace GlobalTheory.CompanionTheory.Hypotheses₂.UnrOrth
theorem _root_.solution (n : ℕ) [NeZero n] {Q P : Type} [AddCommGroup Q] [Module (ZMod n) Q]
    [AddCommGroup P] [Module (ZMod n) P] [Finite P]
    (B : Q →ₗ[ZMod n] Module.Dual (ZMod n) P) (hB : Function.Bijective B)
    (U : Submodule (ZMod n) P) :
    Nat.card U * Nat.card (U.dualAnnihilator.comap B) = Nat.card P := by
  let e : Q ≃ₗ[ZMod n] Module.Dual (ZMod n) P := LinearEquiv.ofBijective B hB
  have h1 : Nat.card (U.dualAnnihilator.comap B) = Nat.card U.dualAnnihilator := by
    refine Nat.card_congr (Equiv.subtypeEquiv e.toEquiv fun y => ?_)
    rfl
  have h2 : Nat.card U.dualAnnihilator = Nat.card (P ⧸ U) := by
    have : Finite (P ⧸ U) := Finite.of_surjective _ (Submodule.mkQ_surjective U)
    rw [← Nat.card_congr (Submodule.dualQuotEquivDualAnnihilator U).toEquiv]
    exact GlobalTheory.ZModDual.card_dual_eq n (P ⧸ U)
  rw [h1, h2]
  exact (Submodule.card_eq_card_quotient_mul_card U).symm
end GlobalTheory.CompanionTheory.Hypotheses₂.UnrOrth
