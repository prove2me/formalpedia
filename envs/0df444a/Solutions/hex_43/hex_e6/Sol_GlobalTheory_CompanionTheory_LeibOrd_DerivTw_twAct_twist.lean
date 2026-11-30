-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeibOrd.DerivTw.twAct_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:25:26.717415+00:00
-- url     : https://prove2.me/submissions/a514bdc0-39d7-41e8-a98d-865aa24ece23

import Mathlib
import Definitions.hex_7a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonOfGiso
import Definitions.hex_ca.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeTwistedIso
import Theorems.hex_39.hex_e8.Thm_GlobalTheory_CompanionTheory_LeibOrd_DerivTw_twKer_twist
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibOrd GlobalTheory.CompanionTheory.LeibOrd.DerivTw
variable {G M V W : Type} [Group G] [Group M] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.CompanionTheory.LeibOrd.DerivTw
theorem _root_.solution (ρ : Representation ℂ G V) (N : Subgroup G) (θ : N →* ℂˣ) (s : M →* G)
    (hs : ∀ (m : M) (n : N), ∃ h : s m * (n : G) * (s m)⁻¹ ∈ N, θ ⟨_, h⟩ = θ n) (χ : G →* ℂˣ) (χ' : M →* ℂˣ)
    (hN : ∀ n : N, χ n = 1) (hχ : ∀ m, χ (s m) = χ' m) :
    Nonempty ((twAct (twist ρ χ) N θ s hs).Equiv (twist (twAct ρ N θ s hs) χ')) := by
  refine ⟨Representation.Equiv.mk (Submodule.quotEquivOfEq (twKer (twist ρ χ) N θ) (twKer ρ N θ) (twKer_twist ρ N θ χ hN)) fun x => ?_⟩
  refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
  show Submodule.Quotient.mk (p := twKer ρ N θ) ((χ (s x) : ℂ) • ρ (s x) v) =
    (χ' x : ℂ) • Submodule.Quotient.mk (p := twKer ρ N θ) (ρ (s x) v)
  rw [hχ]
  rfl
end GlobalTheory.CompanionTheory.LeibOrd.DerivTw
