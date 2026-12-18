-- Prove2me | solution 1 for GlobalTheory.T.teichmuller_extension_of_scalars
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:53:19.482043+00:00
-- url     : https://prove2.me/submissions/e08576e6-847f-4399-b86f-bcf2ee940ec0

import Mathlib
import Definitions.hex_3c.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TeichmullerExtensionOfScalars
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_1e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TeichmullerExtensionOfScalarsStatement
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_87.hex_3f.Thm_GlobalTheory_RingChain_exists_isFrobLin_twist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.RingChain
open scoped TensorProduct Pointwise ChangeOfRings
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p k : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (g : R) (u : Rˣ) (s : R →+* R ⧸ Ideal.span {g}), (p : R) ∣ g ^ p ^ k → (∀ r : R, ∃ x : R, s r = Ideal.Quotient.mk _ x ∧ x ^ p ^ k - r ∈ Ideal.span {(p : R)}) → ∀ (P M : Type) [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M] (lam : P →+ M) (e : (ModuleCat.extendScalars s).obj (ModuleCat.of R P) ≃+ M), (∀ (r : R) (y : P), e ((Ideal.Quotient.mk _ r : R ⧸ Ideal.span {g}) ⊗ₜ[R, s] y) = r • lam y) → ∃ κ : M →+ P ⧸ (p : R) • (⊤ : Submodule R P), (∀ y, κ (lam y) = Submodule.Quotient.mk ((u : R) • y)) ∧ IsFrobLin R p (p ^ k) κ := by
  first | exact @GlobalTheory.RingChain.exists_isFrobLin_twist | exact GlobalTheory.RingChain.exists_isFrobLin_twist | (intros; apply GlobalTheory.RingChain.exists_isFrobLin_twist <;> assumption)
end _root_.GlobalTheory.T
