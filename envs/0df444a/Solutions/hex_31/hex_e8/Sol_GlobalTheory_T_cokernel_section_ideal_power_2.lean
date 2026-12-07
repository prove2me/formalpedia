-- Prove2me | solution 2 for GlobalTheory.T.cokernel_section_ideal_power
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:21:50.783314+00:00
-- url     : https://prove2.me/submissions/b587987d-4327-4f96-a9a8-cd0ac19c5609

import Mathlib
import Definitions.hex_2f.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CokernelSectionIdealPower
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_cf.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CokernelSectionIdealPowerStatement
import Theorems.hex_36.hex_36.Thm_P2M_GlobalTheory_CompanionTheory_GE_PowImage_adjMap_app_mem_range_idealPow__4a881359dc69


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X Z : Scheme.{0}} [Z.Over (Spec (.of A))] (φ : Z ⟶ X) {E : X.Modules} (S : ℕ → Subobject E) (B : Subobject ((Scheme.Modules.pullback φ).obj E)) (n : ℕ), B ⊔ powSub I _ (n + 1) = pullSys I φ E S n → ∀ (V : X.Opens), ∀ x ∈ secs (S n) V, (show Γ(cokernel B.arrow, φ ⁻¹ᵁ V) from (adjMap φ B).app V x) ∈ Set.range ((idealPowι I (cokernel B.arrow) (n + 1)).app (φ ⁻¹ᵁ V)) := by
  first | exact @GlobalTheory.CompanionTheory.GE.PowImage.adjMap_app_mem_range_idealPowι | exact GlobalTheory.CompanionTheory.GE.PowImage.adjMap_app_mem_range_idealPowι | (intros; apply GlobalTheory.CompanionTheory.GE.PowImage.adjMap_app_mem_range_idealPowι <;> assumption)
end _root_.GlobalTheory.T
