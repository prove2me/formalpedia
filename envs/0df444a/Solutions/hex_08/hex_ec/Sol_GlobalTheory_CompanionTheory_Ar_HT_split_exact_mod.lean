-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HT.split_exact_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:13:40.425883+00:00
-- url     : https://prove2.me/submissions/97f1f648-4d7e-417f-8f7d-03dc3dbed1b1

import Mathlib
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_0a.hex_76.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GdSplit
import Definitions.hex_48.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjectiveSplitModuloElement
import Theorems.hex_b3.hex_6c.Thm_PositivityTheory_HtPt_Gd_split_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT
namespace GlobalTheory.CompanionTheory.Ar.HT
theorem _root_.solution : ∀ (A : Type) [CommRing A] [IsDomain A] (P₁ P₂ : Type) [AddCommGroup P₁] [Module A P₁] [Module.Finite A P₁] [Module.Projective A P₁] [AddCommGroup P₂] [Module A P₂] [Module.Finite A P₂] [Module.Projective A P₂] (N : ℕ) (a : A) (i : P₁ →ₗ[A] (Fin N → A)) (r : (Fin N → A) →ₗ[A] P₁) (q : (Fin N → A) →ₗ[A] P₂), Module.finrank A P₁ + Module.finrank A P₂ = N → (∀ w, ∃ w', r (i w) = w + a • w') → (∀ y, ∃ x y', y = q x + a • y') → (∀ w, ∃ y, q (i w) = a • y) → ∀ x, (∃ y, q x = a • y) → ∃ w x', x = i w + a • x' :=
  @PositivityTheory.HtPt.Gd.split_exact
end GlobalTheory.CompanionTheory.Ar.HT
