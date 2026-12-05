-- Prove2me | solution 1 for GlobalTheory.T.ideal_power_subobject_sections
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T22:52:46.62825+00:00
-- url     : https://prove2.me/submissions/7611c58e-a44a-4cdc-b32e-37648d2c540e

import Mathlib
import Definitions.hex_ce.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerSubobjectSections
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_ff.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerSubobjectSectionsStatement
import Theorems.hex_eb.hex_0f.Thm_GlobalTheory_CompanionTheory_GE_secs_powSub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{0}} [X.Over (Spec (.of A))] (E : X.Modules), E.IsQuasicoherent → ∀ (n : ℕ) (V : X.Opens), IsAffineOpen V → secs (powSub I E n) V = ((Ideal.map (toFunctions (A := A) V) (I ^ n) • ⊤ : Submodule Γ(X, V) Γ(E, V)) : Set Γ(E, V)) := by
  first | exact @GlobalTheory.CompanionTheory.GE.secs_powSub | exact GlobalTheory.CompanionTheory.GE.secs_powSub | (intros; apply GlobalTheory.CompanionTheory.GE.secs_powSub <;> assumption)
end _root_.GlobalTheory.T
