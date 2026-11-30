-- Prove2me | Definitions.hex_ab.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaZeroOneLowerVanish
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaZeroOneLowerVanish
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T12:54:18.402276+00:00
-- url     : https://prove2.me/theorems/abfb141c-6a97-5506-a738-e21bc7179aeb
-- title:
--   Theta Zero One Lower Vanish
-- statement:
--   Definitions and structural lemmas for Theta Zero One Lower Vanish, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaZeroOneLowerVanish.lean

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero


set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
open Filter Topology
noncomputable section
namespace GlobalTheory.Proof.theta_zero_one_lower_vanish
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {n : ℕ}
def lowerZero (n : ℕ) (i : Fin n) : Submodule ℂ (Fin n → ℂ) where
  carrier := {v | ∀ a, i < a → v a = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {u v} hu hv a h => by simp [hu a h, hv a h]
  smul_mem' := fun c v hv a h => by simp [hv a h]
end GlobalTheory.Proof.theta_zero_one_lower_vanish


