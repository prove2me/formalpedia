-- Prove2me | Definitions.hex_e2.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinKLoc
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinKLoc
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T18:19:50.783151+00:00
-- url     : https://prove2.me/theorems/e20758e0-dd6b-5f66-b6a4-3826948b6548
-- title:
--   Fin KLoc
-- statement:
--   Definitions and structural lemmas for Fin KLoc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/IntegralStabilizers/FinKLoc.lean

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace UpperTheory.V.Z.Sym.Glob.FK
open Matrix Loc
variable {K K' : Type} [Field K] [Field K'] {Δ : K}
def qm (a b : Lsq K Δ) : Matrix (Fin 2) (Fin 2) (Lsq K Δ) := !![a, b; -star b, star a]
def Shape (m : Matrix (Fin 2) (Fin 2) (Lsq K Δ)) : Prop := m 1 1 = star (m 0 0) ∧ m 1 0 = -star (m 0 1)
variable (O : Type) [CommRing O] [Algebra O K]
variable (Δ) in

def RL : Subring (Matrix (Fin 2) (Fin 2) (Lsq K Δ)) where
  carrier := {m | Shape m ∧ ∀ i j, IsIntegral O (m i j)}
  mul_mem' := by
    rintro a b ⟨⟨h1, h2⟩, ha⟩ ⟨⟨h3, h4⟩, hb⟩
    refine ⟨⟨?_, ?_⟩, fun i j => ?_⟩
    · simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2, h3, h4]; ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2, h3, h4]
    · rw [Matrix.mul_apply, Fin.sum_univ_two]
      exact ((ha _ _).mul (hb _ _)).add ((ha _ _).mul (hb _ _))
  one_mem' := ⟨⟨by simp, by simp⟩, fun i j => by by_cases h : i = j <;> simp [Matrix.one_apply, h, isIntegral_one, isIntegral_zero]⟩
  add_mem' := by
    rintro a b ⟨⟨h1, h2⟩, ha⟩ ⟨⟨h3, h4⟩, hb⟩
    refine ⟨⟨?_, ?_⟩, fun i j => (ha i j).add (hb i j)⟩
    · simp [h1, h3]
    · simp [h2, h4]; ring
  zero_mem' := ⟨⟨by simp, by simp⟩, fun i j => isIntegral_zero⟩
  neg_mem' := by
    rintro a ⟨⟨h1, h2⟩, ha⟩
    exact ⟨⟨by simp [h1], by simp [h2]⟩, fun i j => (ha i j).neg⟩
end UpperTheory.V.Z.Sym.Glob.FK


