-- Prove2me | Definitions.hex_10.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_MzMulEqOne
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_MzMulEqOne
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:11:59.381872+00:00
-- url     : https://prove2.me/theorems/10133a2a-6484-5261-abcb-25d547b439a6
-- title:
--   Mz Mul Eq One
-- statement:
--   Definitions and structural lemmas for Mz Mul Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/MzMulEqOne.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Module
noncomputable section
namespace PositivityTheory.KB.SmoothPartitionUnityBasic.TZ
abbrev cz {ι : Type*} (c : ι → ℤ) : ι → ℝ := fun i => (c i : ℝ)
abbrev mz {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℤ) : Matrix ι ι ℝ :=
  (Int.castRingHom ℝ).mapMatrix U
def Dual {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℝ) (δ : ℝ) : Prop :=
  ∀ c : ι → ℤ, c ≠ 0 → δ ≤ cz c ⬝ᵥ (G⁻¹ *ᵥ cz c)
def Cov {ι : Type*} [Fintype ι] (G : Matrix ι ι ℝ) (R : ℝ) : Prop :=
  ∀ p : ι → ℝ, ∃ c : ι → ℤ, (p - cz c) ⬝ᵥ (G *ᵥ (p - cz c)) ≤ R
section Uni
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
end Uni
section Schur
variable {d : ℕ} (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
def sch : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => G i.succ j.succ - G i.succ 0 * G 0 j.succ / G 0 0
end Schur
end PositivityTheory.KB.SmoothPartitionUnityBasic.TZ
end


