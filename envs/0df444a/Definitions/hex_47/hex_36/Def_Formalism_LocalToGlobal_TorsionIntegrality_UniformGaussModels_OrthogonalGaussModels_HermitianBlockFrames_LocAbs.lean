-- Prove2me | Definitions.hex_47.hex_36.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_LocAbs
-- name    : Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_LocAbs
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T07:41:25.314206+00:00
-- url     : https://prove2.me/theorems/4736df64-6361-414c-8a42-6047202855d6
-- title:
--   Loc Abs
-- statement:
--   Definitions and structural lemmas for Loc Abs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/HermitianBlockFrames/LocAbs.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Matrix
namespace Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Jac
structure JSetup (K : Type*) [Field K] where
  σ : K →+* K
  O : Subring K
  p : K
  hp0 : p ≠ 0
  hpO : p ∈ O
  hσp : σ p = p
  hσO : ∀ x ∈ O, σ x ∈ O
  hσσ : ∀ x ∈ O, σ (σ x) = x
  hinv : ∀ x ∈ O, (¬ ∃ y ∈ O, x = p * y) → x⁻¹ ∈ O
  hone : ¬ ∃ y ∈ O, (1 : K) = p * y
  htwo : (2 : K)⁻¹ ∈ O
  h2 : (2 : K) ≠ 0
  hnorm : ∀ u ∈ O, σ u = u → (¬ ∃ y ∈ O, u = p * y) → ∃ w ∈ O, σ w * w = u
  hsep : ∀ x ∈ O, x ≠ 0 → ∃ N : ℕ, ¬ ∃ y ∈ O, x = p ^ N * y
variable {K : Type*} [Field K] (S : JSetup K)
namespace JSetup
def NU (x : K) : Prop := ∃ y ∈ S.O, x = S.p * y
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def IntV (x : ι → K) : Prop := ∀ i, x i ∈ S.O
def IntM (Γ : Matrix ι ι K) : Prop := ∀ i j, Γ i j ∈ S.O
def cv (x : ι → K) : ι → K := fun i => S.σ (x i)
def Herm (Γ : Matrix ι ι K) : Prop := ∀ i j, S.σ (Γ i j) = Γ j i
def hf (Γ : Matrix ι ι K) (x y : ι → K) : K := S.cv x ⬝ᵥ (Γ *ᵥ y)
def UM (Γ : Matrix ι ι K) : Prop :=
  ∀ x : ι → K, S.IntV x → (∀ i, S.NU ((Γ *ᵥ x) i)) → ∃ x', S.IntV x' ∧ Γ *ᵥ x = S.p • (Γ *ᵥ x')
end JSetup
end Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Jac


