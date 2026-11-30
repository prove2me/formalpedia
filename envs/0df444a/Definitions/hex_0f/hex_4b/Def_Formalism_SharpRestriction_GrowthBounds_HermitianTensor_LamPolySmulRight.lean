-- Prove2me | Definitions.hex_0f.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_LamPolySmulRight
-- name    : Formalism_SharpRestriction_GrowthBounds_HermitianTensor_LamPolySmulRight
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:15:57.07541+00:00
-- url     : https://prove2.me/theorems/0f4b638a-4218-51c6-a989-92641c5dde9a
-- title:
--   Lam Poly Smul Right
-- statement:
--   Definitions and structural lemmas for Lam Poly Smul Right, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/LamPolySmulRight.lean

import Definitions.hex_25.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudIsoDef
import Definitions.hex_0e.hex_12.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_Tensor
import Definitions.hex_46.hex_12.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_TensorKP
import Definitions.hex_62.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FunctorComparisonOfSingleWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems
def PosOK {p n' : ℕ} (R : RS p n') (m : ℕ) (lam mu mup ze lo lo' : Fin (m + 1) → ℤ) (d : ℚ) (κ : ℕ) : Prop :=
  ∃ abelian₂ : MvPolynomial (Bool × (Fin (m + 1) × Fin (m + 1))) R.Kf →ₗ[R.Kf] MvPolynomial (Fin (m + 1) × Fin (m + 1)) R.Kf,
    (∀ v ∈ dualWeyl R.Kf (m + 1) (m + 1) (nuOf lam), ∀ t ∈ dualWeyl R.Kf (m + 1) (m + 1) (nuOf lo'),
      abelian₂ (blockEmb R.Kf true v * blockEmb R.Kf false t) ∈ dualWeyl R.Kf (m + 1) (m + 1) (nuOf mup)) ∧
    (∀ Λ : Submodule R.O (Fin (m + 1) → R.Kf), IsLattice R.O Λ → ∀ v ∈ H0 R.O m lam Λ, ∀ t ∈ H0 R.O m lo' Λ,
      abelian₂ (blockEmb R.Kf true v * blockEmb R.Kf false t) ∈ H0 R.O m mup Λ) ∧
    ∀ g : Matrix (Fin (m + 1)) (Fin (m + 1)) R.Kf, IsUnit g.det →
      ∃ (nb : ℕ) (z0 : MvPolynomial (Fin (m + 1) × Fin (m + 1)) R.Kf)
        (s s' : Fin nb → MvPolynomial (Fin (m + 1) × Fin (m + 1)) R.Kf) (ka : Fin nb → ℕ),
        (nb : ℚ) = d ∧ (∀ b, ka b ≤ κ) ∧
        (∀ a' b, ∀ F ∈ dualWeyl R.Kf (m + 1) (m + 1) (nuOf mu),
          abelian₂ (blockEmb R.Kf true (F * s b) * blockEmb R.Kf false (s' a')) =
            if a' = b then ((p : R.Kf) ^ ka b) • (z0 * F) else 0) ∧
        ∀ c : R.Kf, c ≠ 0 →
          (c ^ (ze 0)) • z0 ∈ H0 R.O m ze (colSpan R.O (g * lb_D _ 1 c)) ∧
          (¬ ∃ z' ∈ H0 R.O m ze (colSpan R.O (g * lb_D _ 1 c)), (c ^ (ze 0)) • z0 = R.w • z') ∧
          (∀ b, (c ^ (lo 0)) • s b ∈ H0 R.O m lo (colSpan R.O (g * lb_D _ 1 c))) ∧
          (∀ a', (c ^ (lo' 0)) • s' a' ∈ H0 R.O m lo' (colSpan R.O (g * lb_D _ 1 c)))
section Gen
variable {K : Type} [Field K] {S α : Type} [Fintype S]
def renB (K : Type) [Field K] (S α : Type) (b : Bool) : MvPolynomial (S × α) K →ₐ[K] MvPolynomial (S × (Bool × α)) K :=
  rename fun x => (x.1, (b, x.2))
end Gen
section LamPoly
variable {K : Type} [Field K] {S : Type} [Fintype S] {k n : ℕ}
def lamPoly (T : MvPolynomial (S × (Bool × (Fin k × Fin n))) K →ₗ[K] MvPolynomial (S × (Fin k × Fin n)) K)
    (V W : MvPolynomial (S × (Fin k × Fin n)) K) : MvPolynomial (S × (Fin k × Fin n)) K :=
  T (renB K S (Fin k × Fin n) true V * renB K S (Fin k × Fin n) false W)
variable (T : MvPolynomial (S × (Bool × (Fin k × Fin n))) K →ₗ[K] MvPolynomial (S × (Fin k × Fin n)) K)
variable (L : S → MvPolynomial (Bool × (Fin k × Fin n)) K →ₗ[K] MvPolynomial (Fin k × Fin n) K)
  (hT : ∀ Q : S → MvPolynomial (Bool × (Fin k × Fin n)) K,
    T (∏ s, rename (fun x => (s, x)) (Q s)) = ∏ s, blockEmb K s (L s (Q s)))
end LamPoly
end Formalism.MainNotions.flipOneThree.Pf
end


