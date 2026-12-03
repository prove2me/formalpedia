-- Prove2me | Definitions.hex_49.hex_26.Def_Formalism_SharpRestriction_InertJacobiLevels_PrimeSupply
-- name    : Formalism_SharpRestriction_InertJacobiLevels_PrimeSupply
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T09:07:36.489179+00:00
-- url     : https://prove2.me/theorems/4926b87d-db9c-5f67-be95-102d12bccf4a
-- title:
--   Prime Supply
-- statement:
--   Definitions and structural lemmas for Prime Supply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/PrimeSupply.lean

import Definitions.hex_1a.hex_c9.Def_Formalism_SharpRestriction_InertJacobiLevels_SizeDataAt
import Definitions.hex_64.hex_62.Def_Formalism_SharpRestriction_InertJacobiLevels_GenSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition NumberField
def dlogQ (d : ℕ) (hd : d.Prime) : ℝ :=
  haveI : Fact d.Prime := ⟨hd⟩
  haveI : NeZero d := ⟨hd.ne_zero⟩
  (deriv (DirichletCharacter.LFunction
      ((quadraticChar (ZMod d)).ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ d)) 1 /
    DirichletCharacter.LFunction
      ((quadraticChar (ZMod d)).ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ d) 1).re
def ProgAt (C : ℝ) : Prop :=
  ∀ (M : ℕ) (a : ℤ) (X : ℝ), 0 < M → IsCoprime a (M : ℤ) → (M : ℝ) ^ C ≤ X → 3 ≤ X →
    ∃ p : ℕ, ∃ hp : p.Prime, X < p ∧ (p : ℝ) ≤ X ^ 2 ∧ (p : ℤ) ≡ a [ZMOD (M : ℤ)] ∧
      |dlogQ p hp| ≤ C * Real.log p
def ProgPrimes : Prop := ∃ C : ℝ, 1 ≤ C ∧ ProgAt C
def ProgSmall : Prop :=
  ∀ ε A : ℝ, 0 < ε → 0 < A → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ M : ℕ, 3 ≤ M →
    Real.log M ≤ A * x ^ (ε / 5) * Real.log x ^ 2 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ≡ 1 [MOD M] ∧ q ≡ 1 [MOD M] ∧
      Real.log p < x ^ (ε / 3) ∧ Real.log q < x ^ (ε / 3)
def ProgTwo : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 3 ≤ M → ∃ p p' : ℕ, p ≠ p' ∧ p.Prime ∧ p'.Prime ∧ p ≡ 1 [MOD M] ∧ p' ≡ 1 [MOD M] ∧
    Real.log p ≤ C * Real.log M ^ 2 ∧ Real.log p' ≤ C * Real.log M ^ 2
def RayAt (C : ℝ) : Prop :=
  ∀ (d M : ℕ) (h X : ℝ) (S : Finset ℕ), d.Prime → d % 4 = 3 → 0 < M → 0 < h → h ≤ 1 →
    C * (Real.log ((d : ℝ) * M) + Real.log (1 / h) + 1) ^ 2 ≤ Real.log X → 0 < X →
    (S.card : ℝ) ≤ X ^ ((4 : ℝ) / 5) →
    ∃ (u v : ℤ) (T : ℕ), T ∉ S ∧ T.Prime ∧ X ≤ T ∧ (T : ℝ) ≤ X * (1 + h) ∧
      (T : ℤ) = (1 + M * u) ^ 2 + d * (M * v) ^ 2
def RayWindow : Prop := ∃ C : ℝ, 1 ≤ C ∧ RayAt C
def PrimeSupply : Prop := ProgPrimes ∧ RayWindow
structure QDGood (x eps : ℝ) (q d : ℕ) : Prop where
  hyp : HostHyp q d
  q_lo : Real.exp (x ^ (eps / 5) / 2) < q
  q_hi : (q : ℝ) ≤ Real.exp (x ^ (eps / 5))
  d_lo : Real.exp (x ^ (eps / 5) * Real.log x ^ 2 / 2) < d
  d_hi : (d : ℝ) ≤ Real.exp (x ^ (eps / 5) * Real.log x ^ 2)
  split : ∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℝ) ≤ x ^ (eps / 5) → jacobiSym (-(d : ℤ)) p = 1
  dlog : |dlogQ d hyp.2.1| ≤ x ^ eps
end Formalism.MainNotions.Inhab
end


