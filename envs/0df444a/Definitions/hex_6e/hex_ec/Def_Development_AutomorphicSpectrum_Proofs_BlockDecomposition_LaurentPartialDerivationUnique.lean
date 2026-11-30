-- Prove2me | Definitions.hex_6e.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LaurentPartialDerivationUnique
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LaurentPartialDerivationUnique
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T12:08:32.413915+00:00
-- url     : https://prove2.me/theorems/6eec08b7-5110-5714-9932-f48b2a36a3ac
-- title:
--   Laurent Partial Derivation Unique
-- statement:
--   Definitions and structural lemmas for Laurent Partial Derivation Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LaurentPartialDerivationUnique.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace GlobalTheory.CompanionTheory.ConeRes
open AddMonoidAlgebra
variable {K : Type} [Field K] {d : ℕ}
noncomputable def logDer (D : Derivation K (AddMonoidAlgebra K (Fin d →₀ ℤ))
    (AddMonoidAlgebra K (Fin d →₀ ℤ))) :
    (Fin d →₀ ℤ) →+ AddMonoidAlgebra K (Fin d →₀ ℤ) where
  toFun m := single (-m) 1 * D (single m 1)
  map_zero' := by
    have h : (single (0 : Fin d →₀ ℤ) (1 : K)) = 1 := one_def.symm
    rw [h, D.map_one_eq_zero, mul_zero]
  map_add' m n := by
    have h : (single (m + n) (1 : K)) = single m 1 * single n 1 := by
      rw [single_mul_single, one_mul]
    have hm : (single (-m) (1 : K)) * single m 1 = 1 := by
      rw [single_mul_single, one_mul, neg_add_cancel, one_def]
    have hn : (single (-n) (1 : K)) * single n 1 = 1 := by
      rw [single_mul_single, one_mul, neg_add_cancel, one_def]
    have hs : (single (-(m + n)) (1 : K)) = single (-m) 1 * single (-n) 1 := by
      rw [single_mul_single, one_mul, neg_add]
    rw [h, D.leibniz, hs]
    simp only [smul_eq_mul]
    linear_combination (single (-n) (1 : K) * D (single n 1)) * hm +
      (single (-m) (1 : K) * D (single m 1)) * hn
noncomputable def res (K : Type) [Field K] (d : ℕ) :
    AddMonoidAlgebra K (Fin d →₀ ℤ) →ₗ[K] K :=
  (Finsupp.lapply (-(∑ j : Fin d, Finsupp.single j (1 : ℤ)))) ∘ₗ
    (coeffLinearEquiv K).toLinearMap
end GlobalTheory.CompanionTheory.ConeRes


