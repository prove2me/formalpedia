-- Prove2me | Definitions.hex_dd.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeformMultipleZerosLinearFamily
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeformMultipleZerosLinearFamily
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T11:52:27.776093+00:00
-- url     : https://prove2.me/theorems/dd64ce40-a803-4904-9e6d-d70cb450f013
-- title:
--   Deform Multiple Zeros Linear Family
-- statement:
--   Definitions and structural lemmas for Deform Multiple Zeros Linear Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DeformMultipleZerosLinearFamily.lean

import Mathlib
import Definitions.hex_e2.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NewtonPowerSeriesSurjectiveLinearizationSolutionStatement
import Definitions.hex_dc.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowerSeriesTaylorSubstFirstOrderStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
set_option linter.deprecated false
namespace GlobalTheory.DeformZeros
variable {k J I : Type} [Field k] [Fintype J] [Fintype I]
noncomputable def sys (N : ℕ) (ξ : J → PowerSeries k) (s : I → J → PowerSeries k)
    (x : J ⊕ I → PowerSeries k) : Option (I × Fin N) → PowerSeries k
  | none => ∑ j, x (Sum.inl j) * ξ j
  | some (i, l) => ∑ j, x (Sum.inl j) *
      (((PowerSeries.derivativeFun)^[l.1] (s i j)).subst (x (Sum.inr i)) : PowerSeries k)
noncomputable def linFun (N : ℕ) (ξ : J → PowerSeries k) (s : I → J → PowerSeries k) (y₀ : J → k)
    (v : J ⊕ I → k) : Option (I × Fin N) → k
  | none => ∑ j, v (Sum.inl j) * PowerSeries.constantCoeff (ξ j)
  | some (i, l) => ∑ j, v (Sum.inl j) *
        PowerSeries.constantCoeff ((PowerSeries.derivativeFun)^[l.1] (s i j))
      + v (Sum.inr i) * ∑ j, y₀ j * PowerSeries.coeff 1 ((PowerSeries.derivativeFun)^[l.1] (s i j))
noncomputable def lin (N : ℕ) (ξ : J → PowerSeries k) (s : I → J → PowerSeries k) (y₀ : J → k) :
    (J ⊕ I → k) →ₗ[k] (Option (I × Fin N) → k) where
  toFun := linFun N ξ s y₀
  map_add' v w := by
    funext e; rcases e with _ | ⟨i, l⟩ <;> simp [linFun, add_mul, Finset.sum_add_distrib] <;> ring
  map_smul' c v := by
    funext e; rcases e with _ | ⟨i, l⟩ <;> simp [linFun, Finset.mul_sum, mul_assoc, mul_add]
end GlobalTheory.DeformZeros
namespace GlobalTheory.DeformZeros
variable {k : Type} [Field k]
end GlobalTheory.DeformZeros
namespace GlobalTheory.DeformZeros
end GlobalTheory.DeformZeros


