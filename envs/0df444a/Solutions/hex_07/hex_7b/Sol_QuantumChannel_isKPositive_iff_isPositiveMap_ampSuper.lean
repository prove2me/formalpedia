-- Prove2me | solution 1 for QuantumChannel.isKPositive_iff_isPositiveMap_ampSuper
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:47:08.975831+00:00
-- url     : https://prove2.me/submissions/6a56d852-8aff-476e-863e-468e0965d847

import Definitions.hex_8f.hex_b1.Def_Quantum_QuantumMechanics_Channel_Basic
import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Definitions.hex_3e.hex_24.Def_Quantum_QuantumMechanics_Channel_AmplificationCore
import Theorems.hex_3e.hex_6c.Thm_QuantumChannel_ampCStarEquiv_ampSuper_apply
import Theorems.hex_67.hex_1f.Thm_QuantumChannel_starAlgEquiv_nonneg
import Theorems.hex_b4.hex_3e.Thm_QuantumChannel_starAlgEquiv_nonneg_iff

set_option autoImplicit true
open QuantumChannel
open QuantumState
open TensorProduct
universe u v w
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]
namespace QuantumChannel
theorem _root_.solution
    (k : ℕ) (Φ : (L ℋ₁) →ₗ[ℂ] (L ℋ₂)) :
    IsKPositive k Φ ↔ IsPositiveMap (ampSuper k Φ) := by
  constructor
  · intro hΦ A hA
    have hAmap : 0 ≤ ampCStarEquiv k ℋ₁ A :=
      starAlgEquiv_nonneg (ampCStarEquiv k ℋ₁) hA
    have hMapped : 0 ≤ (ampCStarEquiv k ℋ₁ A).map Φ := hΦ _ hAmap
    have hMap : 0 ≤ ampCStarEquiv k ℋ₂ (ampSuper k Φ A) := by
      rw [ampCStarEquiv_ampSuper_apply]
      exact hMapped
    exact (starAlgEquiv_nonneg_iff (ampCStarEquiv k ℋ₂)).1 hMap
  · intro hΦ M hM
    let A : L (DS k ℋ₁) := (ampCStarEquiv k ℋ₁).symm M
    have hMA : ampCStarEquiv k ℋ₁ A = M := by simp [A]
    have hA : 0 ≤ A := by
      apply (starAlgEquiv_nonneg_iff (ampCStarEquiv k ℋ₁)).1
      exact hMA.symm ▸ hM
    have hAmp : 0 ≤ ampSuper k Φ A := hΦ A hA
    have hMap : 0 ≤ ampCStarEquiv k ℋ₂ (ampSuper k Φ A) :=
      starAlgEquiv_nonneg (ampCStarEquiv k ℋ₂) hAmp
    have hMapped : 0 ≤ M.map Φ := by
      rw [← hMA, ← ampCStarEquiv_ampSuper_apply]
      exact hMap
    exact hMapped
end QuantumChannel
