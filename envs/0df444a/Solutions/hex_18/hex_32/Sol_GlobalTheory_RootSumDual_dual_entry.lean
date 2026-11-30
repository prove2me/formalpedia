-- Prove2me | solution 1 for GlobalTheory.RootSumDual.dual_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:14:55.645744+00:00
-- url     : https://prove2.me/submissions/300becfb-8897-400b-bd8c-145148f19fb8

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_ea.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagRootSumDualEqSymmetricEdgeSum
import Theorems.hex_6a.hex_d2.Thm_GlobalTheory_RootSumDual_tau_tau
import Theorems.hex_39.hex_ec.Thm_GlobalTheory_RootSumDual_sgn_tau
import Theorems.hex_89.hex_be.Thm_GlobalTheory_RootSumDual_flagGram_mul
import Theorems.hex_a5.hex_c2.Thm_GlobalTheory_RootSumDual_mul_flagGram
import Theorems.hex_ce.hex_b9.Thm_GlobalTheory_RootSumDual_flagGram_mul_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV GlobalTheory.FlagBasis
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.RootSumDual
namespace GlobalTheory.RootSumDual
theorem _root_.solution {K : Type} [CommRing K] {n ρ k : ℕ} (hn : n = 2 * ρ + k + 1) (M M' : GL (Fin n) K)
    (h : (M' : Matrix (Fin n) (Fin n) K)ᵀ * flagGram K n ρ k * (M : Matrix (Fin n) (Fin n) K) = flagGram K n ρ k)
    (i j : Fin n) :
    (M' : Matrix (Fin n) (Fin n) K) (tau hn j) (tau hn i) =
      sgn K ρ k i * ((M⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i j * sgn K ρ k j := by
  set G := flagGram K n ρ k
  set Mi := ((M⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  have hMM : (M : Matrix (Fin n) (Fin n) K) * Mi = 1 := Units.mul_inv M
  have h2 : (M' : Matrix (Fin n) (Fin n) K)ᵀ * G = G * Mi := by
    conv_rhs => rw [← h, Matrix.mul_assoc _ (M : Matrix (Fin n) (Fin n) K), hMM, Matrix.mul_one]
  have h3 : (M' : Matrix (Fin n) (Fin n) K)ᵀ = G * Mi * G := by
    rw [← h2, Matrix.mul_assoc, flagGram_mul_self K hn, Matrix.mul_one]
  have h4 := congrFun (congrFun h3 (tau hn i)) (tau hn j)
  rw [transpose_apply] at h4
  rw [h4, mul_flagGram K hn, flagGram_mul K hn, tau_tau, tau_tau, sgn_tau, sgn_tau]
end GlobalTheory.RootSumDual
