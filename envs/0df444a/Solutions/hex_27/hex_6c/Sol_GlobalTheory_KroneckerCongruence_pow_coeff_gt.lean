-- Prove2me | solution 1 for GlobalTheory.KroneckerCongruence.pow_coeff_gt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:30:29.734305+00:00
-- url     : https://prove2.me/submissions/6c76135d-daca-4f77-b18d-392943ecf7bb

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_2e.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HahnSeriesCoeffRingHomMapCoeff
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.KroneckerCongruence
variable {R : Type} [CommRing R]
namespace GlobalTheory.KroneckerCongruence
theorem _root_.solution (y : HahnSeries ℚ R) (N : ℚ) (hy : ∀ t, y.coeff t ≠ 0 → N < t) :
    ∀ k : ℕ, ∀ t, (y ^ (k + 1)).coeff t ≠ 0 → (k + 1) * N < t := by
  intro k
  induction k with
  | zero => intro t ht; simpa using hy t (by simpa using ht)
  | succ k ih =>
    intro t ht
    rw [pow_succ] at ht
    have hmem : t ∈ (y ^ (k + 1) * y).support := ht
    obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_add.1 (HahnSeries.support_mul_subset hmem)
    have h1 := ih u hu
    have h2 := hy v hv
    push_cast; linarith
end GlobalTheory.KroneckerCongruence
