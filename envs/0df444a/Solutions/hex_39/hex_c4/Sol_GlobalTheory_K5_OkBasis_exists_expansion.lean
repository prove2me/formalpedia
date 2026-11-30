-- Prove2me | solution 1 for GlobalTheory.K5.OkBasis.exists_expansion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:50:03.488892+00:00
-- url     : https://prove2.me/submissions/f33f3ad6-8a65-4b81-9e27-50f91e51eccb

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_bc.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGaloisInvariantValuationIntegersEqIntegral
import Definitions.hex_93.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralBasisOfIntegralAlgebraicElements

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups NNReal
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.OkBasis
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [Field L] (v : Valuation L ℝ≥0)
namespace GlobalTheory.K5.OkBasis
theorem _root_.solution (φ : ℤ_[p] →+* L) {F : ℕ} (κ : Fin F → L) {π : L} (hπ0 : 0 < v π)
    (hπ : ∀ x, v x < 1 → v x ≤ v π)
    (hκ : ∀ x, v x ≤ 1 → ∃ μ : Fin F → ℤ_[p], v (x - ∑ j, κ j * φ (μ j)) < 1) (m : ℕ) :
    ∀ x, v x ≤ 1 → ∃ (l : Fin F → Fin m → ℤ_[p]) (y : L), v y ≤ 1 ∧
      x = ∑ j, ∑ s : Fin m, κ j * π ^ (s : ℕ) * φ (l j s) + π ^ m * y := by
  have hπne : π ≠ 0 := (Valuation.pos_iff v).1 hπ0
  induction m with
  | zero => exact fun x hx => ⟨fun _ => Fin.elim0, x, hx, by simp⟩
  | succ m ih =>
    intro x hx
    obtain ⟨μ, hμ⟩ := hκ x hx
    obtain ⟨l, y, hy, he⟩ := ih ((x - ∑ j, κ j * φ (μ j)) / π) (by
      rw [map_div₀]; exact (div_le_one hπ0).2 (hπ _ hμ))
    refine ⟨fun j => Fin.cons (μ j) (l j), y, hy, ?_⟩
    rw [div_eq_iff hπne, sub_eq_iff_eq_add'] at he
    rw [he]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, pow_zero, mul_one,
      Finset.sum_add_distrib, add_mul, Finset.sum_mul, pow_succ]
    rw [add_assoc]
    congr 2
    · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => by ring
    · ring
end GlobalTheory.K5.OkBasis
