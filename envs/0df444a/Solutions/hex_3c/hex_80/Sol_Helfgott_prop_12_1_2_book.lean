-- Prove2me | solution 1 for Helfgott.prop_12_1_2_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-08T04:49:59.372613+00:00
-- url     : https://prove2.me/submissions/d0a4e452-f6f2-424f-9081-125057c96c7e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_9c.hex_99.Thm_Helfgott_majorArcs_cover_lintegral_book
import Theorems.hex_e6.hex_69.Thm_Helfgott_integrable_expSum_sq_book
import Theorems.hex_e3.hex_4a.Thm_Helfgott_arcMass_le_book
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_1a.hex_0c.Def_Helfgott_LargeSieveArcs
open MeasureTheory Set Finset
open scoped BigOperators ENNReal Topology
open Helfgott

theorem solution {x δ₀ C : ℝ} {Q₀ : ℕ} {a : ℕ → ℂ}
    (hprime : ∀ n, a n ≠ 0 → n.Prime ∧ √x < n) (hsummable : Summable fun n => ‖a n‖)
    (hδ₀ : 1 ≤ δ₀) (hQ₀ : 1 ≤ (Q₀ : ℝ)) (hx : δ₀ * (Q₀ : ℝ) ^ 2 ≤ x / 2)
    (hC : ∀ q : ℕ, 1 ≤ q → Even q → (q : ℝ) ≤ 2 * (Q₀ : ℝ) → ∀ s : ℝ, 1 ≤ s → s ≤ 2 * (Q₀ : ℝ) / q →
      Gq q (2 * (Q₀ : ℝ) / (s * q)) ≤ C * Gq q (2 * √(x / (2 * δ₀)) / (s * q))) :
    (∫ α in majorArcs δ₀ Q₀ x, ‖expSum (fun n => ((a n) : ℂ)) α‖ ^ 2 ∂AddCircle.haarAddCircle)
      ≤ C * ∑' n, ‖a n‖ ^ 2 := by
  classical
  set f : AddCircle (1 : ℝ) → ℝ := fun α => ‖expSum (fun n => ((a n) : ℂ)) α‖ ^ 2 with hf
  have hnn : ∀ α, 0 ≤ f α := fun α => by positivity
  have hfi : Integrable f AddCircle.haarAddCircle := integrable_expSum_sq_book hsummable
  have step : ∀ s : Set (AddCircle (1 : ℝ)),
      ENNReal.ofReal (∫ α in s, f α ∂AddCircle.haarAddCircle)
        = ∫⁻ α in s, ENNReal.ofReal (f α) ∂AddCircle.haarAddCircle := by
    intro s
    exact ofReal_integral_eq_lintegral_ofReal (f := f) hfi.integrableOn
      (Filter.Eventually.of_forall hnn)
  have hcov := majorArcs_cover_lintegral_book (g := fun α => ENNReal.ofReal (f α))
    (δ₀ := δ₀) (K := Q₀) (x := x)
  have h1 : ENNReal.ofReal (∫ α in majorArcs δ₀ Q₀ x, f α ∂AddCircle.haarAddCircle) ≤
      ∑ q ∈ Qset (Q₀ : ℝ), ∑ b ∈ Bset q,
        ENNReal.ofReal (∫ α in arc δ₀ (Q₀ : ℝ) x q b, f α ∂AddCircle.haarAddCircle) := by
    have hAeq := step (majorArcs δ₀ Q₀ x)
    rw [hAeq]
    refine le_trans hcov (le_of_eq ?_)
    exact Finset.sum_congr rfl (fun q hq => Finset.sum_congr rfl
      (fun b hb => (step (arc δ₀ (Q₀ : ℝ) x q b)).symm))
  have hA0 : (0 : ℝ) ≤ ∫ α in majorArcs δ₀ Q₀ x, f α ∂AddCircle.haarAddCircle :=
    integral_nonneg hnn
  have hfin : (∑ q ∈ Qset (Q₀ : ℝ), ∑ b ∈ Bset q,
      ENNReal.ofReal (∫ α in arc δ₀ (Q₀ : ℝ) x q b, f α ∂AddCircle.haarAddCircle)) ≠ ∞ :=
    ENNReal.sum_ne_top.2 (fun q _ => ENNReal.sum_ne_top.2 (fun b _ => ENNReal.ofReal_ne_top))
  have hto : (ENNReal.ofReal (∫ α in majorArcs δ₀ Q₀ x, f α ∂AddCircle.haarAddCircle)).toReal ≤
      (∑ q ∈ Qset (Q₀ : ℝ), ∑ b ∈ Bset q,
        ENNReal.ofReal (∫ α in arc δ₀ (Q₀ : ℝ) x q b, f α ∂AddCircle.haarAddCircle)).toReal :=
    ENNReal.toReal_mono hfin h1
  have hB : (∑ q ∈ Qset (Q₀ : ℝ), ∑ b ∈ Bset q,
      ENNReal.ofReal (∫ α in arc δ₀ (Q₀ : ℝ) x q b, f α ∂AddCircle.haarAddCircle)).toReal
      = ∑ q ∈ Qset (Q₀ : ℝ), ∑ b ∈ Bset q,
        ∫ α in arc δ₀ (Q₀ : ℝ) x q b, f α ∂AddCircle.haarAddCircle := by
    rw [ENNReal.toReal_sum (fun q _ =>
      ENNReal.sum_ne_top.2 (fun b _ => ENNReal.ofReal_ne_top))]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [ENNReal.toReal_sum (fun b _ => ENNReal.ofReal_ne_top)]
    exact Finset.sum_congr rfl (fun b _ => ENNReal.toReal_ofReal (integral_nonneg hnn))
  calc ∫ α in majorArcs δ₀ Q₀ x, f α ∂AddCircle.haarAddCircle
      = (ENNReal.ofReal (∫ α in majorArcs δ₀ Q₀ x, f α ∂AddCircle.haarAddCircle)).toReal :=
        (ENNReal.toReal_ofReal hA0).symm
    _ ≤ (∑ q ∈ Qset (Q₀ : ℝ), ∑ b ∈ Bset q,
        ENNReal.ofReal (∫ α in arc δ₀ (Q₀ : ℝ) x q b, f α ∂AddCircle.haarAddCircle)).toReal := hto
    _ = ∑ q ∈ Qset (Q₀ : ℝ), ∑ b ∈ Bset q,
        ∫ α in arc δ₀ (Q₀ : ℝ) x q b, f α ∂AddCircle.haarAddCircle := hB
    _ ≤ C * ∑' n, ‖a n‖ ^ 2 := arcMass_le_book hprime hsummable hδ₀ hQ₀ hx hC


