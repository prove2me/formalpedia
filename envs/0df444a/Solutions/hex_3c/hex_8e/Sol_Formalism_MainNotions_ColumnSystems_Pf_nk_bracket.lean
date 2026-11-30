-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.nk_bracket
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:27:08.259331+00:00
-- url     : https://prove2.me/submissions/ae04bba2-36af-4e62-b0e5-137fe2193ce7

import Definitions.hex_98.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_NotKept
import Definitions.hex_dc.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_NkExponent
import Theorems.hex_e4.hex_72.Thm_Formalism_MainNotions_ColumnSystems_Pf_nk_tele

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (s : ℕ) (c : ℕ → ℝ) (x nn Ai Ci κ μ : Fin s → ℝ) (l A E1 E2 : ℝ)
    (hc : ∀ l, 0 ≤ c l) (hx : ∀ i, 0 ≤ x i) (hn0 : ∀ i, 0 ≤ nn i) (hAi : ∀ i, 0 ≤ Ai i) (hCi : ∀ i, 0 ≤ Ci i)
    (hκ : ∀ i, 0 ≤ κ i) (hμ : ∀ i, 0 ≤ μ i) (hl0 : 0 ≤ l) (hE2 : 0 ≤ E2)
    (hstep : ∀ i : Fin s, x i * c (i + 1) ≤ (κ i * (E2 * Ai i)) * c i)
    (hl : l ≤ c s) (hn : ∀ i, nn i ≤ μ i * (E2 * Ci i)) (hA : c 0 ≤ E1 * A) :
    l * (∏ i, x i) * (∏ i, nn i) ≤
      (E1 * E2 ^ s * E2 ^ s * ((∏ i, κ i) * ∏ i, μ i)) * (A * (∏ i, Ai i) * ∏ i, Ci i) := by
  have h1 := nk_tele s c x (fun i => κ i * (E2 * Ai i)) hc hx (fun i => by have := hκ i; have := hAi i; positivity) hstep
  have hpx : 0 ≤ ∏ i, x i := Finset.prod_nonneg fun i _ => hx i
  have hpn : 0 ≤ ∏ i, nn i := Finset.prod_nonneg fun i _ => hn0 i
  have hpy : 0 ≤ ∏ i, (κ i * (E2 * Ai i)) :=
    Finset.prod_nonneg fun i _ => by have := hκ i; have := hAi i; positivity
  have h2 : ∏ i, nn i ≤ ∏ i, (μ i * (E2 * Ci i)) := Finset.prod_le_prod (fun i _ => hn0 i) fun i _ => hn i
  have e1 : ∏ i, (κ i * (E2 * Ai i)) = (∏ i, κ i) * (E2 ^ s * ∏ i, Ai i) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have e2 : ∏ i, (μ i * (E2 * Ci i)) = (∏ i, μ i) * (E2 ^ s * ∏ i, Ci i) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc l * (∏ i, x i) * (∏ i, nn i) ≤ (c s * ∏ i, x i) * ∏ i, nn i :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl hpx) hpn
    _ ≤ (c 0 * ∏ i, (κ i * (E2 * Ai i))) * ∏ i, nn i := mul_le_mul_of_nonneg_right h1 hpn
    _ ≤ (E1 * A * ∏ i, (κ i * (E2 * Ai i))) * ∏ i, nn i :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hpy) hpn
    _ ≤ (E1 * A * ∏ i, (κ i * (E2 * Ai i))) * ∏ i, (μ i * (E2 * Ci i)) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg (le_trans (hc 0) hA) hpy)
    _ = _ := by rw [e1, e2]; ring
end Formalism.MainNotions.ColumnSystems.Pf
