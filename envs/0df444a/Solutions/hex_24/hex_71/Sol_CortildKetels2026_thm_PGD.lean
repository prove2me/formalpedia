-- Prove2me | solution 1 for CortildKetels2026.thm_PGD
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:25:43.896354+00:00
-- url     : https://prove2.me/submissions/944a4d2a-3d0c-4045-b580-ee78087364c4

import Definitions.hex_c6.hex_75.Def_CortildKetels2026_Defs
import Mathlib
import Theorems.hex_5c.hex_9d.Thm_CortildKetels2026_pgd_step

open CortildKetels2026
open scoped InnerProductSpace RealInnerProductSpace Gradient

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (h : E → EReal) (L m μ : ℝ) (hL : 0 < L) (hf : LSmooth L f)
    (hm : -L ≤ m ∧ m ≤ L) (hwc : WeaklyConvex m f)
    (hprop : ProperExt h) (hlsc : LowerSemicontinuous h) (hconv : ConvexExt h) (hμ : 0 < μ)
    (Finf : ℝ) (hFinf : IsGLB (Set.range fun z => (f z : EReal) + h z) (Finf : EReal))
    (hPL : ∀ z, h z ≠ ⊤ → ∀ g ∈ subdiff h z,
      (f z : EReal) + h z - Finf ≤ ((‖∇ f z + g‖ ^ 2 / (2 * μ) : ℝ) : EReal))
    (γ : ℕ → ℝ) (hγ : ∀ k, 0 < γ k ∧ γ k ≤ 1 / L) (x : ℕ → E) (hx0 : h (x 0) ≠ ⊤)
    (hx : ∀ k, IsProx h (γ k) (x k - γ k • ∇ f (x k)) (x (k + 1))) (K : ℕ) :
    (f (x K) : EReal) + h (x K) - Finf
      ≤ ((∏ k ∈ Finset.range K, ((1 + γ k * m) / (1 + γ k * m + γ k * μ)) ^ 2 : ℝ) : EReal)
        * ((f (x 0) : EReal) + h (x 0) - Finf) := by
  let rate (i : ℕ) := ((1 + γ i * m) / (1 + γ i * m + γ i * μ)) ^ 2
  have fin (k : ℕ) : h (x k) ≠ ⊤ := by
    induction k with
    | zero => exact hx0
    | succ k ih =>
      intro e
      have H := hx k (x k)
      rw [e, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at H
      exact EReal.add_ne_top ih (EReal.coe_ne_top _) (top_le_iff.mp H)
  let val (i : ℕ) := f (x i) + (h (x i)).toReal - Finf
  have coe (i) : (val i : EReal) = (f (x i) : EReal) + h (x i) - Finf := by
    unfold val
    rw [EReal.coe_sub, EReal.coe_add, EReal.coe_toReal (fin i) (hprop.2 _)]
  rw [← coe K, ← coe 0, ← EReal.coe_mul, EReal.coe_le_coe_iff]
  change val K ≤ (∏ k ∈ Finset.range K, rate k) * val 0
  induction K with
  | zero => simp
  | succ k ih =>
    have H := pgd_step f h L m μ (γ k) hL hf hm hwc hprop hlsc hconv hμ Finf hFinf hPL
      (hγ k).1 (hγ k).2 _ _ (fin k) (hx k)
    rw [← coe (k+1), ← coe k, ← EReal.coe_mul, EReal.coe_le_coe_iff] at H
    refine H.trans ?_
    rw [Finset.prod_range_succ, mul_comm _ (rate k), mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (sq_nonneg _)
