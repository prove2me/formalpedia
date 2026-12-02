-- Prove2me | solution 1 for UnitaryProducts.norm_sub_le_integral_sub_off_countable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:24:32.348883+00:00
-- url     : https://prove2.me/submissions/45c11fb7-9da1-4fa7-bcf6-49d60ad79824

module
public import Definitions.hex_5d.hex_23.Def_UnitaryProducts_Evolution_DysonSeries
public import Definitions.hex_e8.hex_86.Def_UnitaryProducts_Evolution_DuhamelIntegral
public import Theorems.hex_d2.hex_9d.Thm_UnitaryProducts_norm_sub_le_integral_off_countable
public import Theorems.hex_f4.hex_6b.Thm_UnitaryProducts_isHermitian_of_unitary_solution

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open Complex Set MeasureTheory NormedSpace
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {H G U V : ℝ → 𝕄} {a b : ℝ}
    (S : Set ℝ) (hS : S.Countable) (hab : a ≤ b)
    (hUc : ContinuousOn U (Icc a b)) (hVc : ContinuousOn V (Icc a b))
    (hU : ∀ t ∈ Icc a b, t ∉ S → HasDerivWithinAt U (-I • (H t * U t)) (Icc a b) t)
    (hV : ∀ t ∈ Icc a b, t ∉ S → HasDerivWithinAt V (-I • (G t * V t)) (Icc a b) t)
    (hUU : ∀ t ∈ Icc a b, star (U t) * U t = 1)
    (hVV : ∀ t ∈ Icc a b, star (V t) * V t = 1)
    (hUV : U a = V a)
    (hi : IntervalIntegrable (fun t ↦ ‖H t - G t‖) volume a b) :
    ‖U b - V b‖ ≤ ∫ t in a..b, ‖H t - G t‖ := by
  -- Step 1 (paper, Theorem 2.2 with Y = 0): off S, W = U†V has derivative iU†(H - G)V.
  let W := fun t ↦ star (U t) * V t
  have hd : ∀ t ∈ Ioo a b, t ∉ S →
      HasDerivAt W (I • (star (U t) * (H t - G t) * V t)) t := by
    intro t ht hn
    have hm := Ioo_subset_Icc_self ht
    have hH := isHermitian_of_unitary_solution
      ((hU t hm hn).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) hUU)
    -- The identity (U†V)' = (iU†H)V + U†(-iGV) = iU†(H - G)V uses H† = H.
    -- Expand products and normalize the scalar factors and additive order.
    have hder : star (-I • (H t * U t)) * V t + star (U t) * (-I • (G t * V t)) =
        I • (star (U t) * (H t - G t) * V t) := by
      simp [show star (H t) = H t from hH.eq,
        mul_add, add_mul, mul_assoc, sub_eq_add_neg, smul_add]
    rw [← hder]
    exact ((hU t hm hn).star.mul (hV t hm hn)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  -- Steps 2–3: ‖W'‖ ≤ ‖H - G‖ by unitarity, then integrate off the countable set.
  have hw := norm_sub_le_integral_off_countable (f := W) S hS hab (hUc.star.mul hVc)
    (fun t ht hn ↦ (hd t ht hn).differentiableAt) (fun t ht hn ↦ by
      have mem (A : 𝕄) := (Matrix.mem_unitaryGroup_iff' (A := A)).mpr
      rw [(hd t ht hn).deriv, norm_smul, Complex.norm_I, one_mul,
        CStarRing.norm_mul_mem_unitary _ (mem _ (hVV t ⟨ht.1.le, ht.2.le⟩)),
        CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (mem _ (hUU t ⟨ht.1.le, ht.2.le⟩)))]) hi
  -- Step 4: W(a) = 1, and multiplication by U(b)† preserves the difference norm.
  have ha : W a = 1 := by simpa only [W, ← hUV] using hUU a ⟨le_rfl, hab⟩
  rw [ha, ← hUU b ⟨hab, le_rfl⟩] at hw
  simpa only [W, ← mul_sub, CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem
    (Matrix.mem_unitaryGroup_iff'.mpr (hUU b ⟨hab, le_rfl⟩))), norm_sub_rev] using hw
end UnitaryProducts
