-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L1.torsUnit3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:16:30.650894+00:00
-- url     : https://prove2.me/submissions/f38242a6-d50f-42b0-a126-81e5778472ec

import Mathlib
import Definitions.hex_89.hex_83.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedDefs
import Definitions.hex_77.hex_ba.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_StatementK
import Definitions.hex_c5.hex_94.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_FormalGroupPointsNoPrimeToPTorsion
import Definitions.hex_0a.hex_e8.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_TorInt
import Definitions.hex_18.hex_29.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorsUnit3
import Theorems.hex_4a.hex_9c.Thm_ReciprocityTheory_ChartRestriction_L1_ThreeTorsionChord_dbl
import Theorems.hex_9b.hex_ef.Thm_ReciprocityTheory_ChartRestriction_L1_ThreeTorsionChord_chordBig
import Theorems.hex_e8.hex_dd.Thm_Formalism_ELL_FormalGroupPointsTorsion_add_lt
import Theorems.hex_51.hex_96.Thm_Formalism_ELL_FormalGroupPointsTorsion_dom
import Theorems.hex_4c.hex_e2.Thm_Formalism_ELL_FormalGroupPointsTorsion_mul_le_of_one
import Theorems.hex_c0.hex_24.Thm_Formalism_ELL_FormalGroupPointsTorsion_sub_lt
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_8f.hex_d0.Thm_Formalism_ELL_formal_group_points_no_prime_to_p_torsion
import Theorems.hex_b3.hex_64.Thm_Formalism_ELL_torsionIntegral_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
open Formalism.L2.Th1.CM Formalism.L2.Th1.F WeierstrassCurve
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
namespace ReciprocityTheory.ChartRestriction.L1
theorem _root_.solution (K : Type) [NormedField K] [IsUltrametricDist K] (g2 g3 : K) (h2 : ‖(2 : K)‖ = 1)
    (h3 : ‖(3 : K)‖ = 1) (hg2 : ‖g2‖ < 1) (hg3 : ‖g3‖ ≤ 1) (hΔ : ‖g2 ^ 3 - 27 * g3 ^ 2‖ = 1)
    (n : ℕ) (hn : ‖(n : K)‖ = 1) (hen : ¬ 3 ∣ n) (x y : K)
    (h : (Formalism.L2.Th1.A.shortW g2 g3).toAffine.Nonsingular x y) (hP : n • (Affine.Point.some x y h) = 0) : ‖x‖ = 1 := by
  have h20 : (2 : K) ≠ 0 := by intro h0; rw [h0, norm_zero] at h2; exact zero_ne_one h2
  have h4 : ‖(4 : K)‖ = 1 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this, norm_mul, h2, one_mul]
  have h27 : ‖(27 : K)‖ = 1 := by
    have : (27 : K) = 3 * 3 * 3 := by norm_num
    rw [this, norm_mul, norm_mul, h3, one_mul, one_mul]
  have hg3' : ‖g3‖ = 1 := by
    have hc : ‖g2 ^ 3‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hg2 (by norm_num)
    by_contra hne
    have hlt : ‖g3‖ < 1 := lt_of_le_of_ne hg3 hne
    have : ‖g2 ^ 3 - 27 * g3 ^ 2‖ < 1 := by
      refine Formalism.ELL.FormalGroupPointsTorsion.sub_lt hc ?_
      rw [norm_mul, h27, one_mul, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hlt (by norm_num)
    exact absurd hΔ this.ne
  have ha4 : ‖-g2 / 4‖ < 1 := by rw [norm_div, norm_neg, h4, div_one]; exact hg2
  have ha6 : ‖-g3 / 4‖ = 1 := by rw [norm_div, norm_neg, h4, div_one]; exact hg3'
  have hW : Formalism.ELL.IntegralModel (Formalism.L2.Th1.A.shortW g2 g3) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Formalism.L2.Th1.A.shortW, norm_zero, zero_le_one]
    · exact ha4.le
    · exact ha6.le
  have hD : ‖(Formalism.L2.Th1.A.shortW g2 g3).Δ‖ = 1 := by
    have : (Formalism.L2.Th1.A.shortW g2 g3).Δ = g2 ^ 3 - 27 * g3 ^ 2 := by
      simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        WeierstrassCurve.b₈, Formalism.L2.Th1.A.shortW]
      have h40 : (4 : K) ≠ 0 := by intro h0; rw [h0, norm_zero] at h4; exact zero_ne_one h4
      field_simp
      ring
    rw [this, hΔ]
  have hx1 := (Formalism.ELL.torsionIntegral_of Formalism.ELL.formal_group_points_no_prime_to_p_torsion K _ hW hD n hn x y h hP).1
  by_contra hne
  have hx : ‖x‖ < 1 := lt_of_le_of_ne hx1 hne
  have heq : y ^ 2 = -g3 / 4 + (x ^ 3 + -g2 / 4 * x) := by
    have := h.1
    rw [Affine.equation_iff] at this
    simp only [Formalism.L2.Th1.A.shortW] at this
    linear_combination this
  have hy : ‖y‖ = 1 := by
    have hs : ‖x ^ 3 + -g2 / 4 * x‖ < 1 := by
      refine Formalism.ELL.FormalGroupPointsTorsion.add_lt ?_ ((Formalism.ELL.FormalGroupPointsTorsion.mul_le_of_one ha4.le).trans_lt hx)
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hx (by norm_num)
    have : ‖y ^ 2‖ = 1 := by
      rw [heq, Formalism.ELL.FormalGroupPointsTorsion.dom (by rw [ha6]; exact hs), ha6]
    rw [norm_pow] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp this
  have h2y : ‖2 * y‖ = 1 := by rw [norm_mul, h2, hy, one_mul]
  have hneg : ∀ u v : K, (Formalism.L2.Th1.A.shortW g2 g3).toAffine.negY u v = -v := by
    intro u v; simp [Affine.negY, Formalism.L2.Th1.A.shortW]
  have hyne : y ≠ (Formalism.L2.Th1.A.shortW g2 g3).toAffine.negY x y := by
    rw [hneg]; intro h0
    have : 2 * y = 0 := by linear_combination h0
    rw [this, norm_zero] at h2y; exact zero_ne_one h2y
  have hxy : ¬(x = x ∧ y = (Formalism.L2.Th1.A.shortW g2 g3).toAffine.negY x y) := fun hh => hyne hh.2

  have hE : Formalism.ELL.InFormalGroupPoints (3 • Affine.Point.some x y h) := by
    have e3 : 3 • Affine.Point.some x y h =
        (Affine.Point.some x y h + Affine.Point.some x y h) + Affine.Point.some x y h := by
      rw [succ_nsmul, two_nsmul]
    rw [e3, Affine.Point.add_some hxy]
    obtain ⟨l, hl⟩ : ∃ l, l = (Formalism.L2.Th1.A.shortW g2 g3).toAffine.slope x x y y := ⟨_, rfl⟩
    have hl' : l = (3 * x ^ 2 + -g2 / 4) / (2 * y) := by
      rw [hl, Affine.slope_of_Y_ne rfl hyne, hneg]
      simp only [Formalism.L2.Th1.A.shortW]
      congr 1 <;> ring
    obtain ⟨x2, hx2⟩ : ∃ x2, x2 = (Formalism.L2.Th1.A.shortW g2 g3).toAffine.addX x x l := ⟨_, rfl⟩
    obtain ⟨y2, hy2⟩ : ∃ y2, y2 = (Formalism.L2.Th1.A.shortW g2 g3).toAffine.addY x x y l := ⟨_, rfl⟩
    have hx2' : x2 = l ^ 2 - x - x := by
      rw [hx2]; simp only [Affine.addX, Formalism.L2.Th1.A.shortW]; ring
    have hy2' : y2 = -(l * (x2 - x) + y) := by
      rw [hy2, Affine.addY, hneg, Affine.negAddY, ← hx2]
    obtain ⟨hX2, hY2⟩ := ThreeTorsionChord.dbl h2 hx hy ha4 hl' hx2' hy2'
    simp only [← hl, ← hx2, ← hy2]
    by_cases hc : x2 = x ∧ y2 = (Formalism.L2.Th1.A.shortW g2 g3).toAffine.negY x y
    · rw [Affine.Point.add_of_Y_eq hc.1 hc.2, Affine.Point.zero_def]; trivial
    · rw [Affine.Point.add_some hc]
      have hxne : x2 ≠ x := by
        intro hxe
        have hq : (Formalism.L2.Th1.A.shortW g2 g3).toAffine.Equation x2 y2 := by
          rw [hx2, hy2, hl]; exact (Affine.nonsingular_add h h hxy).1
        have hye := Affine.Y_eq_of_Y_ne hq h.1 hxe (fun hh => hc ⟨hxe, hh⟩)
        rw [hye, ← two_mul, h2y] at hY2
        exact lt_irrefl _ hY2
      have hb := ThreeTorsionChord.chordBig h2 hx hy hX2 hY2 hxne rfl
      show 1 < ‖(Formalism.L2.Th1.A.shortW g2 g3).toAffine.addX x2 x _‖
      rw [Affine.slope_of_X_ne hxne]
      simp only [Affine.addX, Formalism.L2.Th1.A.shortW]
      convert hb using 2
      ring
  have h3P : 3 • Affine.Point.some x y h = 0 := by
    refine Formalism.ELL.formal_group_points_no_prime_to_p_torsion K _ hW hD n hn _ hE ?_
    rw [smul_comm, hP, smul_zero]
  have hd1 : addOrderOf (Affine.Point.some x y h) ∣ 3 := addOrderOf_dvd_of_nsmul_eq_zero h3P
  have hd2 : addOrderOf (Affine.Point.some x y h) ∣ n := addOrderOf_dvd_of_nsmul_eq_zero hP
  have hcop : Nat.Coprime 3 n := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hen
  have h1 : addOrderOf (Affine.Point.some x y h) = 1 :=
    Nat.eq_one_of_dvd_coprimes hcop hd1 hd2
  exact Affine.Point.some_ne_zero h (AddMonoid.addOrderOf_eq_one_iff.mp h1)
end ReciprocityTheory.ChartRestriction.L1
