-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.lemS_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T10:15:21.275752+00:00
-- url     : https://prove2.me/submissions/34158999-e4c6-4ea7-a4fd-c2d3a7e25ebf

import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_37.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GaussianTailBound
import Definitions.hex_05.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_RSubMean
import Definitions.hex_f6.hex_67.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_LemmaSA
import Definitions.hex_b1.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_LemmaSB
import Definitions.hex_19.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_LemmaS
import Theorems.hex_46.hex_54.Thm_ReciprocityTheory_ChartRestriction_G_I2_lemS_pack
import Theorems.hex_0b.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_I2_firstMinimum_le_norm
import Theorems.hex_ee.hex_59.Thm_ReciprocityTheory_ChartRestriction_G_I2_firstMinimum_pos
import Theorems.hex_b3.hex_85.Thm_ReciprocityTheory_ChartRestriction_G_I2_lemS_cover
import Theorems.hex_2f.hex_ac.Thm_ReciprocityTheory_ChartRestriction_G_I2_lemS_local
import Theorems.hex_5c.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_I2_lemS_vol_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open MeasureTheory Complex Metric
noncomputable section
variable {ι : Type} [Fintype ι]
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution (hP : Ext.PackingCount) : GSupStatement := by
  intro ι _ Y q hq F hF v
  set N := Fintype.card ι with hNdef
  set ρ := Real.sqrt (2 * N) / Real.sqrt (q * Real.pi) with hρ
  set K := (1 + 4 * Real.sqrt (2 * N) / (Real.sqrt (q * Real.pi) * Y.la1)) ^ (2 * N) with hKdef
  have hρ0 : 0 ≤ ρ := by positivity
  have hK : ∀ S : Finset (EuclideanSpace ℂ ι), (∀ a ∈ S, ‖a‖ ≤ ρ) →
      (∀ a ∈ S, ∀ b ∈ S, a - b ∈ lat Y.b) → (S.card : ℝ) ≤ K := by
    intro S hS hSl
    rcases Nat.eq_zero_or_pos N with hN | hN
    · have hE : IsEmpty ι := Fintype.card_eq_zero_iff.mp hN
      have hsub : ∀ a b : EuclideanSpace ℂ ι, a = b := fun a b =>
        PiLp.ext (fun i => isEmptyElim i)
      have : S.card ≤ 1 := Finset.card_le_one.mpr (fun a _ b _ => hsub a b)
      rw [hKdef, hN, mul_zero, pow_zero]
      exact_mod_cast this
    · have hla := firstMinimum_pos Y hN
      have := lemS_pack hP S Y.la1 ρ hla hρ0 hS (fun a ha b hb hab =>
        firstMinimum_le_norm Y (hSl a ha b hb) (sub_ne_zero.mpr hab))
      have e : 4 * Real.sqrt (2 * N) / (Real.sqrt (q * Real.pi) * Y.la1) = 4 * ρ / Y.la1 := by
        rw [hρ, mul_div_assoc', div_div]
      rw [hKdef, e]
      exact this
  have hK0 : 0 ≤ K := by simpa using hK ∅ (by simp) (by simp)
  have h1 := lemS_local q hq F hF.1 v
  have h2 := lemS_cover Y q hF v ρ K hK
  set D := ZSpan.fundamentalDomain Y.b with hDdef
  have hvol := lemS_vol_le Y
  have hvol0 : volume D ≠ 0 := ZSpan.measure_fundamentalDomain_ne_zero Y.b
  have hvr : 0 < volume.real D := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hvol0 (ne_top_of_le_ne_top ENNReal.one_ne_top hvol)
  have hvr1 : volume.real D ≤ 1 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hvol)
  have hl2 : Y.l2 q F = (volume.real D)⁻¹ * ∫ u in D, Y.ptN2 q F u := by
    rw [GT.l2, setAverage_eq, smul_eq_mul]
  have hD0 : 0 ≤ ∫ u in D, Y.ptN2 q F u :=
    setIntegral_nonneg (ZSpan.fundamentalDomain_measurableSet Y.b)
      (fun u _ => by simp only [GT.ptN2]; positivity)
  have hID : ∫ u in D, Y.ptN2 q F u ≤ Y.l2 q F := by
    rw [hl2]
    exact le_mul_of_one_le_left hD0 ((one_le_inv₀ hvr).mpr hvr1)
  have hq0 : 0 ≤ 2 * (q : ℝ) ^ N := by positivity
  calc Y.ptN2 q F v ≤ 2 * (q : ℝ) ^ N * ∫ u in closedBall v ρ, Y.ptN2 q F u := h1
    _ ≤ 2 * (q : ℝ) ^ N * (K * ∫ u in D, Y.ptN2 q F u) := mul_le_mul_of_nonneg_left h2 hq0
    _ ≤ 2 * (q : ℝ) ^ N * (K * Y.l2 q F) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hID hK0) hq0
    _ = 2 * (q : ℝ) ^ N * K * Y.l2 q F := by ring
end ReciprocityTheory.ChartRestriction.G.I2
