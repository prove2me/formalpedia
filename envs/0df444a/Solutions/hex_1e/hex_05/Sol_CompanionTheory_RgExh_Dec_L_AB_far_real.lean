-- Prove2me | solution 1 for CompanionTheory.RgExh.Dec.L.AB.far_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:29:53.183243+00:00
-- url     : https://prove2.me/submissions/4af4db9a-3a6a-406d-9fa2-315cb3dc4c3a

import Definitions.hex_50.hex_6c.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HilbertSchmidtNorms_LineCurve
import Definitions.hex_47.hex_ce.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HilbertSchmidtNorms_AbsoluteL2OfLineChain
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped ENNReal
open CompanionTheory CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L CompanionTheory.RgExh.Dec.L.AB
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool} {S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ → ℂ)} {m : ℕ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℂ} {ν : ∀ j, Measure (PSub ε (A j))} {τ : Fin m → S7.UJ ε → ℝ}
    {r : Fin m → ℝ} {Z : Fin m → Finset ℂ} {M c₁ R₀ C : ℝ}
namespace CompanionTheory.RgExh.Dec.L.AB
theorem _root_.solution (a b C c₁ s w c'' r t τy τx : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hlow : C⁻¹ * Real.exp (2 * t) * b ≤ a) (hup : a ≤ C * Real.exp (2 * t) * b)
    (hlog : c₁ * Real.log a ≤ τy) (hτ : τy = τx + t) (hτx : τx < 1) (hc₁ : 0 < c₁)
    (hs : s ≤ 0) (hw1 : s ≤ w) (hw2 : w ≤ s + 2 * c₁ * c'') (hc0 : 0 < c'') :
    a ^ w * Real.exp (2 * r * t) ≤ (C ^ (-s) * Real.exp (2 * c'')) * b ^ s * Real.exp (2 * (r + s + c'') * t) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hC : 0 < C := by
    by_contra hC'
    have hC : C ≤ 0 := not_lt.mp hC'
    have : C * Real.exp (2 * t) * b ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hC (Real.exp_pos _).le) hb0.le
    linarith
  have hloga : 0 ≤ Real.log a := Real.log_nonneg ha
  have hτy0 : 0 ≤ τy := le_trans (mul_nonneg hc₁.le hloga) hlog

  have h1 : a ^ (w - s) ≤ Real.exp (2 * c'' * (1 + t)) := by
    rw [Real.rpow_def_of_pos ha0]
    apply Real.exp_le_exp.mpr
    have hl : Real.log a ≤ τy / c₁ := by rw [le_div_iff₀ hc₁]; linarith
    calc Real.log a * (w - s) ≤ τy / c₁ * (w - s) := mul_le_mul_of_nonneg_right hl (by linarith)
      _ ≤ τy / c₁ * (2 * c₁ * c'') := mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hτy0 hc₁.le)
      _ = 2 * c'' * τy := by field_simp
      _ ≤ 2 * c'' * (1 + t) := by apply mul_le_mul_of_nonneg_left _ (by linarith); linarith

  have h2 : a ^ s ≤ C ^ (-s) * Real.exp (2 * t * s) * b ^ s := by
    have hpos : 0 < C⁻¹ * Real.exp (2 * t) * b := by positivity
    calc a ^ s ≤ (C⁻¹ * Real.exp (2 * t) * b) ^ s := Real.rpow_le_rpow_of_nonpos hpos hlow hs
      _ = C ^ (-s) * Real.exp (2 * t * s) * b ^ s := by
        rw [Real.mul_rpow (by positivity) hb0.le, Real.mul_rpow (by positivity) (Real.exp_pos _).le,
          Real.inv_rpow hC.le, Real.rpow_neg hC.le, ← Real.exp_mul]
  have hsplit : a ^ w = a ^ s * a ^ (w - s) := by
    rw [← Real.rpow_add ha0]; ring_nf
  rw [hsplit]
  calc a ^ s * a ^ (w - s) * Real.exp (2 * r * t)
      ≤ (C ^ (-s) * Real.exp (2 * t * s) * b ^ s) * Real.exp (2 * c'' * (1 + t)) * Real.exp (2 * r * t) := by
        gcongr
    _ = (C ^ (-s) * Real.exp (2 * c'')) * b ^ s * Real.exp (2 * (r + s + c'') * t) := by
        have : Real.exp (2 * t * s) * Real.exp (2 * c'' * (1 + t)) * Real.exp (2 * r * t) =
            Real.exp (2 * c'') * Real.exp (2 * (r + s + c'') * t) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
        calc C ^ (-s) * Real.exp (2 * t * s) * b ^ s * Real.exp (2 * c'' * (1 + t)) * Real.exp (2 * r * t)
            = C ^ (-s) * b ^ s * (Real.exp (2 * t * s) * Real.exp (2 * c'' * (1 + t)) * Real.exp (2 * r * t)) := by ring
          _ = _ := by rw [this]; ring
end CompanionTheory.RgExh.Dec.L.AB
