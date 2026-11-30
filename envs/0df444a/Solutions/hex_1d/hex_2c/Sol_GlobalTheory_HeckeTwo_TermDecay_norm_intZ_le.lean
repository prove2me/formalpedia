-- Prove2me | solution 1 for GlobalTheory.HeckeTwo.TermDecay.norm_intZ_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T17:41:46.51903+00:00
-- url     : https://prove2.me/submissions/f21a42b9-2456-49cb-9c05-75c2d229a995

import Mathlib
import Definitions.hex_0e.hex_a6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OmegaFactorization
import Definitions.hex_ba.hex_62.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PartialZetaFunctionalEquation_ee0156e8c041b1a2
import Definitions.hex_6d.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KFacDifferentiable
import Definitions.hex_dc.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnHeckeEisensteinFourierTerm
import Definitions.hex_a9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntZEqFourier
import Definitions.hex_d1.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormHeckeTermDecayFourierIntegralLe
import Theorems.hex_8d.hex_e6.Thm_GlobalTheory_HeckeTwo_TermDecay_norm_qZ_mul_exp
import Theorems.hex_e9.hex_8d.Thm_GlobalTheory_HeckeTwo_TermDecay_integral_rpow_sq_add_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex
open scoped nonZeroDivisors ContDiff
open GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization GlobalTheory.HeckeTwo GlobalTheory.HeckeTwo.TermDecay
noncomputable section
open GlobalTheory GlobalTheory.HeckeTwo GlobalTheory.HeckeTwo.TermDecay
namespace GlobalTheory.HeckeTwo.TermDecay
theorem _root_.solution : ∀ K : Set ℂ, IsCompact K → K ⊆ halfPlane → ∀ (a : ℤ) (b m : ℕ), 2 ≤ a + 2 * b → ∃ C : ℝ,
    ∀ σ ∈ K, ∀ ν y : ℝ, y ≠ 0 →
      ‖intZ σ ν a b m y‖ ≤ C * |y| ^ ((m : ℝ) + 1 - a - 2 * b - 2 * σ.re) := by
  intro K hK hKH a b m hab
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun σ hσ => by simp at hσ⟩
  obtain ⟨σ₀, hσ₀K, hmin⟩ := hK.exists_isMinOn hne Complex.continuous_re.continuousOn
  have hσ₀ : -1 / 2 < σ₀.re := hKH hσ₀K
  have hab' : (2 : ℝ) ≤ a + 2 * b := by exact_mod_cast hab
  set e₀ : ℝ := (a : ℝ) / 2 + b + σ₀.re with he₀
  have he₀1 : 1 / 2 < e₀ := by rw [he₀]; linarith
  have hg₀ : MeasureTheory.Integrable (fun s : ℝ => (1 + s ^ 2) ^ (-e₀)) := by
    have := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := MeasureTheory.volume) (r := 2 * e₀) (by simp; linarith)
    refine this.congr (MeasureTheory.ae_of_all _ fun s => ?_)
    simp only [Real.norm_eq_abs, sq_abs]
    congr 1
    ring
  refine ⟨∫ s : ℝ, (1 + s ^ 2) ^ (-e₀), ?_⟩
  intro σ hσ ν y hy
  set e : ℝ := (a : ℝ) / 2 + b + σ.re with he
  have hee : e₀ ≤ e := by
    have := hmin hσ
    simp only [Set.mem_setOf_eq] at this
    rw [he, he₀]; linarith
  have hc : 0 < |y| := abs_pos.2 hy
  have hmono : (∫ s : ℝ, (1 + s ^ 2) ^ (-e)) ≤ ∫ s : ℝ, (1 + s ^ 2) ^ (-e₀) :=
    MeasureTheory.integral_mono_of_nonneg (MeasureTheory.ae_of_all _ fun s => by positivity) hg₀
      (MeasureTheory.ae_of_all _ fun s =>
        Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg s]) (by linarith))
  calc ‖intZ σ ν a b m y‖
      ≤ ∫ t : ℝ, ‖qZ σ a b m y t * Complex.exp (-(2 * (Real.pi : ℂ) * I * (ν : ℂ) * (t : ℂ)))‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ = ∫ t : ℝ, (t ^ 2 + y ^ 2) ^ (-e) * |y| ^ m := by
        simp_rw [norm_qZ_mul_exp σ ν a b m hy]
        rw [he]
    _ = (|y| ^ (1 - 2 * e) * ∫ s : ℝ, (1 + s ^ 2) ^ (-e)) * |y| ^ m := by
        rw [MeasureTheory.integral_mul_const, integral_rpow_sq_add_sq e hy]
    _ ≤ (|y| ^ (1 - 2 * e) * ∫ s : ℝ, (1 + s ^ 2) ^ (-e₀)) * |y| ^ m := by
        gcongr
    _ = (∫ s : ℝ, (1 + s ^ 2) ^ (-e₀)) * |y| ^ ((m : ℝ) + 1 - a - 2 * b - 2 * σ.re) := by
        rw [← Real.rpow_natCast, mul_comm (|y| ^ (1 - 2 * e)), mul_assoc, ← Real.rpow_add hc, he]
        congr 2
        ring
end GlobalTheory.HeckeTwo.TermDecay
