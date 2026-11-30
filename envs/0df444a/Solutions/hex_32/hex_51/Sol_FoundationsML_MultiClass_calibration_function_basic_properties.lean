-- Prove2me | solution 1 for FoundationsML.MultiClass.calibration_function_basic_properties
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:07:39.753115+00:00
-- url     : https://prove2.me/submissions/2665ba2a-301b-4064-94dd-616d8a520006

import Mathlib

open scoped ENNReal

theorem solution {Q F : Type*} (Dl DW : Q → F → ℝ) (v : Q → ℝ) (hv : ∀ q, 0 < v q) :
    let ΔH : ℝ → ℝ≥0∞ := fun ε =>
      ⨅ (q : Q) (f : F) (_ : ε * v q ≤ Dl q f), ENNReal.ofReal (DW q f / v q)
    Monotone ΔH ∧
    (∀ q f, ENNReal.ofReal (v q) * ΔH (Dl q f / v q) ≤ ENNReal.ofReal (DW q f)) ∧
    ((Nonempty Q ∧ (∀ q f, 0 ≤ Dl q f) ∧ ∀ q, ∀ η > 0, ∃ f, DW q f < η) → ΔH 0 = 0) := by
  intro ΔH
  refine ⟨fun ε ε' hεε' => ?_, fun q f => ?_, fun ⟨hQ, hDl, happrox⟩ => ?_⟩
  · -- larger threshold, smaller feasible set
    refine le_iInf fun q => le_iInf fun f => le_iInf fun h => ?_
    have h' : ε * v q ≤ Dl q f := le_trans (mul_le_mul_of_nonneg_right hεε' (hv q).le) h
    exact iInf_le_of_le q (iInf_le_of_le f (iInf_le_of_le h' le_rfl))
  · have hfeas : Dl q f / v q * v q ≤ Dl q f := by rw [div_mul_cancel₀ _ (hv q).ne']
    have h1 : ΔH (Dl q f / v q) ≤ ENNReal.ofReal (DW q f / v q) :=
      iInf_le_of_le q (iInf_le_of_le f (iInf_le_of_le hfeas le_rfl))
    calc ENNReal.ofReal (v q) * ΔH (Dl q f / v q)
        ≤ ENNReal.ofReal (v q) * ENNReal.ofReal (DW q f / v q) := by gcongr
      _ = ENNReal.ofReal (v q * (DW q f / v q)) := (ENNReal.ofReal_mul (hv q).le).symm
      _ = ENNReal.ofReal (DW q f) := by rw [mul_div_cancel₀ _ (hv q).ne']
  · obtain ⟨q0⟩ := hQ
    refine le_antisymm ?_ bot_le
    refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
    obtain ⟨f, hf⟩ := happrox q0 (η * v q0) (mul_pos (by exact_mod_cast hη) (hv q0))
    have hfeas : 0 * v q0 ≤ Dl q0 f := by rw [zero_mul]; exact hDl q0 f
    have h1 : ΔH 0 ≤ ENNReal.ofReal (DW q0 f / v q0) :=
      iInf_le_of_le q0 (iInf_le_of_le f (iInf_le_of_le hfeas le_rfl))
    have h2 : DW q0 f / v q0 ≤ η := by
      rw [div_le_iff₀ (hv q0)]; exact hf.le
    calc ΔH 0 ≤ ENNReal.ofReal (DW q0 f / v q0) := h1
      _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal h2
      _ = (η : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
      _ = 0 + (η : ℝ≥0∞) := (zero_add _).symm
