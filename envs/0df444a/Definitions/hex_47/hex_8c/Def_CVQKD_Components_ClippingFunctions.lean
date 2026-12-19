-- Prove2me | Definitions.hex_47.hex_8c.Def_CVQKD_Components_ClippingFunctions
-- name    : CVQKD_Components_ClippingFunctions
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:12:54.341738+00:00
-- url     : https://prove2.me/theorems/478c048d-a4a4-555e-900e-d7ce03294ecc
-- title:
--   CVQKD Gaussian definitions for Components / ClippingFunctions
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Components.ClippingFunctions` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. The exact bounded continuous scalar filters of the approved clipping design. Square identities are asserted on nonnegative spectral values. Specifically, it provides `clipDefectScalar`, `clipDefectScalar_sq`, `continuous_clipDefectScalar`, `continuous_lowerClipScalar`, `continuous_upperClipScalar`, `lowerClipScalar`, `lowerClipScalar_sq`, `lowerClipScalar_sq_le_one`, `lowerClipScalar_weighted_loss`, `lowerClipScalar_zero`, and 5 further auxiliary declarations (15 declarations in total).
--
--   Mathematically, these definitions belong to the optical kernel, conditional/unconditional spectrum, and Gaussian coordinate decompositions layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.ClippingFunctions` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Components/ClippingFunctions.lean#L8-L66

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The exact bounded continuous scalar filters of the approved clipping design.
Square identities are asserted on nonnegative spectral values. -/
noncomputable section
namespace CVQKD.Components

def lowerClipScalar (α x : ℝ) : ℝ := Real.sqrt (min 1 (x / α))
def upperClipScalar (β x : ℝ) : ℝ := Real.sqrt (β / max β x)
def clipDefectScalar (f : ℝ → ℝ) (x : ℝ) : ℝ := Real.sqrt (1 - (f x) ^ 2)

theorem continuous_lowerClipScalar (α : ℝ) : Continuous (lowerClipScalar α) := by
  unfold lowerClipScalar
  fun_prop

theorem continuous_upperClipScalar {β : ℝ} (hβ : 0 < β) :
    Continuous (upperClipScalar β) := by
  exact Real.continuous_sqrt.comp (continuous_const.div (continuous_const.max continuous_id)
    (fun x => ne_of_gt (lt_of_lt_of_le hβ (le_max_left β x))))

theorem continuous_clipDefectScalar {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (clipDefectScalar f) :=
  Real.continuous_sqrt.comp (continuous_const.sub (hf.pow 2))

theorem lowerClipScalar_sq {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    (lowerClipScalar α x) ^ 2 = min 1 (x / α) :=
  Real.sq_sqrt (le_min zero_le_one (div_nonneg hx hα.le))

theorem upperClipScalar_sq {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    (upperClipScalar β x) ^ 2 = β / max β x :=
  Real.sq_sqrt (div_nonneg hβ.le (hβ.le.trans (le_max_left β x)))

theorem lowerClipScalar_sq_le_one {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    (lowerClipScalar α x) ^ 2 ≤ 1 := by
  rw [lowerClipScalar_sq hα hx]
  exact min_le_left _ _

theorem upperClipScalar_sq_le_one {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    (upperClipScalar β x) ^ 2 ≤ 1 := by
  rw [upperClipScalar_sq hβ]
  exact (div_le_one (lt_of_lt_of_le hβ (le_max_left β x))).mpr (le_max_left β x)

theorem clipDefectScalar_sq {f : ℝ → ℝ} {x : ℝ} (hf : (f x) ^ 2 ≤ 1) :
    (clipDefectScalar f x) ^ 2 = 1 - (f x) ^ 2 :=
  Real.sq_sqrt (sub_nonneg.mpr hf)

theorem lowerClipScalar_weighted_loss {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    x * (clipDefectScalar (lowerClipScalar α) x) ^ 2 = x * (1 - min 1 (x / α)) := by
  rw [clipDefectScalar_sq (lowerClipScalar_sq_le_one hα hx), lowerClipScalar_sq hα hx]

theorem upperClipScalar_weighted_loss {β x : ℝ} (hβ : 0 < β) :
    x * (clipDefectScalar (upperClipScalar β) x) ^ 2 = max (x - β) 0 := by
  rw [clipDefectScalar_sq (upperClipScalar_sq_le_one hβ x), upperClipScalar_sq hβ]
  by_cases hx : x ≤ β
  · rw [max_eq_left hx, div_self hβ.ne', sub_self, mul_zero, max_eq_right (sub_nonpos.mpr hx)]
  · have hbx : β ≤ x := le_of_not_ge hx
    have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le hβ hbx)
    rw [max_eq_right hbx, max_eq_left (sub_nonneg.mpr hbx)]
    field_simp

@[simp] theorem lowerClipScalar_zero (α : ℝ) : lowerClipScalar α 0 = 0 := by
  simp [lowerClipScalar]

theorem upperClipScalar_eq_one {β x : ℝ} (hβ : 0 < β) (hx : x ≤ β) :
    upperClipScalar β x = 1 := by
  simp [upperClipScalar, max_eq_left hx, div_self hβ.ne']

end CVQKD.Components


