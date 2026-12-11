-- Prove2me | solution 1 for SingularityLab.MatrixODE.PlateauAverageNonneg.comp_affine
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:43:52.255071+00:00
-- url     : https://prove2.me/submissions/2b833c10-4d2a-478d-bbce-81a99a740f5b

import Mathlib
import Definitions.hex_f9.hex_90.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_43.hex_1f.Def_SingularityLab_C2ProofContext_MatrixODE_PlateauAverage
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Definitions.hex_3b.hex_8f.Def_SingularityLab_C2ProofContext_MatrixODE_TidalVanish

namespace SingularityLab
end SingularityLab
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
namespace SingularityLab.Scalar
end SingularityLab.Scalar
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
namespace SingularityLab.MatrixODE.HasVDerivAt
end SingularityLab.MatrixODE.HasVDerivAt
set_option linter.unusedSectionVars false
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
open SingularityLab
open SingularityLab.MatrixODE
open Matrix Finset Filter Topology Set MeasureTheory intervalIntegral
variable {d : ℕ}

theorem solution {r : ℝ → ℝ} (hr : PlateauAverageNonneg r) {a : ℝ}
    (ha : a ≠ 0) (b : ℝ) : PlateauAverageNonneg fun s => a ^ 2 * r (a * s + b) := by
  have heven : ∀ u, plateau (-u) = plateau u := by
    intro u; unfold plateau
    have e1 : -u + 2 = 2 - u := by ring
    have e2 : 2 - -u = u + 2 := by ring
    rw [e1, e2, mul_comm]
  have hpos : 0 < |a| := abs_pos.mpr ha
  have key : ∀ t₀ R : ℝ, 0 < R → plateauQ (fun s => a ^ 2 * r (a * s + b)) t₀ R
      = |a| * plateauQ r (a * t₀ + b) (|a| * R) := by
    intro t₀ R hR
    unfold plateauQ
    have h2 : ∀ t, bumpAt (a * t₀ + b) (|a| * R) (a * t + b) = bumpAt t₀ R t := by
      intro t
      unfold bumpAt
      rcases lt_or_gt_of_ne ha with h' | h'
      · rw [abs_of_neg h']
        have : (a * t + b - (a * t₀ + b)) / (-a * R) = -((t - t₀) / R) := by field_simp; ring
        rw [this, heven]
      · rw [abs_of_pos h']
        congr 1; field_simp; ring
    have h1 : ∀ t, bumpAt t₀ R t ^ 2 * (a ^ 2 * r (a * t + b)) =
        a ^ 2 * ((fun u => bumpAt (a * t₀ + b) (|a| * R) u ^ 2 * r u) (a * t + b)) := by
      intro t
      simp only [h2]; ring
    simp_rw [h1]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_add (fun u => bumpAt (a * t₀ + b) (|a| * R) u ^ 2 * r u) ha b]
    rcases lt_or_gt_of_ne ha with h' | h'
    · rw [abs_of_neg h']; simp only [smul_eq_mul]
      have e1 : a * (t₀ - 2 * R) + b = a * t₀ + b + 2 * (-a * R) := by ring
      have e2 : a * (t₀ + 2 * R) + b = a * t₀ + b - 2 * (-a * R) := by ring
      rw [e1, e2, intervalIntegral.integral_symm]
      have : a ^ 2 * a⁻¹ = a := by field_simp
      rw [← mul_assoc, this]; ring
    · rw [abs_of_pos h']; simp only [smul_eq_mul]
      have e1 : a * (t₀ - 2 * R) + b = a * t₀ + b - 2 * (a * R) := by ring
      have e2 : a * (t₀ + 2 * R) + b = a * t₀ + b + 2 * (a * R) := by ring
      rw [e1, e2]
      have : a ^ 2 * a⁻¹ = a := by field_simp
      rw [← mul_assoc, this]
  intro t₀ ε hε
  obtain ⟨R₁, hR₁, hR⟩ := hr (a * t₀ + b) (ε / |a|) (div_pos hε hpos)
  refine ⟨max 1 (R₁ / |a|), le_max_left _ _, fun R hRR => ?_⟩
  have hR0 : 0 < R := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hRR)
  rw [key t₀ R hR0]
  have h3 : R₁ ≤ |a| * R := by
    have := (le_max_right _ _).trans hRR
    rw [div_le_iff₀ hpos] at this; linarith
  have := hR _ h3
  rw [neg_div'] at this
  have h4 := mul_le_mul_of_nonneg_left this hpos.le
  have h5 : |a| * (-(ε) / |a|) = -ε := by field_simp
  rw [h5] at h4
  linarith

