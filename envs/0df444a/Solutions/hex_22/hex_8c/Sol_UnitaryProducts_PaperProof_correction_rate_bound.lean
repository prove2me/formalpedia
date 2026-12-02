-- Prove2me | solution 1 for UnitaryProducts.PaperProof.correction_rate_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:40:13.684868+00:00
-- url     : https://prove2.me/submissions/9a8eccc7-2fdc-48d5-9e12-622b1c332094

module
public import Definitions.hex_5e.hex_20.Def_UnitaryProducts_Evolution_PiecewiseDressedComparison
public import Definitions.hex_3e.hex_52.Def_UnitaryProducts_Prose_LocalSteps
public import Definitions.hex_39.hex_4c.Def_UnitaryProducts_Prose_Preliminaries
public import Definitions.hex_05.hex_7e.Def_UnitaryProducts_PaperProof_Steps2
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Theorems.hex_d1.hex_ce.Thm_UnitaryProducts_Paper_comparison_with_jumps
public import Theorems.hex_cc.hex_1d.Thm_UnitaryProducts_Prose_unitary_difference_norm
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {T : ℕ} (hT : 0 < T)
    (p : ℕ → ℝ) (hp : Monotone p) (ha : p 0 = 0) (hb : p (T + 1) = T)
    (K G U V R : ℝ → 𝕄) (Y : ℕ → ℝ → 𝕄) (S : Set ℝ) (hS : S.Countable)
    (hU : IsEvolution K U 0 T) (hV : IsEvolution G V 0 T)
    (hRi : IntervalIntegrable R volume 0 T)
    (hYc : ∀ j ≤ T, ContinuousOn (Y j) (Icc (p j) (p (j + 1))))
    (hYd : ∀ j ≤ T, ∀ t ∈ Ioo (p j) (p (j + 1)), t ∉ S →
      HasDerivAt (Y j) (K t - G t - I • (K t * Y j t - Y j t * G t) - R t) t)
    (cR c₀ c₁ cJ : ℝ)
    (hres : ∀ t ∈ Icc (0 : ℝ) T, ‖R t‖ ≤ cR / (T : ℝ) ^ 2)
    (hleft : ‖Y 0 0‖ ≤ c₀ / T) (hright : ‖Y T T‖ ≤ c₁ / T)
    (hjump : ∀ j < T, ‖Y (j + 1) (p (j + 1)) - Y j (p (j + 1))‖ ≤
      cJ / (T : ℝ) ^ 2) :
    ‖V T - U T‖ ≤ (cR + c₀ + c₁ + cJ) / T := by
  have ht : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hcontract (t : ℝ) (htm : t ∈ Icc (0 : ℝ) T) (A : 𝕄) :
      ‖star (U t) * A * V t‖ = ‖A‖ := by
    have hu := Matrix.mem_unitaryGroup_iff'.mpr (hU.2.2.1 t htm)
    have hv := Matrix.mem_unitaryGroup_iff'.mpr (hV.2.2.1 t htm)
    rw [CStarRing.norm_mul_mem_unitary _ hv,
      CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hu)]
  have hintegral : ‖∫ t in (0 : ℝ)..T, star (U t) * R t * V t‖ ≤
      (T : ℝ) * (cR / (T : ℝ) ^ 2) := by
    have hbound := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) ht.le
      (Filter.Eventually.of_forall fun t ht' ↦
        (hcontract t (Ioc_subset_Icc_self ht') (R t)).le.trans
          (hres t (Ioc_subset_Icc_self ht')))
      (intervalIntegrable_const (c := cR / (T : ℝ) ^ 2))
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hbound
  have hsum : ‖∑ j ∈ Finset.range T,
      star (U (p (j + 1))) * (Y (j + 1) (p (j + 1)) - Y j (p (j + 1))) *
        V (p (j + 1))‖ ≤ (T : ℝ) * (cJ / (T : ℝ) ^ 2) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range T, cJ / (T : ℝ) ^ 2 := by
        apply norm_sum_le_of_le
        intro j hj
        have hjT := Finset.mem_range.mp hj
        have hpoint : p (j + 1) ∈ Icc (0 : ℝ) T :=
          ⟨ha ▸ hp (Nat.zero_le _), hb ▸ hp (by omega)⟩
        exact (hcontract _ hpoint _).le.trans (hjump j hjT)
      _ = _ := by simp
  have hidentity := comparison_with_jumps T p hp ha hb K G U V R Y S hS hU hV hRi hYc hYd
  simp only [smul_sub, ← add_sub_assoc] at hidentity
  have hu := Matrix.mem_unitaryGroup_iff'.mpr (hU.2.2.1 T ⟨ht.le, le_rfl⟩)
  rw [Prose.unitary_difference_norm ⟨U T, hu⟩, hidentity,
    intervalIntegral.integral_smul, add_sub_assoc, ← smul_sub, ← smul_add, ← smul_sub,
    norm_smul, Complex.norm_I, one_mul]
  have hboundary : ‖star (U T) * Y T T * V T - Y 0 0‖ ≤ c₁ / T + c₀ / T :=
    norm_sub_le_of_le ((hcontract T ⟨ht.le, le_rfl⟩ _).le.trans hright) hleft
  calc
    _ ≤ (T : ℝ) * (cR / (T : ℝ) ^ 2) + (c₁ / T + c₀ / T) +
        (T : ℝ) * (cJ / (T : ℝ) ^ 2) :=
      norm_sub_le_of_le (norm_add_le_of_le hintegral hboundary) hsum
    _ = _ := by field_simp; ring
end UnitaryProducts.PaperProof
