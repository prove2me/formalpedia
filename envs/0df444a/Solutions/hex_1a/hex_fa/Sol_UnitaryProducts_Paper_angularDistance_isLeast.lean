-- Prove2me | solution 1 for UnitaryProducts.Paper.angularDistance_isLeast
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:28:27.145676+00:00
-- url     : https://prove2.me/submissions/13a33a17-3ac6-473c-b924-a5ae6f0cadbf

module
public import Definitions.hex_d4.hex_e6.Def_UnitaryProducts_Spectral_BandTransfer
public import Definitions.hex_15.hex_65.Def_UnitaryProducts_Spectral_SampledWidth
public import Definitions.hex_4f.hex_63.Def_UnitaryProducts_Walks_BandMultiplicity
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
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
open Complex Set Real
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper
theorem _root_.solution (θ φ : ℝ) :
    IsLeast (Set.range (fun k : ℤ ↦ |θ-φ+2*π*k|)) (angularDistance θ φ) := by
  let q := toIcoDiv Real.two_pi_pos (-π) (θ-φ)
  let u := toIcoMod Real.two_pi_pos (-π) (θ-φ)
  have hq : θ-φ = (q : ℝ)*(2*π)+u :=
    (toIcoDiv_mul_sub_toIcoMod Real.two_pi_pos (-π) (θ-φ)).symm
  have hu₁ : -π ≤ u := left_le_toIcoMod Real.two_pi_pos (-π) (θ-φ)
  have hu₂ : u < π := by
    have := toIcoMod_lt_right Real.two_pi_pos (-π) (θ-φ)
    dsimp [u]
    linarith
  have hu : |u| ≤ π := abs_le.mpr ⟨hu₁, hu₂.le⟩
  change IsLeast (Set.range (fun k : ℤ ↦ |θ-φ+2*π*k|)) |u|
  refine ⟨⟨-q, ?_⟩, ?_⟩
  · change |θ-φ+2*π*((-q : ℤ):ℝ)| = |u|
    rw [Int.cast_neg, hq]
    congr 1
    ring
  · rintro g ⟨k, rfl⟩
    change |u| ≤ |θ-φ+2*π*(k:ℝ)|
    rcases lt_trichotomy (q+k) 0 with h | h | h
    · have hn : (q : ℝ)+(k : ℝ) ≤ -1 := by exact_mod_cast (show q+k ≤ -1 by omega)
      have hb : π ≤ -(θ-φ+2*π*k) := by
        have hm := mul_le_mul_of_nonneg_left hn Real.two_pi_pos.le
        linarith
      exact hu.trans (hb.trans (neg_le_abs _))
    · have hn : (q : ℝ)+(k : ℝ) = 0 := by exact_mod_cast h
      have he : θ-φ+2*π*k = u := by
        have hm := congrArg (fun x : ℝ ↦ 2 * π * x) hn
        linarith
      rw [he]
    · have hn : (1 : ℝ) ≤ (q : ℝ)+(k : ℝ) := by exact_mod_cast (show 1 ≤ q+k by omega)
      have hb : π ≤ θ-φ+2*π*k := by
        have hm := mul_le_mul_of_nonneg_left hn Real.two_pi_pos.le
        linarith
      exact hu.trans (hb.trans (le_abs_self _))
end UnitaryProducts.Paper
