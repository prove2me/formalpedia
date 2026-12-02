-- Prove2me | solution 1 for UnitaryProducts.PaperProof.gap_added_term_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:45:48.352284+00:00
-- url     : https://prove2.me/submissions/f61fa50f-188c-4435-9d27-429667f1de74

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_9c.hex_25.Def_UnitaryProducts_PaperProof_GapAdapted
public import Theorems.hex_c4.hex_c4.Thm_UnitaryProducts_PaperProof_gap_coefficients_nonneg
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Real Set Matrix MeasureTheory Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin (d + 1)) (𝕜 := ℂ)
namespace UnitaryProducts.PaperProof
theorem _root_.solution {p K Γstar cp D e₀ e₁ T : ℝ}
    (hp : 1 < p) (hK : 0 ≤ K) (hstar : 0 < Γstar) (hstar2 : Γstar ≤ 2)
    (hcp0 : 0 ≤ cp) (hcp : cp ≤ p * K * Γstar ^ (1 - p) / (p - 1))
    (hD0 : 0 ≤ D) (hD : D ≤ 2) (he₀ : e₀ ≤ 2 ^ p) (he₁ : e₁ ≤ 2 ^ p)
    (he0 : 0 ≤ e₀) (he1 : 0 ≤ e₁) (hT : 0 < T) :
    let c₀ := cellConstant 2
    let b := cellConstant 2 / 4 + 1 / 64 + 2 * deriv frameMult 2
    cp * D / T * (c₀ * (e₀ + e₁) + 4 ^ p * (p / 24 + p * frameMult 2 + b) * cp * D) ≤
      gapOrderCoefficient p K * Γstar ^ (2 - 2 * p) / T := by
  intro c₀ b
  let A := p * K / (p - 1)
  let B := p / 24 + p * frameMult 2 + b
  have hp0 : 0 ≤ p := by linarith
  have hA : 0 ≤ A := div_nonneg (mul_nonneg hp0 hK) (by linarith)
  have hc₀ : 0 ≤ c₀ := gap_coefficients_nonneg.1
  have hb : 0 ≤ b := gap_coefficients_nonneg.2.2
  have hN := gap_coefficients_nonneg.2.1
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hcp' : cp ≤ A * Γstar ^ (1 - p) := by simpa only [A, div_mul_eq_mul_div] using hcp
  have hpower : Γstar ^ (1 - p) ≤ 2 ^ (p - 1) * Γstar ^ (2 - 2 * p) := by
    calc
      _ = Γstar ^ (p - 1) * Γstar ^ (2 - 2 * p) := by
        rw [← Real.rpow_add hstar]
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hstar.le hstar2 (by linarith)) (Real.rpow_nonneg hstar.le _)
  have hlinear : cp ≤ A * 2 ^ (p - 1) * Γstar ^ (2 - 2 * p) :=
    hcp'.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hpower hA)
  have hsquare : cp ^ 2 ≤ A ^ 2 * Γstar ^ (2 - 2 * p) := by
    have h := pow_le_pow_left₀ hcp0 hcp' 2
    rw [mul_pow] at h
    have he : (Γstar ^ (1 - p)) ^ 2 = Γstar ^ (2 - 2 * p) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hstar.le]
      congr 1
      norm_num
      ring
    simpa only [he] using h
  calc
    _ ≤ cp * 2 / T * (c₀ * (2 ^ p + 2 ^ p) + 4 ^ p * B * cp * 2) := by
      dsimp only [B]
      gcongr
    _ = (4 * c₀ * 2 ^ p * cp + 4 * 4 ^ p * B * cp ^ 2) / T := by ring
    _ ≤ (4 * c₀ * 2 ^ p * (A * 2 ^ (p - 1) * Γstar ^ (2 - 2 * p)) +
        4 * 4 ^ p * B * (A ^ 2 * Γstar ^ (2 - 2 * p))) / T := by
      gcongr
    _ = _ := by dsimp only [gapOrderCoefficient, A, B, c₀, b]; ring
end UnitaryProducts.PaperProof
