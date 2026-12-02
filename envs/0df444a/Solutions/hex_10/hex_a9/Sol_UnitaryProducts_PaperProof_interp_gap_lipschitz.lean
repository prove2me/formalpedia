-- Prove2me | solution 1 for UnitaryProducts.PaperProof.interp_gap_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:21:07.108356+00:00
-- url     : https://prove2.me/submissions/7cca2c49-5b35-4f62-8502-5b595d81263e

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_9c.hex_25.Def_UnitaryProducts_PaperProof_GapAdapted
public import Theorems.hex_2a.hex_1b.Thm_UnitaryProducts_PaperProof_gapEigen_lipschitz
public import Theorems.hex_aa.hex_ee.Thm_UnitaryProducts_PaperProof_gap_first_excited_fixed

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
theorem _root_.solution {H₀ H₁ : 𝕄}
    (h₀ : H₀.IsHermitian) (h₁ : H₁.IsHermitian) (Γ : ℝ → ℝ) {g : ℝ}
    (hg : 0 < g) (hΓ : ∀ x ∈ Icc (0 : ℝ) 1, IsLeastGap H₀ H₁ h₀ h₁ x (Γ x))
    (hlow : ∀ x ∈ Icc (0 : ℝ) 1, g ≤ Γ x)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    |Γ x - Γ y| ≤ 2 * ‖H₁ - H₀‖ * |x - y| := by
  obtain ⟨k, hk⟩ := gap_first_excited_fixed h₀ h₁ Γ hg hΓ hlow
  rw [hk x hx, hk y hy]
  have hfirst := gapEigen_lipschitz h₀ h₁ k x y
  have hlast := gapEigen_lipschitz h₀ h₁ (Fin.last d) x y
  calc
    _ = |(gapEigen H₀ H₁ h₀ h₁ k x - gapEigen H₀ H₁ h₀ h₁ k y) -
        (gapEigen H₀ H₁ h₀ h₁ (Fin.last d) x - gapEigen H₀ H₁ h₀ h₁ (Fin.last d) y)| := by
      congr 1
      ring
    _ ≤ _ := (abs_sub _ _).trans (by linarith)
end UnitaryProducts.PaperProof
