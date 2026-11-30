-- Prove2me | solution 1 for Nikodym.Scaffold.eq_zero_of_map_eq_zero_of_small
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:50:11.353888+00:00
-- url     : https://prove2.me/submissions/610b8a38-b596-4c4d-8dd7-d3ea7df665f6

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_06.hex_dd.Def_Nikodym_Construction_ProductCriterion
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
import Theorems.hex_14.hex_e6.Thm_Nikodym_Scaffold_one_le_M
import Theorems.hex_d8.hex_d1.Thm_Nikodym_Scaffold_eq_zero_of_map_eq_zero_of_lt_M
import Theorems.hex_87.hex_d8.Thm_Nikodym_Scaffold_rho_pos
import Theorems.hex_9f.hex_3f.Thm_Nikodym_Scaffold_rho_mul_le
import Theorems.hex_6a.hex_06.Thm_Nikodym_Scaffold_rho_le

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ γ : ℝ}
namespace Nikodym.Scaffold
theorem _root_.solution (S : Scaffold b σ φ K₀ K₁) (hn : Fintype.card ι = n)
    (hn1 : 1 ≤ n) (hqF : Fintype.card F = q) (hq1 : 1 ≤ q)
    (hρ : ρ = 1 / (100 * (k + 1) * Real.sqrt n)) (hγ : γ = 1 / 10) {δ : R}
    (hδ : ∀ i, |σ i δ| ≤ 2 * γ * Params.M n q + 2 * ρ ^ 2 * (k + 1) * Params.M n q)
    (h0 : φ δ = 0) : δ = 0 := by
  refine S.eq_zero_of_map_eq_zero_of_lt_M hn hn1 hqF hq1 ?_ hδ h0
  have hM : (1 : ℝ) ≤ Params.M n q := by exact_mod_cast one_le_M hn1 hq1
  have h1 := rho_mul_le hn1 hρ
  have h2 := rho_le hn1 hρ
  have h0 := (rho_pos hn1 hρ).le
  have h3 : ρ ^ 2 * (k + 1) ≤ 1 / 10000 := by nlinarith
  rw [hγ]
  nlinarith
end Nikodym.Scaffold
