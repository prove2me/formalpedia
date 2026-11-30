-- Prove2me | solution 1 for Nikodym.Scaffold.eq_of_map_base_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:58:18.099302+00:00
-- url     : https://prove2.me/submissions/5ebcf4d2-cec1-4d24-a002-e66ce6abe648

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_06.hex_dd.Def_Nikodym_Construction_ProductCriterion
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
import Theorems.hex_14.hex_e6.Thm_Nikodym_Scaffold_one_le_M
import Theorems.hex_c5.hex_5d.Thm_Nikodym_Scaffold_eq_of_map_eq_of_box
import Theorems.hex_87.hex_d8.Thm_Nikodym_Scaffold_rho_pos
import Theorems.hex_9f.hex_3f.Thm_Nikodym_Scaffold_rho_mul_le
import Theorems.hex_95.hex_64.Thm_Nikodym_Scaffold_two_rho_sqrt_lt_one
import Theorems.hex_f3.hex_c8.Thm_Nikodym_Scaffold_base_injOn
import Theorems.hex_d6.hex_3a.Thm_P2M_Nikodym_Scaffold_abs_base_le_M__5ba8dd0c8208


set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ γ : ℝ}
namespace Nikodym.Scaffold
theorem _root_.solution (S : Scaffold b σ φ K₀ K₁) (hn : Fintype.card ι = n) (hn1 : 1 ≤ n)
    (hqF : Fintype.card F = q) (hq1 : 1 ≤ q) (hρ : ρ = 1 / (100 * (k + 1) * Real.sqrt n))
    {w w' : Fin k → R} (hw : w ∈ digitSpace S n q k ρ) (hw' : w' ∈ digitSpace S n q k ρ)
    (h : φ (base n q k w) = φ (base n q k w')) : w = w' := by
  have hρ0 : 0 ≤ ρ := (rho_pos hn1 hρ).le
  have hbase : base n q k w = base n q k w' := by
    refine S.eq_of_map_eq_of_box hn hn1 hqF hq1 (T := ρ * (k + 1) * Params.M n q) ?_
      (abs_base_le_M' S hn1 hq1 hρ0 hw) (abs_base_le_M' S hn1 hq1 hρ0 hw') h
    have hM : (1 : ℝ) ≤ Params.M n q := by exact_mod_cast one_le_M hn1 hq1
    have := rho_mul_le hn1 hρ
    nlinarith
  exact base_injOn S (hn ▸ two_rho_sqrt_lt_one hn1 hρ) hq1 hw hw' hbase
end Nikodym.Scaffold
