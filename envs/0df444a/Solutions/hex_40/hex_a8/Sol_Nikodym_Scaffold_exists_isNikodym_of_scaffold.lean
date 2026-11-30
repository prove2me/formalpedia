-- Prove2me | solution 1 for Nikodym.Scaffold.exists_isNikodym_of_scaffold
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:28:40.416551+00:00
-- url     : https://prove2.me/submissions/e0c0a17b-e21e-44d1-9f69-64b455198299

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
import Definitions.hex_8a.hex_88.Def_Nikodym_Construction_Count
import Theorems.hex_4f.hex_5f.Thm_P2M_Nikodym_Scaffold_rho_pos__69af7f89fa90
import Theorems.hex_4d.hex_88.Thm_Nikodym_Scaffold_card_prod_ge
import Theorems.hex_87.hex_67.Thm_Nikodym_Scaffold_card_mul_rho_sq_le
import Theorems.hex_b1.hex_d7.Thm_Nikodym_Params_one_le_q_of_threshold
import Theorems.hex_35.hex_27.Thm_Nikodym_Scaffold_card_ptSet
import Theorems.hex_1f.hex_e6.Thm_Nikodym_Scaffold_exists_energy_fiber
import Theorems.hex_b2.hex_1a.Thm_Nikodym_Scaffold_exists_trace_fiber
import Theorems.hex_f0.hex_95.Thm_Nikodym_Scaffold_isNikodym_univ_sdiff_ptSet
import Theorems.hex_83.hex_e4.Thm_Nikodym_card_univ_sdiff_real


set_option autoImplicit true
open Finset Real
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ}
namespace Nikodym.Scaffold
theorem _root_.solution (S : Scaffold b σ φ K₀ K₁) (hK₀ : 0 < K₀)
    (hcard : Fintype.card ι = n) (hn : 1 ≤ n) (hk : 1 ≤ k) (hqF : Fintype.card F = q)
    (hq : 2 ^ (n * 2 ^ k) ≤ q) (hM : 10 ≤ Params.M n q) :
    ∃ N : Finset (Fin (k + 1) → F), IsNikodym N ∧
      E01const n k K₀ * (q : ℝ) ^ ((k + 1 : ℝ) - (2 : ℝ)⁻¹ ^ k - 3 * (k + 1) / n) ≤
        (Fintype.card F : ℝ) ^ (k + 1) - N.card := by
  classical
  have hq1 : 1 ≤ q := Params.one_le_q_of_threshold (h := k + 1) hq
  -- C01 with `T = γ M`
  have hT : 1 ≤ gamma * Params.M n q := by
    have : (10 : ℝ) ≤ Params.M n q := by exact_mod_cast hM
    rw [gamma]
    linarith
  obtain ⟨s, A, hA, hAs, hAcard⟩ := S.exists_trace_fiber hK₀ hT
  -- C02 with `ρ = rho n k`
  obtain ⟨B, hB, hBc, hBcard⟩ :=
    S.exists_energy_fiber hq1 (rho_pos' hn k).le (card_mul_rho_sq_le hcard hn)
  refine ⟨Finset.univ \ ptSet φ n q k A B,
    S.isNikodym_univ_sdiff_ptSet hk hcard hn hqF hq1 rfl rfl hA hAs hB hBc, ?_⟩
  rw [card_univ_sdiff_real, S.card_ptSet hcard hn hqF hq1 rfl rfl hA hB]
  push_cast
  rw [sub_sub_cancel]
  exact card_prod_ge S hK₀ hcard hn hk hq hAcard hBcard
end Nikodym.Scaffold
