-- Prove2me | solution 1 for DaviesMFHeis.theorem_3_11
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-10T21:39:05.088922+00:00
-- url     : https://prove2.me/submissions/95e1e1a1-55ce-4b90-8627-5778daacaf66

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model
import Theorems.hex_d5.hex_bd.Thm_DaviesMFHeis_proposition_3_13

/-! # The Dirichlet lower bound in positive rotational-rank sectors -/

namespace DaviesMissionPort
open Matrix MFHeisGibbs DaviesMFHeis

/-- For any positive rotational rank, the sector Casimir gives the exact
coefficient `ℓ(ℓ+1)/(2n)` for the collective contribution. -/
theorem rotational_form (β : ℝ) (n ℓ : ℕ) {O : Op n} (hO : O ∈ Asec n ℓ) :
    dirichlet β (((n : ℂ)⁻¹) • Lsu2 n) O =
      (((ℓ : ℝ) * (ℓ + 1)) / (2 * (n : ℝ))) * kmsNormSq β O := by
  have hk : (-2 : ℂ) • Lsu2 n O = ((ℓ * (ℓ + 1) : ℕ) : ℂ) • O :=
    sub_eq_zero.mp (LinearMap.mem_ker.mp hO.2)
  have hL : -(Lsu2 n O) = (((ℓ * (ℓ + 1) : ℕ) : ℂ) / 2) • O := calc
    _ = (1 / 2 : ℂ) • ((-2 : ℂ) • Lsu2 n O) := by rw [smul_smul]; norm_num
    _ = _ := by rw [hk, smul_smul]; congr 1; ring
  let r := (ℓ : ℝ) * (ℓ + 1) / (2 * n)
  have hscaled : -((((n : ℂ)⁻¹) • Lsu2 n) O) = (r : ℂ) • O := by
    rw [LinearMap.smul_apply, ← smul_neg, hL, smul_smul]
    congr 1
    dsimp [r]
    push_cast
    rw [div_eq_mul_inv, div_eq_mul_inv, _root_.mul_inv_rev]
    ring
  simp only [dirichlet, hscaled, kmsNormSq, kmsInner, Matrix.mul_smul, trace_smul,
    smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, r]

/-- The physical sector estimate with the constant `1`, valid at every
nonnegative inverse temperature. -/
theorem rotational_dirichlet_lower {β : ℝ} (hβ : 0 ≤ β)
    {n ℓ : ℕ} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) {O : Op n} (hO : O ∈ Asec n ℓ) :
    1 / (n : ℝ) * kmsNormSq β O ≤ dirichlet β (Lloc β n) O := by
  obtain ⟨_, _, _, h⟩ := DaviesMFHeis.proposition_3_13 β hβ n hn
  obtain ⟨hp, hle⟩ := h O
  rw [rotational_form β n ℓ hO] at hp hle
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hℓ' : 1 ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hc : 0 < ((ℓ : ℝ) * (ℓ + 1)) / (2 * n) := by positivity
  have hv := (mul_nonneg_iff_of_pos_left hc).mp hp
  apply le_trans (mul_le_mul_of_nonneg_right _ hv) hle
  field_simp
  nlinarith [sq_nonneg ((ℓ : ℝ) - 1)]

theorem theorem_3_11 :
    ∃ c > (0 : ℝ), ∀ β : ℝ, 2 ≤ β → ∀ n : ℕ, 1 ≤ n → ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ n →
      ∀ O ∈ Asec n ℓ, c / n * kmsNormSq β O ≤ dirichlet β (Lloc β n) O :=
  ⟨1, by norm_num, fun _ hβ _ hn _ hℓ _ _ hO ↦ rotational_dirichlet_lower (by linarith) hn hℓ hO⟩

end DaviesMissionPort

open Matrix MFHeisGibbs DaviesMFHeis

theorem solution :
    ∃ c > (0 : ℝ), ∀ β : ℝ, 2 ≤ β → ∀ n : ℕ, 1 ≤ n → ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ n →
      ∀ O ∈ Asec n ℓ, c / n * kmsNormSq β O ≤ dirichlet β (Lloc β n) O := DaviesMissionPort.theorem_3_11
