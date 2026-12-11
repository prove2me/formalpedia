-- Prove2me | solution 1 for FuchsThesis.Holevo.eq_3_188
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-10T19:48:56.763321+00:00
-- url     : https://prove2.me/submissions/da08376d-f7fc-4f35-943a-5821fbc3f206

import Theorems.hex_40.hex_16.Thm_FuchsThesis_Holevo_eq_3_189
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_8d.hex_bc.Def_FuchsThesis_Holevo_mixState
import Definitions.hex_b1.hex_78.Def_FuchsThesis_Holevo_eigval
import Definitions.hex_45.hex_83.Def_FuchsThesis_Holevo_eigCoord
import Definitions.hex_e4.hex_43.Def_FuchsThesis_Holevo_lyapInv

open Matrix Unitary FuchsThesis.Holevo
open scoped MatrixOrder ComplexOrder

private theorem fuchs_eigCoord_zero {d : Type} [Fintype d] [DecidableEq d]
    (ρ0 ρ1 : Matrix d d ℂ) (h0 : WildeQIT.IsDensityOperator ρ0)
    (h1 : WildeQIT.IsDensityOperator ρ1) (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) (j k : d)
    (hz : eigval (mixState ρ0 ρ1 t) j = 0 ∨ eigval (mixState ρ0 ρ1 t) k = 0) :
    eigCoord (mixState ρ0 ρ1 t) (ρ1 - ρ0) j k = 0 := by
  classical
  let R := mixState ρ0 ρ1 t
  have hRt : R.PosSemidef := (h0.1.smul (sub_nonneg.mpr ht.2.le)).add (h1.1.smul ht.1.le)
  have hR := hRt.isHermitian
  let K := eigCoord R (ρ1 - ρ0)
  have hK : K.IsHermitian := by
    simpa only [K, eigCoord, dif_pos hR, star_eq_conjTranspose] using
      isHermitian_conjTranspose_mul_mul (hR.eigenvectorUnitary : Matrix d d ℂ)
        (h1.1.isHermitian.sub h0.1.isHermitian)
  have hcol (i l : d) (hl : eigval R l = 0) : K i l = 0 := by
    let v : d → ℂ := hR.eigenvectorBasis l
    have hv : R *ᵥ v = 0 := by
      have hel : hR.eigenvalues l = 0 := by simpa only [eigval, dif_pos hR] using hl
      simpa only [v,hel,zero_smul] using hR.mulVec_eigenvectorBasis l
    have hquad : (1 - t) • (star v ⬝ᵥ (ρ0 *ᵥ v)) + t • (star v ⬝ᵥ (ρ1 *ᵥ v)) = 0 := by
      have h := (hRt.dotProduct_mulVec_zero_iff v).mpr hv
      simpa only [R, mixState, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul] using h
    have hn₀ := smul_nonneg (sub_nonneg.mpr ht.2.le) (h0.1.dotProduct_mulVec_nonneg v)
    have hn₁ := smul_nonneg ht.1.le (h1.1.dotProduct_mulVec_nonneg v)
    obtain ⟨hz₀,hz₁⟩ := (add_eq_zero_iff_of_nonneg hn₀ hn₁).mp hquad
    have hz0 := (h0.1.dotProduct_mulVec_zero_iff v).mp <|
      (smul_eq_zero.mp hz₀).resolve_left (sub_pos.mpr ht.2).ne'
    have hz1 := (h1.1.dotProduct_mulVec_zero_iff v).mp <|
      (smul_eq_zero.mp hz₁).resolve_left ht.1.ne'
    have hkvec : K *ᵥ Pi.single l 1 = 0 := by
      unfold K eigCoord
      rw [dif_pos hR, ← mulVec_mulVec, hR.eigenvectorUnitary_mulVec, ← mulVec_mulVec]
      change star (hR.eigenvectorUnitary : Matrix d d ℂ) *ᵥ ((ρ1-ρ0) *ᵥ v) = 0
      rw [sub_mulVec, hz1, hz0, sub_zero, mulVec_zero]
    exact congrFun ((mulVec_single_one K l) ▸ hkvec) i
  rcases hz with hj | hk
  · change K j k = 0
    rw [← hK.apply j k, hcol k j hj, star_zero]
  · exact hcol j k hk

theorem solution {d : Type} [Fintype d] [DecidableEq d] (ρ0 ρ1 : Matrix d d ℂ)
    (h0 : WildeQIT.IsDensityOperator ρ0) (h1 : WildeQIT.IsDensityOperator ρ1)
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (∑ j, ∑ k,
      if eigval (mixState ρ0 ρ1 t) j + eigval (mixState ρ0 ρ1 t) k ≠ 0 then
        2 / (eigval (mixState ρ0 ρ1 t) j + eigval (mixState ρ0 ρ1 t) k) *
          ‖eigCoord (mixState ρ0 ρ1 t) (ρ1 - ρ0) j k‖ ^ 2
      else 0) ≤
    ∑ j, ∑ k,
      if eigval (mixState ρ0 ρ1 t) j + eigval (mixState ρ0 ρ1 t) k ≠ 0 then
        phi (eigval (mixState ρ0 ρ1 t) j) (eigval (mixState ρ0 ρ1 t) k) *
          ‖eigCoord (mixState ρ0 ρ1 t) (ρ1 - ρ0) j k‖ ^ 2
      else 0 := by
  classical
  let R := mixState ρ0 ρ1 t
  have hR : R.PosSemidef := (h0.1.smul (sub_nonneg.mpr ht.2.le)).add (h1.1.smul ht.1.le)
  have hn (i : d) : 0 ≤ eigval R i := by
    simpa only [eigval, dif_pos hR.isHermitian] using hR.eigenvalues_nonneg i
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro k _
  by_cases hz : eigval R j = 0 ∨ eigval R k = 0
  · have hk := fuchs_eigCoord_zero ρ0 ρ1 h0 h1 t ht j k hz
    simp [hk]
  · have hp := not_or.mp hz
    have hj := lt_of_le_of_ne (hn j) (Ne.symm hp.1)
    have hk := lt_of_le_of_ne (hn k) (Ne.symm hp.2)
    have hsum : eigval R j + eigval R k ≠ 0 := (add_pos hj hk).ne'
    change (if eigval R j + eigval R k ≠ 0 then _ else _) ≤ (if eigval R j + eigval R k ≠ 0 then _ else _)
    rw [if_pos hsum, if_pos hsum]
    exact mul_le_mul_of_nonneg_right (eq_3_189 _ _ hj hk).1 (sq_nonneg _)
