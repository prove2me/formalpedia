-- Prove2me | solution 1 for FuchsThesis.Fidelity.eq_3_82
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:36:58.010632+00:00
-- url     : https://prove2.me/submissions/3010d4e6-f96e-485a-9c5d-ff073656d1eb

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_f9.hex_35.Def_FuchsVdGraaf_IsPOVM
import Definitions.hex_1b.hex_53.Def_FuchsVdGraaf_outcomeDist
import Definitions.hex_cd.hex_1e.Def_FuchsVdGraaf_bhattacharyya
import Definitions.hex_64.hex_d5.Def_FuchsVdGraaf_qBhattacharyya
open Matrix
open scoped MatrixOrder ComplexOrder
open WildeQIT FuchsVdGraaf
namespace FuchsThesis.Fidelity

open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

/-- Fuchs, arXiv:quant-ph/9601020v1, eqs. (3.80)–(3.82), p.55 (PDF p.64): `ρ̂₁^{1/2} ρ̂₀ ρ̂₁^{1/2}` and
`ρ̂₀^{1/2} ρ̂₁ ρ̂₀^{1/2}` have the same eigenvalue spectrum, hence
`tr √(ρ̂₁^{1/2} ρ̂₀ ρ̂₁^{1/2}) = tr √(ρ̂₀^{1/2} ρ̂₁ ρ̂₀^{1/2})`, and `F(ρ̂₀, ρ̂₁) = F(ρ̂₁, ρ̂₀)`.

**Formalization Note.** "Same eigenvalue spectrum", with multiplicities, is equality of
characteristic polynomials. `F` in (3.80) is the POVM optimum (3.27), `FuchsVdGraaf.qBhattacharyya`.
Traces are real here and `.re` extracts the value. -/
theorem _root_.solution {n : Type} [Fintype n] [DecidableEq n] (ρ0 ρ1 : Matrix n n ℂ)
    (h0 : IsDensityOperator ρ0) (h1 : IsDensityOperator ρ1) :
    (CFC.sqrt ρ1 * ρ0 * CFC.sqrt ρ1).charpoly = (CFC.sqrt ρ0 * ρ1 * CFC.sqrt ρ0).charpoly ∧
    (Matrix.trace (CFC.sqrt (CFC.sqrt ρ1 * ρ0 * CFC.sqrt ρ1))).re =
      (Matrix.trace (CFC.sqrt (CFC.sqrt ρ0 * ρ1 * CFC.sqrt ρ0))).re ∧
    qBhattacharyya ρ0 ρ1 = qBhattacharyya ρ1 ρ0 := by
  classical
  let R := CFC.sqrt ρ0
  let S := CFC.sqrt ρ1
  let A := S * ρ0 * S
  let B := R * ρ1 * R
  have rr : R*R = ρ0 := by simpa [R,pow_two] using CFC.sq_sqrt ρ0 h0.1.nonneg
  have ss : S*S = ρ1 := by simpa [S,pow_two] using CFC.sq_sqrt ρ1 h1.1.nonneg
  have herm (M : Matrix n n ℂ) : (CFC.sqrt M).IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian
  have pa : A.PosSemidef := by simpa [A,S,(herm ρ1).eq] using h0.1.mul_mul_conjTranspose_same S
  have pb : B.PosSemidef := by simpa [B,R,(herm ρ0).eq] using h1.1.mul_mul_conjTranspose_same R
  have ha := pa.isHermitian
  have hb := pb.isHermitian
  have same : A.charpoly = B.charpoly := by
    calc A.charpoly = ((S*R)*(R*S)).charpoly := by congr 1; dsimp only [A]; rw [←rr]; simp only [mul_assoc]
         _ = ((R*S)*(S*R)).charpoly := Matrix.charpoly_mul_comm _ _
         _ = B.charpoly := by congr 1; dsimp only [B]; rw [←ss]; simp only [mul_assoc]
  refine ⟨same,?_,?_⟩
  · have eig := (ha.eigenvalues_eq_eigenvalues_iff hb).mpr same
    change (CFC.sqrt A).trace.re = (CFC.sqrt B).trace.re
    rw [Matrix.trace_eq_neg_charpoly_nextCoeff,Matrix.trace_eq_neg_charpoly_nextCoeff (CFC.sqrt B)]
    congr 3
    rw [CFC.sqrt_eq_cfc,CFC.sqrt_eq_cfc,cfc_nnreal_eq_real _ A pa.nonneg,cfc_nnreal_eq_real _ B pb.nonneg,ha.charpoly_cfc_eq,hb.charpoly_cfc_eq,eig]
  · unfold qBhattacharyya
    congr 1; ext t
    have symm {m : ℕ} (p q : Fin m → ℝ) : bhattacharyya p q = bhattacharyya q p := by simp only [bhattacharyya,mul_comm]
    constructor <;> rintro ⟨m,E,hE,ht⟩ <;> exact ⟨m,E,hE,ht.trans (symm _ _)⟩

end FuchsThesis.Fidelity
