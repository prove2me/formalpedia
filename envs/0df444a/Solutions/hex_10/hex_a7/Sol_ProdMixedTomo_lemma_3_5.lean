-- Prove2me | solution 1 for ProdMixedTomo.lemma_3_5
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:40:33.086324+00:00
-- url     : https://prove2.me/submissions/60e63342-00a5-4c6e-9bba-655dc0408834

import Mathlib
import Definitions.hex_04.hex_a8.Def_ProdMixedTomo_States
import Definitions.hex_34.hex_3d.Def_ProdMixedTomo_Fidelity

open scoped ComplexOrder
namespace ProdMixedTomo

open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
private lemma dtTwo (A : Matrix Bool Bool ℂ) : A.det = A false false * A true true - A false true * A true false := by
  rw [← Matrix.det_submatrix_equiv_self finTwoEquiv A,Matrix.det_fin_two]; rfl
private lemma trTwo (A : Matrix Bool Bool ℂ) : A.trace = A false false + A true true := by simp [Matrix.trace,Fintype.sum_bool,add_comm]
private lemma rootEq (A : Matrix Bool Bool ℂ) (h : A.PosSemidef) : psdSqrt A = CFC.sqrt A := by
  rw [psdSqrt,dif_pos h.isHermitian,CFC.sqrt_eq_cfc,cfc_nnreal_eq_real _ A,h.1.cfc_eq,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply]
  congr 2; congr 1; funext i; simp [Real.coe_sqrt,Real.coe_toNNReal',h.eigenvalues_nonneg]
private lemma asReal {z : ℂ} (h : 0 ≤ z) : (z.re : ℂ) = z := Complex.ext (by simp) (by simpa using (Complex.nonneg_iff.mp h).2)

/-- Arulandu, Diakonikolas, Kane, Li, *Agnostic Product Mixed State Tomography via Robust Statistics*, arXiv:2510.08472 (manuscript of Nov. 3, 2026, sha256 6c87a7ba…), Lemma 3.5, p.17 (PDF p.19). For a one-qubit density matrix `ρ = [[σ₁, a], [ā, σ₂]]` with
diagonal part `ρ_diag = diag(σ₁, σ₂)`, the (squared) fidelity satisfies
`F(ρ, ρ_diag) ≥ 1 − 2|a|²`.

**Formalization Note.** `a = ρ₀₁` is the (complex) off-diagonal entry, `ā = ρ₁₀`; `|a|` is its
modulus; the one-qubit basis is indexed by `Bool` (`false` ↔ the first row). -/
theorem _root_.solution (ρ : Matrix Bool Bool ℂ) (hρ : IsDensity ρ) :
    1 - 2 * ‖ρ false true‖ ^ 2 ≤ fidelity ρ (Matrix.diagonal fun i => ρ i i) := by
  classical
  let D := Matrix.diagonal fun i => ρ i i
  let R := psdSqrt ρ
  let T := R*D*R
  let S := psdSqrt T
  have rr : R*R = ρ := by simpa [R,rootEq _ hρ.1,pow_two] using CFC.sq_sqrt ρ hρ.1.nonneg
  have rp : R.PosSemidef := by rw [show R = CFC.sqrt ρ from rootEq _ hρ.1]; exact Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
  have dp : D.PosSemidef := Matrix.PosSemidef.diagonal fun i => hρ.1.diag_nonneg
  have tp : T.PosSemidef := by simpa [T,rp.1.eq] using dp.mul_mul_conjTranspose_same R
  have ss : S*S = T := by simpa [S,rootEq _ tp,pow_two] using CFC.sq_sqrt T tp.nonneg
  have sp : S.PosSemidef := by rw [show S = CFC.sqrt T from rootEq _ tp]; exact Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg T)
  have traceId : S.trace^2 = T.trace+2*S.det := by
    rw [←ss,trTwo,trTwo,dtTwo]; simp [Matrix.mul_apply,Fintype.sum_bool]; ring
  have traceT : T.trace = ρ false false ^2 + ρ true true ^2 := by
    dsimp only [T]; rw [Matrix.trace_mul_cycle,rr,trTwo]; simp [D,pow_two]
  have detId : S.det^2 = ρ.det * D.det := by
    have h := congrArg Matrix.det ss; have h' := congrArg Matrix.det rr
    simp only [Matrix.det_mul,T] at h h'; rw [←h',pow_two,h]; ring
  have detD : D.det = ρ false false * ρ true true := by simp [D,Matrix.det_diagonal,Fintype.prod_bool,mul_comm]
  have detρ : ρ.det = D.det - (‖ρ false true‖ ^2 : ℝ) := by
    have e := congrFun (congrFun hρ.1.1.eq true) false
    change star (ρ false true) = ρ true false at e
    rw [dtTwo,detD,←e,Complex.sq_norm,←starRingEnd_apply,Complex.mul_conj]
  have detle : ρ.det.re ≤ S.det.re := by
    have e := congrArg Complex.re detId
    rw [←asReal sp.det_nonneg,←asReal hρ.1.det_nonneg,←asReal dp.det_nonneg] at e
    push_cast at e; simp at e
    have d := congrArg Complex.re detρ; simp at d
    have hn := (Complex.nonneg_iff.mp hρ.1.det_nonneg).1
    simp only [←Complex.ofReal_pow,Complex.ofReal_re] at e d
    rw [←sq_le_sq₀ hn (Complex.nonneg_iff.mp sp.det_nonneg).1,e,pow_two]; apply mul_le_mul_of_nonneg_left _ hn; nlinarith
  have t := congrArg Complex.re traceId
  rw [traceT,←asReal sp.trace_nonneg,←asReal (hρ.1.diag_nonneg (i:=false)),←asReal (hρ.1.diag_nonneg (i:=true))] at t
  have v := congrArg Complex.re hρ.2
  rw [trTwo] at v
  have e := congrArg Complex.re detρ
  rw [detD,←asReal (hρ.1.diag_nonneg (i:=false)),←asReal (hρ.1.diag_nonneg (i:=true))] at e
  simp at e v t
  simp only [←Complex.ofReal_pow,Complex.ofReal_re] at e t
  change _ ≤ S.trace.re ^2
  nlinarith [sq_nonneg (ρ false false).re, sq_nonneg (ρ true true).re, congrArg (fun z:ℝ => z^2) v]

end ProdMixedTomo
