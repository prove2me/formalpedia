-- Prove2me | solution 1 for DensityPurification.traceLeft_pureDensity
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T01:19:38.271352+00:00
-- url     : https://prove2.me/submissions/5e4b1c9b-f83c-4a7c-ab86-116eff57d89f

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_7d.hex_6a.Def_QAlgorithms_Papers_Independent_Information100_P22

open QAlgorithms

open QAlgorithms.Papers.Independent.Information100.P22 (densityPurification)

open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder

noncomputable section

namespace LIBX
theorem sqrt_posSemidef {B : Type} [Fintype B] [DecidableEq B] (X : Matrix B B ℂ) :
    (CFC.sqrt X).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)

open scoped NNReal in
theorem cfc_sqrt_eq {B : Type} [Fintype B] [DecidableEq B] (X : Matrix B B ℂ)
    (hX : X.PosSemidef) : cfc Real.sqrt X = CFC.sqrt X := by
  have h : (0 : Matrix B B ℂ) ≤ X := hX.nonneg
  have e : cfc Real.sqrt X
      = cfc (fun x : ℝ => ((NNReal.sqrt x.toNNReal : ℝ≥0) : ℝ)) X := by
    refine cfc_congr ?_
    intro x hx
    have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg h hx
    simp only []
    rw [Real.coe_sqrt, Real.coe_toNNReal x hx0]
  rw [e, ← cfc_nnreal_eq_real NNReal.sqrt X h, ← CFC.sqrt_eq_cfc]

theorem marginal {B : Type} [Fintype B] [DecidableEq B] (sigma : Matrix B B ℂ)
    (h : sigma.PosSemidef) :
    traceLeft (pureDensity (densityPurification sigma)) = sigma := by
  have hsq : CFC.sqrt sigma * CFC.sqrt sigma = sigma :=
    CFC.sqrt_mul_sqrt_self sigma h.nonneg
  have hherm : (CFC.sqrt sigma)ᴴ = CFC.sqrt sigma := (sqrt_posSemidef sigma).isHermitian
  ext b b'
  simp only [traceLeft, pureDensity, densityPurification, Matrix.of_apply, cfc_sqrt_eq sigma h]
  have step : ∀ a : B, conj (CFC.sqrt sigma b' a) = CFC.sqrt sigma a b' := by
    intro a
    calc conj (CFC.sqrt sigma b' a) = (CFC.sqrt sigma)ᴴ a b' := rfl
      _ = CFC.sqrt sigma a b' := by rw [hherm]
  calc ∑ a, CFC.sqrt sigma b a * conj (CFC.sqrt sigma b' a)
      = ∑ a, CFC.sqrt sigma b a * CFC.sqrt sigma a b' := by
        refine Finset.sum_congr rfl ?_
        intro a _
        rw [step a]
    _ = (CFC.sqrt sigma * CFC.sqrt sigma) b b' := rfl
    _ = sigma b b' := by rw [hsq]

theorem unit {B : Type} [Fintype B] [DecidableEq B] (sigma : Matrix B B ℂ)
    (h : IsDensityMatrix sigma) : IsState (densityPurification sigma) := by
  have hm := marginal sigma h.1
  have key : (∑ p : B × B, ‖(densityPurification sigma) p‖ ^ 2) = 1 := by
    have hre : ∀ p : B × B, ‖(densityPurification sigma) p‖ ^ 2
        = ((densityPurification sigma) p * conj ((densityPurification sigma) p)).re := by
      intro p
      rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _)]
      simp [Complex.normSq_apply, Complex.mul_re]
    simp only [hre]
    rw [← Complex.re_sum]
    have hsum : (∑ p : B × B, (densityPurification sigma) p
        * conj ((densityPurification sigma) p)) = sigma.trace := by
      rw [Matrix.trace]
      have hb : ∀ b : B, sigma.diag b
          = ∑ a : B, (densityPurification sigma) (a, b)
              * conj ((densityPurification sigma) (a, b)) := by
        intro b
        have := congrFun (congrFun hm b) b
        simp only [traceLeft, pureDensity, Matrix.of_apply] at this
        exact this.symm
      simp only [hb]
      rw [Fintype.sum_prod_type]
      exact Finset.sum_comm
    rw [hsum, h.2]
    simp
  have hsq : ‖densityPurification sigma‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    exact key
  have hroot : ‖densityPurification sigma‖ = Real.sqrt (‖densityPurification sigma‖ ^ 2) :=
    (Real.sqrt_sq (norm_nonneg _)).symm
  rw [show IsState (densityPurification sigma) = (‖densityPurification sigma‖ = 1) from rfl,
    hroot, hsq, Real.sqrt_one]
end LIBX

theorem solution {I : Type} [Fintype I] [DecidableEq I]
    (rho : Matrix I I ℂ) (h : rho.PosSemidef) :
    traceLeft (pureDensity (densityPurification rho)) = rho :=
  LIBX.marginal rho h

end
