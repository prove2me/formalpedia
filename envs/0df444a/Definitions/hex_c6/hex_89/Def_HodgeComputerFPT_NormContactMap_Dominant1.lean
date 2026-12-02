-- Prove2me | Definitions.hex_c6.hex_89.Def_HodgeComputerFPT_NormContactMap_Dominant1
-- name    : HodgeComputerFPT_NormContactMap_Dominant1
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:00:19.252164+00:00
-- url     : https://prove2.me/theorems/c6896620-a20a-54de-afef-5bc8a0186609
-- title:
--   HodgeComputer definitions: NormContactMap Dominant1
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_NormContactMap_Dominant1` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptNormContactMap.lean

import Definitions.hex_23.hex_b6.Def_HodgeComputerFPT_NormContactMap_CyclicRing

set_option autoImplicit false

noncomputable section

open MvPolynomial FptMonomials FptSymbols FptNormContactSeed

namespace FptNormContactMap

/-- Primitive 3rd root of unity `ω₃ = (-1 + i√3)/2 ∈ ℂ` (purely algebraic!). -/
def omega3C : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩

theorem omega3C_sq_add_add_one : omega3C ^ 2 + omega3C + 1 = 0 := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp only [omega3C, sq, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re]
    nlinarith [hsq]
  · simp only [omega3C, sq, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im]
    ring

theorem omega3C_cube : omega3C ^ 3 = 1 := by
  have h := omega3C_sq_add_add_one
  linear_combination (omega3C - 1) * h

theorem omega3C_ne_one : omega3C ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [omega3C, Complex.one_re] at hre
  norm_num at hre

/-- Base generic function field `K = Frac(ℂ[t_0, ..., t_43])`. -/
abbrev K := FptSymbols.GenericField

/-- Primitive 3rd root of unity in `K`. -/
def zeta3K : K := algebraMap ℂ K omega3C

theorem zeta3K_sq_add_add_one : zeta3K ^ 2 + zeta3K + 1 = 0 := by
  simp only [zeta3K, ← map_pow, ← map_add, ← map_one (algebraMap ℂ K),
    omega3C_sq_add_add_one, map_zero]

theorem zeta3K_cube : zeta3K ^ 3 = 1 := by
  simp only [zeta3K, ← map_pow, omega3C_cube, map_one]

theorem zeta3K_ne_one : zeta3K ≠ 1 := by
  intro h
  have hinj : Function.Injective (algebraMap ℂ K) := RingHom.injective (algebraMap ℂ K)
  exact omega3C_ne_one (hinj (h.trans (map_one _).symm))

/-- 45-variable polynomial ring `ℂ[z_0, ..., z_44]`. -/
abbrev ZPoly := MvPolynomial (Fin 45) ℂ

/-- Function field `L_Γ = ℂ(z_0, ..., z_44)` of the generic norm-contact fiber. -/
abbrev LGamma := FractionRing ZPoly

/-- Coordinate variables `z_j = X j ∈ ℂ[z_0, ..., z_44]`. -/
def zVars : Fin 45 → ZPoly := MvPolynomial.X

/-- Seed evaluation `ℂ[z_0, ..., z_44] →+* ℂ` at `seedZ`. -/
def evalSeedZ : ZPoly →+* ℂ := MvPolynomial.eval (fun j => (seedZ j : ℂ))

theorem evalSeedZ_zVars :
    (fun k : Fin 45 => evalSeedZ (zVars k)) = (fun k => (seedZ k : ℂ)) := by
  funext k; exact MvPolynomial.eval_X k

theorem map_evalSeedZ_psiJac :
    (psiJac zVars).map evalSeedZ = psiJac (fun k => (seedZ k : ℂ)) := by
  rw [map_psiJac evalSeedZ zVars, evalSeedZ_zVars]

def psiCoordExt : Fin 45 → ZPoly :=
  Fin.cons (MvPolynomial.X ⟨43, by omega⟩) (psiCoordPoly ℂ)

def psiPullbackExt : ZPoly →ₐ[ℂ] ZPoly := MvPolynomial.aeval psiCoordExt

theorem pivCols_ne_43 : ∀ j : Fin 44, pivCols j ≠ ⟨43, by omega⟩ := by decide

def psiSubmonoid : Submonoid ZPoly :=
  (nonZeroDivisors FptSymbols.ParamPoly).map (psiPullback ℂ).toRingHom.toMonoidHom

/-- Bundled dominance and Jacobian-derivative identities for `psiPullback` and `psiPullbackExt`. -/
structure Dominant1Bundle : Prop where
  psiPoly_eq_sum_E44 : ∀ {R : Type} [CommRing R] (z : Fin 45 → R),
    psiPoly z = ∑ e : Fin 44, MvPolynomial.monomial (toExp (E44 e)) (psiCoord e z)
  map_universalH_psiPullback :
    MvPolynomial.map (psiPullback ℂ).toRingHom (FptMonomials.universalH ℂ) = psiPoly zVars
  pderiv_psiCoordPoly_eq_psiJac : ∀ (e : Fin 44) (j : Fin 45),
    MvPolynomial.pderiv j (psiCoordPoly ℂ e) = psiJac zVars e j
  psiPullback_injective : Function.Injective (psiPullback ℂ)
  psiPullbackExt_injective : Function.Injective psiPullbackExt
  psiSubmonoid_le_nonZeroDivisors : psiSubmonoid ≤ nonZeroDivisors ZPoly

end FptNormContactMap


