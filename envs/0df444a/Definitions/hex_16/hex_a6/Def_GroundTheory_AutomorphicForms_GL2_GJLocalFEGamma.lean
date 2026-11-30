-- Prove2me | Definitions.hex_16.hex_a6.Def_GroundTheory_AutomorphicForms_GL2_GJLocalFEGamma
-- name    : GroundTheory_AutomorphicForms_GL2_GJLocalFEGamma
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T15:12:02.256205+00:00
-- url     : https://prove2.me/theorems/16a6a737-acfc-5eb0-890c-262e7f5679a1
-- title:
--   GJLocal FEGamma
-- statement:
--   Definitions and structural lemmas for GJLocal FEGamma, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLocalFEGamma.lean

import Mathlib
import Definitions.hex_4f.hex_68.Def_GroundTheory_AutomorphicForms_GL2_GJLocalFECoeff
import Definitions.hex_1d.hex_13.Def_GroundTheory_AutomorphicForms_WhittakerCriterion
import Theorems.hex_71.hex_6d.Thm_GroundTheory_LocalField_residueCard_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GroundTheory.Automorphic
namespace GodementJacquet
open Matrix GLnLocal Parabolic MeasureTheory Measures GJMatrix Polynomial
open scoped NNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {n : ℕ} [MeasurableSpace (GL (Fin n) F)]
  [BorelSpace (GL (Fin n) F)]
universe u
variable {V : Type u} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin n) F) V}
variable (F) in

def IsGammaFactor (π : Representation ℂ (GL (Fin n) F) V) (μ : Measure (GL (Fin n) F))
    (ψ : AddChar F Circle) (γ : RatFunc ℂ) : Prop :=
  ∀ Φ : Matrix (Fin n) (Fin n) F → ℂ, IsSchwartzBruhat Φ → ∀ v : V,
    ∀ ℓ ∈ smoothVectors (Representation.dual π),
      RatFE F γ (zetaIntegral μ Φ (matrixCoeff π v ℓ))
        (fun s => zetaIntegral μ (localMatrixFourier ψ Φ) (fun g => matrixCoeff π v ℓ g⁻¹) (1 - s))
variable (F π) in

def gammaFactor (ψ : AddChar F Circle) : RatFunc ℂ := by
  classical
  exact if h : ∃ γ : RatFunc ℂ, IsGammaFactor F π (Measure.haar : Measure (GL (Fin n) F)) ψ γ
    then h.choose else 0
variable (F) in

abbrev qInv : ℂ := ((LocalField.residueCard F : ℂ))⁻¹
omit [MeasurableSpace F] [BorelSpace F] in
theorem qInv_ne_zero : qInv F ≠ 0 :=
  inv_ne_zero (Nat.cast_ne_zero.2 LocalField.residueCard_ne_zero)
variable (F) in

def dualVar : RatFunc ℂ := RatFunc.C (qInv F) * RatFunc.X⁻¹
variable (F) in

def dualPoly (p : ℂ[X]) : ℂ[X] :=
  ∑ i ∈ Finset.range (p.natDegree + 1), C (p.coeff i * qInv F ^ i) * X ^ (p.natDegree - i)
omit [MeasurableSpace F] [BorelSpace F] in
theorem eval_dualPoly (p : ℂ[X]) {x : ℂ} (hx : x ≠ 0) :
    (dualPoly F p).eval x = x ^ p.natDegree * p.eval (qInv F / x) := by
  rw [dualPoly, eval_finsetSum, eval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hpow : x ^ p.natDegree = x ^ (p.natDegree - i) * x ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi']
  rw [eval_mul, eval_C, eval_pow, eval_X, hpow, div_pow]
  field_simp
omit [MeasurableSpace F] [BorelSpace F] in
theorem aeval_dualVar (p : ℂ[X]) :
    aeval (dualVar F) p = algebraMap ℂ[X] (RatFunc ℂ) (dualPoly F p) /
      algebraMap ℂ[X] (RatFunc ℂ) (X ^ p.natDegree) := by
  have hX : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  rw [aeval_eq_sum_range, dualPoly, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hpow : (RatFunc.X : RatFunc ℂ) ^ p.natDegree =
      RatFunc.X ^ (p.natDegree - i) * RatFunc.X ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi']
  rw [dualVar, map_mul, map_pow, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, hpow,
    Algebra.smul_def, RatFunc.algebraMap_eq_C, map_mul, map_pow, mul_pow, inv_pow]
  field_simp
omit [MeasurableSpace F] [BorelSpace F] in
theorem aeval_dualVar_ne_zero {p : ℂ[X]} (hp : p ≠ 0) : aeval (dualVar F) p ≠ 0 := by
  rw [aeval_dualVar]
  refine div_ne_zero ?_ ?_
  · rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))]
    intro h0
    apply hp
    refine Polynomial.eq_zero_of_infinite_isRoot p
      ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun y hy => ?_)
    have hy0 : y ≠ 0 := hy
    have hx : qInv F / y ≠ 0 := div_ne_zero (qInv_ne_zero) hy0
    have := eval_dualPoly (F := F) p hx
    rw [h0, eval_zero, div_div_cancel₀ (qInv_ne_zero)] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ hx)
  · rw [map_pow, RatFunc.algebraMap_X]
    exact pow_ne_zero _ RatFunc.X_ne_zero
variable (F) in

def dualSubst : RatFunc ℂ →ₐ[ℂ] RatFunc ℂ :=
  RatFunc.liftAlgHom (aeval (dualVar F)) fun _ hp =>
    mem_nonZeroDivisors_of_ne_zero (aeval_dualVar_ne_zero (nonZeroDivisors.ne_zero hp))
section Contragredient
variable [π.IsIrreducible] (hπ : IsAdmissible π) {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
  {ψ : AddChar F Circle} (hψ : Continuous ψ) (hψ1 : ψ ≠ 1) {γ : RatFunc ℂ}
  (hγ : IsGammaFactor F π μ ψ γ)
include hπ hψ hψ1 hγ
end Contragredient
variable (F π) in

def epsilonFactor (ψ : AddChar F Circle) : RatFunc ℂ :=
  gammaFactor F π ψ *
    dualSubst F (algebraMap ℂ[X] (RatFunc ℂ) (LPolynomial (contragredient π))) /
      algebraMap ℂ[X] (RatFunc ℂ) (LPolynomial π)
end GodementJacquet
end GroundTheory.Automorphic


