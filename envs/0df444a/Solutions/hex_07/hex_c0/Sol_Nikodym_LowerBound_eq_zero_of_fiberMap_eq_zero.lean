-- Prove2me | solution 1 for Nikodym.LowerBound.eq_zero_of_fiberMap_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:40:54.421124+00:00
-- url     : https://prove2.me/submissions/66d34314-78f2-411d-8536-8300e77605ad

import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
import Definitions.hex_1b.hex_d4.Def_Nikodym_LowerBound_Algebra_GradedNorm
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_0f.hex_ee.Def_Nikodym_LowerBound_Hilbert_DegreeUpper
import Theorems.hex_d1.hex_aa.Thm_Nikodym_LowerBound_det_mem_pow_of_forall_mem
import Theorems.hex_8f.hex_b7.Thm_Nikodym_LowerBound_eq_zero_of_det_eq_zero
import Theorems.hex_17.hex_38.Thm_Nikodym_LowerBound_algebraMap_det_eq_norm
import Theorems.hex_20.hex_78.Thm_Nikodym_LowerBound_eq_zero_of_mul_mem_comap_pow
import Theorems.hex_7f.hex_a9.Thm_Nikodym_LowerBound_mul_eq_sum_conductorCoord_smul
import Theorems.hex_7c.hex_98.Thm_Nikodym_LowerBound_conductorCoord_mem
import Theorems.hex_09.hex_31.Thm_Nikodym_LowerBound_finrank_fractionRing_eq_of_basis
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
import Theorems.hex_ec.hex_11.Thm_Nikodym_LowerBound_norm_isHomogeneous
import Theorems.hex_be.hex_8a.Thm_Nikodym_LowerBound_norm_mem_range_algebraMap
import Theorems.hex_37.hex_10.Thm_Nikodym_LowerBound_pos_of_basis_fractionRing
attribute [local simp] Nikodym.LowerBound.liftPt_apply
attribute [local simp] Nikodym.LowerBound.liftPt_zero
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk



set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n k : ℕ} {J : Ideal (MvPolynomial (Fin n) K)}
  {y : Fin (k + 1) → MvPolynomial (Fin n) K}
attribute [local instance] FractionRing.liftAlgebra
attribute [local instance] fracModule
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
namespace Nikodym.LowerBound
theorem _root_.solution [Infinite K]
    (hJh : J.IsHomogeneous (homogeneousSubmodule (Fin n) K)) (hy : ∀ i, (y i).IsHomogeneous 1)
    {N : ℕ} (hN : idealOfVars (Fin n) K ^ N ≤ J ⊔ Ideal.span (Set.range y)) [J.IsPrime]
    [Algebra (MvPolynomial (Fin (k + 1)) K) (MvPolynomial (Fin n) K ⧸ J)]
    [FaithfulSMul (MvPolynomial (Fin (k + 1)) K) (MvPolynomial (Fin n) K ⧸ J)]
    (halg : algebraMap (MvPolynomial (Fin (k + 1)) K) (MvPolynomial (Fin n) K ⧸ J) =
      (MvPolynomial.aeval fun i ↦ Ideal.Quotient.mk J (y i)).toRingHom)
    {Δ : ℕ} {r : Fin Δ → MvPolynomial (Fin n) K ⧸ J}
    (hli : LinearIndependent (MvPolynomial (Fin (k + 1)) K) r)
    (b : Module.Basis (Fin Δ) (FractionRing (MvPolynomial (Fin (k + 1)) K))
      (FractionRing (MvPolynomial (Fin n) K ⧸ J)))
    (hb : ∀ i, b i = algebraMap (MvPolynomial (Fin n) K ⧸ J) _ (r i))
    {c : MvPolynomial (Fin (k + 1)) K} (hc0 : c ≠ 0)
    (hc : ∀ x : MvPolynomial (Fin n) K ⧸ J,
      c • x ∈ Submodule.span (MvPolynomial (Fin (k + 1)) K) (Set.range r))
    {a : Fin k → K} (ha : dehom c ∉ pointIdeal a) {t : ℕ} {F : MvPolynomial (Fin n) K ⧸ J}
    (hF : IsHomogeneousElem J F t) (hΦ : fiberMap halg hli hc a t F = 0) : F = 0 := by
  set 𝔮 : Ideal (MvPolynomial (Fin (k + 1)) K) := (pointIdeal a ^ (t + 1)).comap dehom with h𝔮
  -- the coordinates of `c • F` lie in `𝔮`
  have hm : ∀ i, conductorCoord hli hc F i ∈ 𝔮 := fun i ↦ by
    rw [h𝔮, Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
    exact congrFun hΦ i
  -- the matrix of `(c * c) • F` has entries in `𝔮`
  set A : Matrix (Fin Δ) (Fin Δ) (MvPolynomial (Fin (k + 1)) K) :=
    fun i j ↦ conductorCoord hli hc (c • F * r j) i
  have hA : ∀ j, (c * c) • F * r j = ∑ i, A i j • r i := fun j ↦
    mul_eq_sum_conductorCoord_smul hli hc F j
  have hA𝔮 : ∀ i j, A i j ∈ 𝔮 := fun i j ↦ conductorCoord_mem hli hc hm j i
  have hdet : A.det ∈ 𝔮 ^ Δ := by
    have := det_mem_pow_of_forall_mem hA𝔮
    rwa [Fintype.card_fin] at this
  -- the determinant is `(c * c) ^ Δ` times the norm of `F`
  have hΔ : Module.finrank (FractionRing (MvPolynomial (Fin (k + 1)) K))
      (FractionRing (MvPolynomial (Fin n) K ⧸ J)) = Δ := finrank_fractionRing_eq_of_basis b
  obtain ⟨s, hs⟩ := norm_mem_range_algebraMap hJh hy hN halg F
  have hdet_eq : A.det = (c * c) ^ Δ * s := by
    apply IsFractionRing.injective (MvPolynomial (Fin (k + 1)) K)
      (FractionRing (MvPolynomial (Fin (k + 1)) K))
    have h1 : algebraMap (MvPolynomial (Fin n) K ⧸ J) (FractionRing (MvPolynomial (Fin n) K ⧸ J))
        ((c * c) • F) =
        algebraMap (FractionRing (MvPolynomial (Fin (k + 1)) K))
          (FractionRing (MvPolynomial (Fin n) K ⧸ J))
          (algebraMap (MvPolynomial (Fin (k + 1)) K) (FractionRing (MvPolynomial (Fin (k + 1)) K))
            (c * c)) *
        algebraMap (MvPolynomial (Fin n) K ⧸ J) (FractionRing (MvPolynomial (Fin n) K ⧸ J)) F := by
      rw [Algebra.smul_def, map_mul,
        ← IsScalarTower.algebraMap_apply (MvPolynomial (Fin (k + 1)) K)
          (MvPolynomial (Fin n) K ⧸ J),
        IsScalarTower.algebraMap_apply (MvPolynomial (Fin (k + 1)) K)
          (FractionRing (MvPolynomial (Fin (k + 1)) K))]
    rw [algebraMap_det_eq_norm b hb hA, h1, map_mul, Algebra.norm_algebraMap, hΔ, ← hs]
    simp only [map_mul, map_pow]
  -- the norm is a form of degree `t Δ`, hence zero
  have hshom : s.IsHomogeneous (t * Δ) := by
    have := norm_isHomogeneous hJh hy halg hF hs
    rwa [hΔ] at this
  have hs0 : s = 0 :=
    eq_zero_of_mul_mem_comap_pow (pos_of_basis_fractionRing b) ha hshom (hdet_eq ▸ hdet)
  -- hence `A.det = 0`, `(c * c) • F = 0`, `F = 0`
  have hu : (c * c) • F = 0 :=
    eq_zero_of_det_eq_zero hli hA (by rw [hdet_eq, hs0, mul_zero])
  rw [Algebra.smul_def] at hu
  refine (mul_eq_zero.mp hu).resolve_left fun h ↦ mul_ne_zero hc0 hc0 ?_
  exact (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).mp h
end Nikodym.LowerBound
