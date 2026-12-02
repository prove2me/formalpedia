-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.quasiVar_isometric_conj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:32:42.324154+00:00
-- url     : https://prove2.me/submissions/b362e3d9-3373-4cc8-a07b-792dd4cd7d45

import Definitions.hex_38.hex_5a.Def_Quantum_QuantumEntropy_Common_PositiveDefinitePerturbation
import Definitions.hex_73.hex_08.Def_Quantum_QuantumEntropy_Common_OperatorScalarTower
import Definitions.hex_8d.hex_58.Def_Quantum_QuantumEntropy_SandwichedRenyiRelativeEntropy
import Definitions.hex_b7.hex_8d.Def_Quantum_QuantumEntropy_HaarUnitaryMeasureCore
import Definitions.hex_7c.hex_ec.Def_Quantum_QuantumEntropy_TensorCFCCore
import Definitions.hex_d2.hex_5e.Def_Quantum_QuantumEntropy_SandwichedRenyi_QuasiJensen_Cone
import Theorems.hex_40.hex_c3.Thm_HaarUnitaryCLM_traceOutLeft_toLinearMap
import Theorems.hex_c5.hex_8e.Thm_HaarUnitaryCLM_traceOutRight_toLinearMap
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
import Theorems.hex_d9.hex_2e.Thm_SandwichedRenyiRelativeEntropy_quasiVar_eq_direct
import Theorems.hex_0c.hex_ab.Thm_TensorCFC_tensorMap_right_star
attribute [local simp] HaarUnitaryCLM.traceOutLeft_toLinearMap
attribute [local simp] HaarUnitaryCLM.traceOutRight_toLinearMap
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero


section
namespace SandwichedRenyiRelativeEntropy
open QuantumState QuantumChannel MeasureTheory TensorProduct
open GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
universe u
private lemma isometricConjHom_continuous
    {ℋ ℋ' : Type u} [Qudit ℋ] [Qudit ℋ']
    (V : ℋ →ₗ[ℂ] ℋ')
    (hV : (LinearMap.adjoint V).comp V = (1 : L ℋ)) :
    Continuous (isometricConjHomLM V hV) := by
  change Continuous (isometricConjLM V)
  exact (isometricConjLM V).continuous_of_finiteDimensional
private lemma quasispectrum_finite {ℋ : Type u} [Qudit ℋ] (a : L ℋ) :
    (quasispectrum ℝ a).Finite := by
  letI : IsScalarTower ℝ ℂ (L ℋ) :=
    RestrictScalars.isScalarTower ℝ ℂ (L ℋ)
  rw [quasispectrum_eq_spectrum_union_zero, ← spectrum.preimage_algebraMap ℂ]
  exact ((Module.End.finite_spectrum a).preimage
    (FaithfulSMul.algebraMap_injective ℝ ℂ).injOn).union (Set.finite_singleton 0)
private lemma nonUnital_rpow_map
    {ℋ ℋ' : Type u} [Qudit ℋ] [Qudit ℋ']
    (ψ : L ℋ →⋆ₙₐ[ℂ] L ℋ') (hψ : Continuous ψ)
    {A : L ℋ} (hA : 0 ≤ A) (hψA : 0 ≤ ψ A) {p : ℝ} (hp : p ≠ 0) :
    CFC.rpow (ψ A) p = ψ (CFC.rpow A p) := by
  letI : IsScalarTower ℝ ℂ (L ℋ) :=
    RestrictScalars.isScalarTower ℝ ℂ (L ℋ)
  letI : IsScalarTower ℝ ℂ (L ℋ') :=
    RestrictScalars.isScalarTower ℝ ℂ (L ℋ')
  let f : ℝ → ℝ := fun x => x ^ p
  have hf0 : f 0 = 0 := by simp [f, Real.zero_rpow hp]
  have hcontA : ContinuousOn f (quasispectrum ℝ A) :=
    (quasispectrum_finite A).continuousOn _
  have hcontψA : ContinuousOn f (quasispectrum ℝ (ψ A)) :=
    (quasispectrum_finite (ψ A)).continuousOn _
  have hAeq : CFC.rpow A p = cfc f A := CFC.rpow_eq_cfc_real (ha := hA)
  have hψAeq : CFC.rpow (ψ A) p = cfc f (ψ A) := CFC.rpow_eq_cfc_real (ha := hψA)
  have hcfcA : cfcₙ f A = cfc f A := cfcₙ_eq_cfc hcontA hf0
  have hcfcψA : cfcₙ f (ψ A) = cfc f (ψ A) := cfcₙ_eq_cfc hcontψA hf0
  rw [hAeq, hψAeq, ← hcfcA, ← hcfcψA]
  exact (NonUnitalStarAlgHomClass.map_cfcₙ (S := ℂ) ψ f A hcontA hf0 hψ
    (IsSelfAdjoint.of_nonneg hA) (IsSelfAdjoint.of_nonneg hψA)).symm
private lemma isometricConj_rpow {ℋ ℋ' : Type u} [Qudit ℋ] [Qudit ℋ']
    (V : ℋ →ₗ[ℂ] ℋ') (hV : (LinearMap.adjoint V).comp V = (1 : L ℋ))
    {ω : L ℋ} (hω : (0 : L ℋ) ≤ ω) {p : ℝ} (hp : p ≠ 0) :
    CFC.rpow (isometricConjHomLM V hV ω) p =
      isometricConjHomLM V hV (CFC.rpow ω p) := by
  let ψ := isometricConjHomLM V hV
  have hψ_cont : Continuous ψ := isometricConjHom_continuous V hV
  have hψω_nn : (0 : L ℋ') ≤ ψ ω := map_nonneg ψ hω
  exact nonUnital_rpow_map ψ hψ_cont hω hψω_nn hp
end SandwichedRenyiRelativeEntropy
end

set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open QuantumState QuantumChannel MeasureTheory TensorProduct
open GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
universe u
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution {ℋ ℋ' : Type u} [Qudit ℋ] [Qudit ℋ']
    (V : ℋ →ₗ[ℂ] ℋ') (hV : (LinearMap.adjoint V).comp V = (1 : L ℋ))
    {α : ℝ} (hα0 : 0 < α) (hα_ne1 : α ≠ 1)
    {ρ σ : L ℋ} (hσ : (0 : L ℋ) ≤ σ) {G : L ℋ'} (hG : (0 : L ℋ') ≤ G) :
    quasiVar α ((V.comp ρ).comp (LinearMap.adjoint V))
        ((V.comp σ).comp (LinearMap.adjoint V)) G =
      quasiVar α ρ σ ((LinearMap.adjoint V).comp (G.comp V)) := by
  let ψ := isometricConjHomLM V hV
  set GV : L ℋ := (LinearMap.adjoint V).comp (G.comp V) with hGV_def
  set c : ℝ := (α - 1) / (2 * α) with hc_def
  set q : ℝ := α / (α - 1) with hq_def
  have hc_ne : c ≠ 0 := div_ne_zero (sub_ne_zero.mpr hα_ne1) (by positivity)
  have hq_ne : q ≠ 0 := div_ne_zero (ne_of_gt hα0) (sub_ne_zero.mpr hα_ne1)
  have hGV_nn : (0 : L ℋ) ≤ GV :=
    (LinearMap.nonneg_iff_isPositive _).2 <| by
      rw [hGV_def]
      exact ((LinearMap.nonneg_iff_isPositive G).1 hG).adjoint_conj V
  have h_tr_conj (X : L ℋ) : Tr (ψ X) = Tr X := by
    change Tr ((V.comp X).comp (LinearMap.adjoint V)) = Tr X
    rw [LinearMap.comp_assoc, LinearMap.trace_comp_comm', LinearMap.comp_assoc, hV]; rfl
  have hterm1 : Tr (G * ψ ρ) = Tr (GV * ρ) := by
    rw [show ψ ρ = (V.comp ρ).comp (LinearMap.adjoint V) from rfl, hGV_def]
    change Tr (((G.comp V).comp ρ).comp (LinearMap.adjoint V)) =
      Tr (((LinearMap.adjoint V).comp (G.comp V)).comp ρ)
    rw [LinearMap.trace_comp_comm']
    rfl
  have hinner : ψ (CFC.rpow σ c) * G * ψ (CFC.rpow σ c) =
      ψ (CFC.rpow σ c * GV * CFC.rpow σ c) := by
    rw [hGV_def]
    ext x
    rfl
  have hY_nn : (0 : L ℋ) ≤
      CFC.rpow σ c * GV * CFC.rpow σ c := by
    have hP_nn : (0 : L ℋ) ≤ CFC.rpow σ c := CFC.rpow_nonneg
    have h := star_left_conjugate_nonneg hGV_nn (CFC.rpow σ c)
    rwa [(IsSelfAdjoint.of_nonneg hP_nn).star_eq] at h
  change quasiVar α ((V.comp ρ).comp (LinearMap.adjoint V))
      ((V.comp σ).comp (LinearMap.adjoint V)) G = quasiVar α ρ σ GV
  rw [quasiVar_eq_direct, quasiVar_eq_direct]
  change (α : ℂ) * Tr (G * ψ ρ) -
      ((α - 1 : ℝ) : ℂ) * Tr (CFC.rpow
        (CFC.rpow (ψ σ) ((α - 1) / (2 * α)) * G *
          CFC.rpow (ψ σ) ((α - 1) / (2 * α))) (α / (α - 1))) =
    (α : ℂ) * Tr (GV * ρ) -
      ((α - 1 : ℝ) : ℂ) * Tr (CFC.rpow
        (CFC.rpow σ ((α - 1) / (2 * α)) * GV *
          CFC.rpow σ ((α - 1) / (2 * α))) (α / (α - 1)))
  rw [← hc_def, ← hq_def, isometricConj_rpow V hV hσ hc_ne, hinner,
      isometricConj_rpow V hV hY_nn hq_ne, h_tr_conj, hterm1]
end SandwichedRenyiRelativeEntropy
