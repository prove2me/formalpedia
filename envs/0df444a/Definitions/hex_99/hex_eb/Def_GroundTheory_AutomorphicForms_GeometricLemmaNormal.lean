-- Prove2me | Definitions.hex_99.hex_eb.Def_GroundTheory_AutomorphicForms_GeometricLemmaNormal
-- name    : GroundTheory_AutomorphicForms_GeometricLemmaNormal
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T04:50:25.087674+00:00
-- url     : https://prove2.me/theorems/99eb7672-7a88-4995-92ef-6864160eb067
-- title:
--   Geometric Lemma Normal
-- statement:
--   Definitions and structural lemmas for Geometric Lemma Normal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GeometricLemmaNormal.lean

import Mathlib
import Definitions.hex_a3.hex_00.Def_GroundTheory_AutomorphicForms_GeometricLemmaUnnormalized
import Definitions.hex_d9.hex_40.Def_GroundTheory_AutomorphicForms_GeometricLemmaCharacters
import Definitions.hex_d9.hex_97.Def_GroundTheory_AutomorphicForms_GeometricLemmaModular
import Definitions.hex_d8.hex_7c.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellChar
import Definitions.hex_6a.hex_a6.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellSurjective
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_5a.hex_a0.Thm_GroundTheory_Automorphic_Parabolic_cellLeviParabolic_le_levi
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply


set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Automorphic
namespace Parabolic
open Matrix Iwasawa GLnLocal ValuativeRel
open scoped NNReal
section Pairs
variable {ι : Type*} [Fintype ι]
end Pairs
section DiagonalIdentity
open Measures
variable {n : ℕ}
def leftExponent (γ δ : Fin n → ℕ) (p : Fin n × Fin n) : ℕ :=
  (if γ p.1 < γ p.2 ∧ δ p.2 < δ p.1 then 1 else 0) * 2 + (if δ p.1 < δ p.2 then 1 else 0) +
    (if δ p.1 = δ p.2 ∧ γ p.1 < γ p.2 then 1 else 0)
def rightExponent (γ δ : Fin n → ℕ) (p : Fin n × Fin n) : ℕ :=
  (if γ p.1 = γ p.2 ∧ δ p.1 < δ p.2 then 1 else 0) + (if γ p.1 < γ p.2 then 1 else 0)
end DiagonalIdentity
section Normalized
open MeasureTheory Measure Measures
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable (F) in

def normLeviParSqrtModular (γ δ : Fin n → ℕ) : leviPar F n γ δ →* ℂ where
  toFun l := ((NNReal.sqrt (modularCharacter l) : ℝ) : ℂ)
  map_one' := by simp
  map_mul' l l' := by simp [NNReal.sqrt_mul]
variable (F) in

def normLeviParInvSqrtModular (γ δ : Fin n → ℕ) : leviPar F n γ δ →* ℂ where
  toFun l := (normLeviParSqrtModular F γ δ l)⁻¹
  map_one' := by simp
  map_mul' l l' := by rw [map_mul, mul_inv]
variable {β : Fin n → ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  (σ : Representation ℂ (levi F n β) W)
variable (β) in

def innerJacquetRep (δ : Fin n → ℕ) :
    Representation ℂ (leviPar F n β δ)
      (Representation.Coinvariants (σ.comp (leviUnipotent F n β δ).subtype)) :=
  twist (normLeviParInvSqrtModular F β δ) (levJacquetAction β σ δ)
variable {γ : Fin n → ℕ} (w : Equiv.Perm (Fin n))
variable (γ) in

def normInducing : Representation ℂ (cellLeviSub F β γ w) (innerJacquetSpace β γ w σ) :=
  twist ((normLeviParSqrtModular F γ (β ∘ w)).comp (cellLeviSubIncl F β γ w))
    ((innerJacquetRep β σ (γ ∘ ⇑w⁻¹)).comp ((cellInnerHom β γ w).comp (cellLeviSubIncl F β γ w)))
end Normalized
section DiagonalValues
open MeasureTheory Measure Measures
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {β γ : Fin n → ℕ} {w : Equiv.Perm (Fin n)}
theorem diagPow_apply_ne (μ : Fin n → ℤ) {i j : Fin n} (h : i ≠ j) :
    ((Cartan.diagPow F n μ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j = 0 := by
  rw [Cartan.coe_diagPow, Matrix.diagonal_apply_ne _ h]
theorem diagPow_mem_blockUpper' {α : Type*} [LinearOrder α] (δ : Fin n → α) (μ : Fin n → ℤ) :
    Cartan.diagPow F n μ ∈ blockUpper F n δ := fun i j hij =>
  diagPow_apply_ne μ fun e => by rw [e] at hij; exact lt_irrefl _ hij
end DiagonalValues
section Identity
open MeasureTheory Measure Measures
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {β γ : Fin n → ℕ} {w : Equiv.Perm (Fin n)}
variable (F β γ w) in

def cellScalarHom : leviPar F n γ (β ∘ w) →* ℂ :=
  ((invSqrtModular F n γ).comp (leviIncl.comp (Subgroup.inclusion
      (cellLeviParabolic_le_levi (F := F) (β := β) (γ := γ) (w := w))))) *
    cellCharHom F β γ w *
    ((sqrtModular F n β).comp ((permConj F β w).comp
      (Subgroup.inclusion (cellLeviParabolic_le_blockUpper (F := F) (β := β) (γ := γ) (w := w)))))
variable (F β γ w) in

def normScalarHom : leviPar F n γ (β ∘ w) →* ℂ :=
  normLeviParSqrtModular F γ (β ∘ w) *
    (normLeviParInvSqrtModular F β (γ ∘ ⇑w⁻¹)).comp ((cellInnerHom β γ w).comp
      (MonoidHom.id (leviPar F n γ (β ∘ w)) : leviPar F n γ (β ∘ w) →* cellLeviParabolic F β γ w))
end Identity
end Parabolic
end GroundTheory.Automorphic


