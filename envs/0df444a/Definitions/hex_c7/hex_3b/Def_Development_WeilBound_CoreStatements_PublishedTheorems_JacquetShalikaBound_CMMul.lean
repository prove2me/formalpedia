-- Prove2me | Definitions.hex_c7.hex_3b.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_CMMul
-- name    : Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_CMMul
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-30T15:48:28.059076+00:00
-- url     : https://prove2.me/theorems/c73b1cba-27fa-5e4c-ba30-d94a8098e708
-- title:
--   CMMul
-- statement:
--   Definitions and structural lemmas for CMMul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaBound/CMMul.lean

import Mathlib
import Definitions.hex_af.hex_10.Def_GroundTheory_AutomorphicForms_MacdonaldWhittakerHecke
import Definitions.hex_d7.hex_d1.Def_GroundTheory_AutomorphicForms_MeasuresModulus
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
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
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical
open scoped ValuativeRel
namespace PositivityTheory.JacquetShalikaLocal
variable {F : Type} [Field F] {n : ℕ}
def cM (n k : ℕ) (x : Fin (k + 1) → F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => if h : (j : ℕ) = k + 1 ∧ (i : ℕ) < k + 1 then x ⟨i, h.2⟩ else 0
theorem cM_mul (k : ℕ) (x y : Fin (k + 1) → F) : cM n k x * cM n k y = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  simp only [cM, Matrix.of_apply]
  by_cases h1 : (l : ℕ) = k + 1
  · have h2 : ¬ ((l : ℕ) < k + 1) := by omega
    rw [dif_neg (show ¬ ((j : ℕ) = k + 1 ∧ (l : ℕ) < k + 1) from fun h => h2 h.2), mul_zero]
  · rw [dif_neg (show ¬ ((l : ℕ) = k + 1 ∧ (i : ℕ) < k + 1) from fun h => h1 h.1), zero_mul]
def col (n k : ℕ) (x : Fin (k + 1) → F) : GL (Fin n) F where
  val := 1 + cM n k x
  inv := 1 - cM n k x
  val_inv := by rw [mul_sub, mul_one, add_mul, one_mul, cM_mul, add_zero, add_sub_cancel_right]
  inv_val := by rw [sub_mul, one_mul, mul_add, mul_one, cM_mul, add_zero, add_sub_cancel_right]
def inP (m : ℕ) (g : GL (Fin n) F) : Prop :=
  (∀ i j : Fin n, m ≤ (i : ℕ) → g i j = (1 : Matrix (Fin n) (Fin n) F) i j) ∧
    ∀ i j : Fin n, m < (j : ℕ) → g i j = (1 : Matrix (Fin n) (Fin n) F) i j
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
def inU (m : ℕ) (g : GL (Fin n) F) : Prop :=
  g ∈ unipotent F n ∧ ∀ i j : Fin n, (j : ℕ) ≤ m → g i j = (1 : Matrix (Fin n) (Fin n) F) i j
def Div {ι : Type} (c : ℕ) (A : Matrix ι ι F) : Prop := ∀ i j, ∃ y ∈ 𝒪[F], A i j = (uniformizer F : F) ^ c * y
variable (F) in

def lat (m M : ℕ) : Set (Fin m → F) := {x | ∀ i, (uniformizer F : F) ^ M * x i ∈ 𝒪[F]}
def PsiOK (ψ : AddChar F ℂ) : Prop :=
  (∀ x ∈ 𝒪[F], ψ x = 1) ∧ (∃ x : F, (uniformizer F : F) * x ∈ 𝒪[F] ∧ ψ x ≠ 1) ∧ ∀ x, ‖ψ x‖ = 1
variable {V : Type} [AddCommGroup V] [Module ℂ V]
def Smooth (ρ : Representation ℂ (GL (Fin n) F) V) : Prop :=
  ∀ u, ∃ c : ℕ, ∀ g : GL (Fin n) F, Div (c + 1) ((g : Matrix (Fin n) (Fin n) F) - 1) → ρ g u = u
def Whit (ρ : Representation ℂ (GL (Fin n) F) V) (ψ : AddChar F ℂ) (l : V →ₗ[ℂ] ℂ) : Prop :=
  ∀ g ∈ unipotent F n, ∀ u, l (ρ g u) = Whittaker.psiN ψ g * l u
def Unit' (ρ : Representation ℂ (GL (Fin n) F) V) (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) : Prop :=
  (∀ u u', starRingEnd ℂ (B u u') = B u' u) ∧ (∀ u, u ≠ 0 → 0 < (B u u).re) ∧ ∀ g u u', B (ρ g u) (ρ g u') = B u u'
def Heig (ρ : Representation ℂ (GL (Fin n) F) V) (v : V) (z : Fin n → ℂˣ) : Prop :=
  (∀ g ∈ integralGL F n, ρ g v = v) ∧ ∀ r ≤ n,
    ∑ᶠ c : GL (Fin n) F ⧸ integralGL F n, (minusculeSet F n r).indicator (fun _ => (1 : ℂ)) c.out • ρ c.out v =
      (sqrtQ F ^ (r * (n - r)) * evalAt z (esymmL n r)) • v
structure Inv (ρ : Representation ℂ (GL (Fin n) F) V) (ψ : AddChar F ℂ) (l : V →ₗ[ℂ] ℂ) (m : ℕ)
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) : Prop where
  herm : ∀ u u', starRingEnd ℂ (B u u') = B u' u
  psd : ∀ u, 0 ≤ (B u u).re
  null : ∀ u, B u u = 0 → l u = 0
  quasi : ∀ g, inP m g → ∀ u u', B (ρ g u) (ρ g u') =
    (((Measures.modulus (g : Matrix (Fin n) (Fin n) F).det : ℝ) : ℂ)) ^ (n - 1 - m) * B u u'
  equi : ∀ g, inU m g → ∀ u u', B u' (ρ g u) = Whittaker.psiN ψ g * B u' u
variable [MeasurableSpace F]
def Char (μ : Measure F) (ρ : Representation ℂ (GL (Fin n) F) V) (ψ : AddChar F ℂ) (k : ℕ)
    (B B' : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) : Prop :=
  ∀ u u', ∃ M₀ : ℕ, ∀ M, M₀ ≤ M → B' u' u =
    ∫ x in lat F (k + 1) M, ψ (-x (Fin.last k)) * B u' (ρ (col n k x) u) ∂(Measure.pi fun _ => μ)
end PositivityTheory.JacquetShalikaLocal
end


