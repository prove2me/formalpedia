-- Prove2me | Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JmMulJm
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_JmMulJm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T20:23:21.627056+00:00
-- url     : https://prove2.me/theorems/905aa722-3712-5d7b-baf5-f5d1b1b8d4f1
-- title:
--   Jm Mul Jm
-- statement:
--   Definitions and structural lemmas for Jm Mul Jm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/JmMulJm.lean

import Mathlib
import Definitions.hex_ab.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAlgLowZero
import Definitions.hex_24.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SmoothCartan
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_72.hex_ec.Thm_GroundTheory_Automorphic_UnitaryRep_directSum_apply
import Theorems.hex_4f.hex_fd.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
import Theorems.hex_59.hex_ff.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.AdL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.Ad_one
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_Ad
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_bracket
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightDerivEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightTranslateEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.derivLie_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.directSum_apply
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a


set_option autoImplicit false
noncomputable section
open scoped Matrix.Norms.L2Operator
open ReciprocityTheory.ChartRestriction.DS Matrix
namespace GlobalTheory.Kg
variable {T : Type} [Fintype T] [DecidableEq T] {n : ℕ}
abbrev MatT (T : Type) (n : ℕ) : Type := T → Matrix (Fin n) (Fin n) ℂ
def UJfam (ε : T → Fin n → Bool) : Subgroup (MatT T n)ˣ where
  carrier := {g | ∀ τ, (g.val τ)ᴴ * Jm (ε τ) * g.val τ = Jm (ε τ)}
  one_mem' τ := by simp
  mul_mem' {g h} hg hh τ := by
    simp only [Units.val_mul, Pi.mul_apply, Matrix.conjTranspose_mul]
    calc (h.val τ)ᴴ * (g.val τ)ᴴ * Jm (ε τ) * (g.val τ * h.val τ)
        = (h.val τ)ᴴ * ((g.val τ)ᴴ * Jm (ε τ) * g.val τ) * h.val τ := by simp only [Matrix.mul_assoc]
      _ = Jm (ε τ) := by rw [hg τ, hh τ]
  inv_mem' {g} hg τ := by
    have h1 : g.val τ * (g⁻¹).val τ = 1 := by
      rw [← Pi.mul_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one, Pi.one_apply]
    calc ((g⁻¹).val τ)ᴴ * Jm (ε τ) * (g⁻¹).val τ
        = ((g⁻¹).val τ)ᴴ * ((g.val τ)ᴴ * Jm (ε τ) * g.val τ) * (g⁻¹).val τ := by rw [hg τ]
      _ = (g.val τ * (g⁻¹).val τ)ᴴ * Jm (ε τ) * (g.val τ * (g⁻¹).val τ) := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Jm (ε τ) := by rw [h1]; simp
def uJfam (ε : T → Fin n → Bool) : Submodule ℝ (MatT T n) where
  carrier := {X | ∀ τ, (X τ)ᴴ * Jm (ε τ) + Jm (ε τ) * X τ = 0}
  add_mem' {X Y} hX hY τ := by
    simp only [Pi.add_apply, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add]
    calc (X τ)ᴴ * Jm (ε τ) + (Y τ)ᴴ * Jm (ε τ) + (Jm (ε τ) * X τ + Jm (ε τ) * Y τ)
        = ((X τ)ᴴ * Jm (ε τ) + Jm (ε τ) * X τ) + ((Y τ)ᴴ * Jm (ε τ) + Jm (ε τ) * Y τ) := by abel
      _ = 0 := by rw [hX τ, hY τ, add_zero]
  zero_mem' τ := by simp
  smul_mem' c X hX τ := by
    have h : ((c • X) τ) = (c : ℂ) • X τ := by ext; simp
    rw [h, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul]
    have hs : star (c : ℂ) = (c : ℂ) := Complex.conj_ofReal c
    rw [hs, ← smul_add]
    simp [hX τ]
def reU (ε : T → Fin n → Bool) (τ : T) (a b : Fin n) : MatT T n :=
  fun σ => if σ = τ then (1 / 2 : ℂ) • (Matrix.single a b 1 - Jm (ε τ) * (Matrix.single a b 1)ᴴ * Jm (ε τ)) else 0
def imU (ε : T → Fin n → Bool) (τ : T) (a b : Fin n) : MatT T n :=
  fun σ => if σ = τ then (-Complex.I / 2) • (Matrix.single a b 1 + Jm (ε τ) * (Matrix.single a b 1)ᴴ * Jm (ε τ)) else 0
end GlobalTheory.Kg
end


