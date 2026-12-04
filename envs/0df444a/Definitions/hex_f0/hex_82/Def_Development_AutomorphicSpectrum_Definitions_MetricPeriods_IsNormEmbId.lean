-- Prove2me | Definitions.hex_f0.hex_82.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsNormEmbId
-- name    : Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsNormEmbId
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T10:20:06.219649+00:00
-- url     : https://prove2.me/theorems/f082199a-9bc9-5b38-a081-1d4717fb41af
-- title:
--   Is Norm Emb Id
-- statement:
--   Definitions and structural lemmas for Is Norm Emb Id, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/MetricPeriods/IsNormEmbId.lean

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_13.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfInnerSmooth
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_d8.hex_4a.Thm_Formalism_FrobeniusOrbits_Cond_fix
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_bd.hex_a3.Thm_GlobalTheory_MultMem_LinOn_sum
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.MainNotions.S Formalism.REAL Formalism.L2.Theta GlobalTheory.SmVec
open scoped InnerProductSpace
namespace GlobalTheory.CompanionTheory.UnitaryFramesMetricPeriods
variable {n r : ℕ}
def nsq (y : Fin n → ℂ) : ℝ := ∑ a, ‖y a‖ ^ 2
def ball (ε : Fin n → Bool) (ρ : ℝ) : Set (UJ ε) := {u | hs (umat u - 1) ≤ ρ ^ 2}
structure IsFrame (ε : Fin n → Bool) (ε' : Fin r → Bool) (ι : UJ ε' →* UJ ε) (z : Fin n → ℂ)
    (F : Matrix (Fin n) (Fin r) ℂ) : Prop where
  codim : r + 1 = n
  gram : Fᴴ * Jm ε * F = Jm ε'
  perp : (Fᴴ * Jm ε) *ᵥ z = 0
  one : star z ⬝ᵥ (Jm ε *ᵥ z) = 1
  act : ∀ h, umat (ι h) * F = F * umat h
  fix : ∀ h, umat (ι h) *ᵥ z = z
def IsStab (ε : Fin n → Bool) (ε' : Fin r → Bool) (ι : UJ ε' →* UJ ε) (z : Fin n → ℂ) : Prop :=
  ∃ F, IsFrame ε ε' ι z F
def IsStdStab (ε : Fin n → Bool) (ε' : Fin r → Bool) (ι : UJ ε' →* UJ ε) (z : Fin n → ℂ) : Prop :=
  ∃ F, IsFrame ε ε' ι z F ∧ Fᴴ * F = 1 ∧ Fᴴ *ᵥ z = 0 ∧ nsq z = 1
def IsNormEmb {ε : Fin n → Bool} {ε' : Fin r → Bool} (ι : UJ ε' →* UJ ε) : Prop :=
  Continuous ι ∧ ∀ h, hs (umat (ι h) - 1) = hs (umat h - 1)
section Groups
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B]
structure IsU (ρ : Γ → (A →L[ℂ] A)) : Prop where
  one : ρ 1 = 1
  mul : ∀ a b, ρ (a * b) = ρ a * ρ b
  norm : ∀ g x, ‖ρ g x‖ = ‖x‖
  cont : ∀ x, Continuous fun g => ρ g x
def IsMap (σ : Γ → (A →L[ℂ] A)) (ρ : Γ → (B →L[ℂ] B)) (j : A →L[ℂ] B) : Prop := ∀ g x, j (σ g x) = ρ g (j x)
def IsIsoMap (σ : Γ → (A →L[ℂ] A)) (ρ : Γ → (B →L[ℂ] B)) (j : A →L[ℂ] B) : Prop := IsMap σ ρ j ∧ ∀ x, ‖j x‖ = ‖x‖
def IsFd [MeasurableSpace Γ] (ν : Measure Γ) (σ : Γ → (A →L[ℂ] A)) (d : ℝ) : Prop :=
  0 < d ∧ ∀ v w v' w' : A, Integrable (fun g => ⟪w, σ g v⟫_ℂ * star ⟪w', σ g v'⟫_ℂ) ν ∧
    ∫ g, ⟪w, σ g v⟫_ℂ * star ⟪w', σ g v'⟫_ℂ ∂ν = ⟪v', v⟫_ℂ * ⟪w, w'⟫_ℂ / (d : ℂ)
end Groups
section Reps
variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [NormedAddCommGroup B] [InnerProductSpace ℂ B]
def onU (ε : Fin n → Bool) (π : Matrix (Fin n) (Fin n) ℂ → (A →L[ℂ] A)) : UJ ε → (A →L[ℂ] A) := fun g => π (umat g)
def res {ε : Fin n → Bool} {ε' : Fin r → Bool} (ι : UJ ε' →* UJ ε) (π : Matrix (Fin n) (Fin n) ℂ → (A →L[ℂ] A)) :
    UJ ε' → (A →L[ℂ] A) := fun h => π (umat (ι h))
def sob (π : Matrix (Fin n) (Fin n) ℂ → (A →L[ℂ] A)) (L : List (List (Matrix (Fin n) (Fin n) ℂ))) (x : A) : ℝ :=
  (L.map fun l => ‖word π l x‖).sum
def InLie (ε : Fin n → Bool) (L : List (List (Matrix (Fin n) (Fin n) ℂ))) : Prop := ∀ l ∈ L, ∀ X ∈ l, X ∈ lieG (Jm ε)
structure IsSmForm {ε : Fin n → Bool} {ε' : Fin r → Bool} (ι : UJ ε' →* UJ ε)
    (π : Matrix (Fin n) (Fin n) ℂ → (A →L[ℂ] A)) (σ : Matrix (Fin r) (Fin r) ℂ → (B →L[ℂ] B))
    (β : smSub (Jm ε) π →ₗ[ℂ] smSub (Jm ε') σ →ₗ⋆[ℂ] ℂ) : Prop where
  cont : ∃ (L : List (List (Matrix (Fin n) (Fin n) ℂ))) (L' : List (List (Matrix (Fin r) (Fin r) ℂ))) (C : ℝ),
    InLie ε L ∧ InLie ε' L' ∧ ∀ x y, ‖β x y‖ ≤ C * sob π L x * sob σ L' y
  inv : ∀ (h : UJ ε') (x x' : smSub (Jm ε) π) (y y' : smSub (Jm ε') σ), (x' : A) = res ι π h x → (y' : B) = onU ε' σ h y →
    β x' y' = β x y
end Reps
def Word (ε : Fin n → Bool) (lam : Fin n → ℝ) (ε' : Fin r → Bool) (mu : Fin r → ℝ) : Prop :=
  Function.Injective (Sum.elim lam mu) ∧
    ∀ a b : Fin n ⊕ Fin r, Sum.elim lam mu b < Sum.elim lam mu a →
      (∀ c, ¬ (Sum.elim lam mu b < Sum.elim lam mu c ∧ Sum.elim lam mu c < Sum.elim lam mu a)) →
      (a.isLeft = b.isLeft ↔ Sum.elim ε ε' a ≠ Sum.elim ε ε' b)
end GlobalTheory.CompanionTheory.UnitaryFramesMetricPeriods
end


