-- Prove2me | Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:12:08.119689+00:00
-- url     : https://prove2.me/theorems/a4d86dc2-866a-5c83-87be-0043052eea97
-- title:
--   Finite Index Of Gamma Le
-- statement:
--   Definitions and structural lemmas for Finite Index Of Gamma Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteIndexOfGammaLe.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane Filter
open scoped MatrixGroups ModularForm Manifold Topology
namespace GlobalTheory.OddFrame
def IsMF (Γ : Subgroup SL(2, ℤ)) (k : ℤ) (f : ℍ → ℂ) : Prop :=
  (∀ γ ∈ Γ, f ∣[k] γ = f) ∧ MDiff f ∧ ∀ x : SL(2, ℤ), IsBoundedAtImInfty (f ∣[k] x)
def IsCF (Γ : Subgroup SL(2, ℤ)) (k : ℤ) (f : ℍ → ℂ) : Prop :=
  (∀ γ ∈ Γ, f ∣[k] γ = f) ∧ MDiff f ∧ ∀ x : SL(2, ℤ), IsZeroAtImInfty (f ∣[k] x)
def IsReps (Γ : Subgroup SL(2, ℤ)) {r : ℕ} (s : Fin r → SL(2, ℤ)) : Prop :=
  (∀ x : SL(2, ℤ), ∃ i, ∃ γ ∈ Γ, x = γ * s i ∨ x = -(γ * s i)) ∧
    ∀ i j, ∀ γ ∈ Γ, (s i = γ * s j ∨ s i = -(γ * s j)) → i = j
def evM {r : ℕ} (s : Fin r → SL(2, ℤ)) (w : Fin r → ℤ) (F : Fin r → ℍ → ℂ) (τ : ℍ) :
    Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun i j => (F j ∣[w j] s i) τ
def co (M : ℕ) (k : ℤ) (f : ℍ → ℂ) (x : SL(2, ℤ)) (n : ℕ) : ℂ :=
  (qExpansion (M : ℝ) (f ∣[k] x)).coeff n
def leadM (M : ℕ) {r : ℕ} (s : Fin r → SL(2, ℤ)) (w : Fin r → ℤ) (F : Fin r → ℍ → ℂ) :
    Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun i j => ∑ n ∈ Finset.range M, co M (w j) (F j) (s i) n
def Reduces (Γ : Subgroup SL(2, ℤ)) {r : ℕ} (w : Fin r → ℤ) (F : Fin r → ℍ → ℂ) : Prop :=
  ∃ (j₀ : Fin r) (w' : ℤ) (G E : ℍ → ℂ) (e : Fin r → ℍ → ℂ), w' < w j₀ ∧ Odd w' ∧ IsMF Γ w' G ∧
    (∀ j, MDiff (e j)) ∧ e j₀ ≠ 0 ∧
    ∀ (x : SL(2, ℤ)) (τ : ℍ), E τ * (G ∣[w'] x) τ = ∑ j, e j τ * (F j ∣[w j] x) τ
theorem IsMF.slash_top {k : ℤ} {f : ℍ → ℂ} (h : IsMF ⊤ k f) (x : SL(2, ℤ)) : f ∣[k] x = f := h.1 x (Subgroup.mem_top x)
def IsMF.toMF {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ} {f : ℍ → ℂ} (h : IsMF Γ k f) :
    ModularForm Γ k where
  toFun := f
  slash_action_eq' := by rintro _ ⟨γ, hγ, rfl⟩; exact h.1 γ hγ
  holo' := h.2.1
  bdd_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    exact fun γ _ => h.2.2 γ
def IsCF.toCF {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ} {f : ℍ → ℂ} (h : IsCF Γ k f) :
    CuspForm Γ k where
  toFun := f
  slash_action_eq' := by rintro _ ⟨γ, hγ, rfl⟩; exact h.1 γ hγ
  holo' := h.2.1
  zero_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    exact fun γ _ => h.2.2 γ
def IsMF.toLevelOne {k : ℤ} {f : ℍ → ℂ} (h : IsMF ⊤ k f) : ModularForm 𝒮ℒ k where
  toFun := f
  slash_action_eq' := by rintro _ ⟨γ, rfl⟩; exact h.slash_top γ
  holo' := h.2.1
  bdd_at_cusps' {c} hc := by
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    exact fun γ _ => h.2.2 γ
end GlobalTheory.OddFrame


