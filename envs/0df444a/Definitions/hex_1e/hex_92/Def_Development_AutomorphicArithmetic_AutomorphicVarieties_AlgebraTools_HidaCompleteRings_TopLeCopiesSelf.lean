-- Prove2me | Definitions.hex_1e.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_TopLeCopiesSelf
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_TopLeCopiesSelf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T10:44:15.924876+00:00
-- url     : https://prove2.me/theorems/1e92b9ad-d4cd-4cfd-b11d-da5ae364472d
-- title:
--   Top Le Copies Self
-- statement:
--   Definitions and structural lemmas for Top Le Copies Self, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/TopLeCopiesSelf.lean

import Mathlib
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
section Alg
variable {k G V N : Type} [Field k] [Group G] [AddCommGroup V] [Module k V] [AddCommGroup N] [Module k N]
def Stab (ρ : Representation k G V) (W : Submodule k V) : Prop := ∀ g, ∀ v ∈ W, ρ g v ∈ W
structure IrrSub (ρ : Representation k G V) (W : Submodule k V) : Prop where
  stab : Stab ρ W
  ne : W ≠ ⊥
  irr : ∀ W' ≤ W, Stab ρ W' → W' = ⊥ ∨ W' = W
abbrev Into (ρ : Representation k G V) (Y : Submodule k V) (σ : Representation k G N) : Type :=
  {f : N →ₗ[k] V // (∀ g v, f (σ g v) = ρ g (f v)) ∧ LinearMap.range f ≤ Y}
def copies (ρ : Representation k G V) (Y : Submodule k V) (σ : Representation k G N) : Submodule k V :=
  ⨆ f : Into ρ Y σ, LinearMap.range f.1
def piRep (ρ : Representation k G V) (ι : Type) : Representation k G (ι → V) where
  toFun g := LinearMap.compLeft (ρ g) ι
  map_one' := by ext1 F; simp; rfl
  map_mul' a b := by ext1 F; simp; rfl
def IsTypeVec (σ : Representation k G N) (K : Subgroup G) {μ : Type} [Fintype μ] (τ : K → Matrix μ μ k) (e : μ → N) : Prop :=
  ∀ (x : K) a, ∑ b, τ x a b • σ x (e b) = e a
end Alg
structure LocFac {G H : Type} [Group G] [Group H] (j : H →* G) (p : G →* H) : Prop where
  left : ∀ h, p (j h) = h
  comm : ∀ g, p g = 1 → ∀ h, Commute (j h) g
structure PosForm {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) : Prop where
  herm : ∀ u v, star (B u v) = B v u
  nonneg : ∀ v, 0 ≤ (B v v).re
  defn : ∀ v, B v v = 0 → v = 0
  inv : ∀ g u v, B (ρ g u) (ρ g v) = B u v
section Mass
variable {G : Type} [Group G]
def stabGrp (Γ K : Subgroup G) (x : G) : Subgroup G := Γ ⊓ K.map (MulAut.conj x).toMonoidHom
def massSum (Γ K : Subgroup G) (φ : G → ℂ) : ℂ :=
  ∑ᶠ q : DoubleCoset.Quotient (Γ : Set G) K, φ q.out / (Nat.card (stabGrp Γ K q.out) : ℂ)
structure FinMass (Γ K : Subgroup G) : Prop where
  fin : Finite (DoubleCoset.Quotient (Γ : Set G) K)
  stab : ∀ x, Finite (stabGrp Γ K x)
end Mass
end UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite


