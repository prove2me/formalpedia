-- Prove2me | Definitions.hex_31.hex_ac.Def_Quantum_TraceInequality_GeneralizedPerspectiveFunction
-- name    : Quantum_TraceInequality_GeneralizedPerspectiveFunction
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:34:00.600231+00:00
-- url     : https://prove2.me/theorems/31ac0011-1111-5f8a-89ae-172dd1a2b6fc
-- title:
--   Generalized Perspective Function
-- statement:
--   Definitions and structural lemmas for Generalized Perspective Function, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/GeneralizedPerspectiveFunction.lean

import Definitions.hex_96.hex_17.Def_Quantum_TraceInequality_JensenOperatorInequality
set_option autoImplicit true
namespace GeneralizedPerspectiveFunction
universe u
open LownerHeinzTheorem
open JensenOperatorInequality
section Convexity
variable {E F G : Type*}
variable [AddCommMonoid E] [Module ℝ E]
variable [AddCommMonoid F] [Module ℝ F]
variable [Preorder G] [AddCommMonoid G] [Module ℝ G]
def JointlyConvexOn (s : Set E) (t : Set F) (Φ : E → F → G) : Prop :=
  ∀ ⦃A₁ A₂ : E⦄ ⦃B₁ B₂ : F⦄ ⦃θ : ℝ⦄,
    A₁ ∈ s → A₂ ∈ s → B₁ ∈ t → B₂ ∈ t →
    0 ≤ θ → θ ≤ 1 →
    Φ ((1 - θ) • A₁ + θ • A₂) ((1 - θ) • B₁ + θ • B₂)
      ≤ (1 - θ) • Φ A₁ B₁ + θ • Φ A₂ B₂
def JointlyConvex (Φ : E → F → G) : Prop :=
  JointlyConvexOn (Set.univ : Set E) (Set.univ : Set F) Φ
def JointlyConcaveOn (s : Set E) (t : Set F) (Φ : E → F → G) : Prop :=
  ∀ ⦃A₁ A₂ : E⦄ ⦃B₁ B₂ : F⦄ ⦃θ : ℝ⦄,
    A₁ ∈ s → A₂ ∈ s → B₁ ∈ t → B₂ ∈ t →
    0 ≤ θ → θ ≤ 1 →
    (1 - θ) • Φ A₁ B₁ + θ • Φ A₂ B₂
      ≤ Φ ((1 - θ) • A₁ + θ • A₂) ((1 - θ) • B₁ + θ • B₂)
def JointlyConcave (Φ : E → F → G) : Prop :=
  JointlyConcaveOn (Set.univ : Set E) (Set.univ : Set F) Φ
end Convexity
section Definition
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [Nontrivial ℋ]
noncomputable def hSqrt (h : ℝ → ℝ) (B : QuantumState.B ℋ) : QuantumState.B ℋ :=
  cfcR (fun x : ℝ ↦ (h x) ^ ((1 : ℝ) / 2)) B
noncomputable def hInvSqrt (h : ℝ → ℝ) (B : QuantumState.B ℋ) : QuantumState.B ℋ :=
  cfcR (fun x : ℝ ↦ (h x) ^ ((-1 : ℝ) / 2)) B
noncomputable def generalizedPerspective (f h : ℝ → ℝ) (A B : QuantumState.B ℋ)
    : QuantumState.B ℋ :=
  hSqrt h B * cfcR f (hInvSqrt h B * A * hInvSqrt h B) * hSqrt h B
scoped infixl:70 " Δ " => generalizedPerspective
end Definition
section Theorem25Forward
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [Nontrivial ℋ]
def psdSet : Set (QuantumState.B ℋ) :=
  {A | IsSelfAdjoint A ∧ spectrum ℝ A ⊆ Set.Ici (0 : ℝ)}
def pdSet : Set (QuantumState.B ℋ) :=
  {A | IsSelfAdjoint A ∧ spectrum ℝ A ⊆ Set.Ioi (0 : ℝ)}
section CondVCore
noncomputable local instance _p2m_local_instance_ec90cc97e2_237 : Module ℝ (ℋ →L[ℂ] ℋ) := inferInstance
noncomputable local instance _p2m_local_instance_ec90cc97e2_238 : Algebra ℝ (ℋ →L[ℂ] ℋ) := inferInstance
end CondVCore
end Theorem25Forward
end GeneralizedPerspectiveFunction


