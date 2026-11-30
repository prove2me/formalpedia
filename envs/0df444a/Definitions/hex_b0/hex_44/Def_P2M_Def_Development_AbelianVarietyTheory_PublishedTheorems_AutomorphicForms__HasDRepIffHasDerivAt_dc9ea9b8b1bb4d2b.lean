-- Prove2me | Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:21:13.592752+00:00
-- url     : https://prove2.me/theorems/b0441175-54bb-5bcc-92f7-3a02b83048cb
-- title:
--   Has DRep Iff Has Deriv At
-- statement:
--   Definitions and structural lemmas for Has DRep Iff Has Deriv At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/HasDRepIffHasDerivAt.lean

import Mathlib
import Definitions.hex_0c.hex_31.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta Matrix Filter
open scoped Topology
namespace GlobalTheory.SmoothGlob
variable {n : ℕ}
def lieSet (ε : Fin n → Bool) : Set (Matrix (Fin n) (Fin n) ℂ) := {X | inG ε X}
section Target
variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
def HasDRep (π : Matrix (Fin n) (Fin n) ℂ → (E →L[ℂ] E)) (X : Matrix (Fin n) (Fin n) ℂ) (v w : E) : Prop :=
  Tendsto (fun t : ℝ => ((t : ℂ)⁻¹) • (π (NormedSpace.exp (t • X)) v - v)) (𝓝[≠] 0) (𝓝 w)
structure IsSmoothModRep (ε : Fin n → Bool) (p : ℕ → Seminorm ℂ E)
    (π dπ : Matrix (Fin n) (Fin n) ℂ → (E →L[ℂ] E)) : Prop where
  withSeminorms : WithSeminorms p
  map_one : π 1 = 1
  map_mul : ∀ a ∈ UJset ε, ∀ b ∈ UJset ε, π (a * b) = (π a).comp (π b)
  continuousOn : ∀ v : E, ContinuousOn (fun g => π g v) (UJset ε)
  hasDRep : ∀ X ∈ lieSet ε, ∀ v : E, HasDRep π X v (dπ X v)
  growth : ∀ i, ∃ (q : Seminorm ℂ E) (N : ℕ), Continuous q ∧
    ∀ g ∈ UJset ε, ∀ v : E, p i (π g v) ≤ (1 + hs g) ^ N * q v
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
def sobNorm (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (S : List (List (Matrix (Fin n) (Fin n) ℂ))) (w : H) : ℝ :=
  (S.map fun l => ‖l.foldr (dRep σ) w‖).sum
def IsGKMap (ε : Fin n → Bool) (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H))
    (π dπ : Matrix (Fin n) (Fin n) ℂ → (E →L[ℂ] E)) (T : H →ₗ[ℂ] E) : Prop :=
  (∀ k ∈ Kset ε, ∀ v, IsKFin ε σ v → T (σ k v) = π k (T v)) ∧
    ∀ X ∈ lieSet ε, ∀ v, IsKFin ε σ v → T (dRep σ X v) = dπ X (T v)
def IsSmoothGMap (ε : Fin n → Bool) (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (p : ℕ → Seminorm ℂ E)
    (π : Matrix (Fin n) (Fin n) ℂ → (E →L[ℂ] E)) (T : H →ₗ[ℂ] E) : Prop :=
  (∀ g ∈ UJset ε, ∀ w, SmoothVec (lieSet ε) σ w → T (σ g w) = π g (T w)) ∧
    ∀ i, ∃ (S : List (List (Matrix (Fin n) (Fin n) ℂ))) (C : ℝ), (∀ l ∈ S, ∀ X ∈ l, X ∈ lieSet ε) ∧
      ∀ w, SmoothVec (lieSet ε) σ w → p i (T w) ≤ C * sobNorm σ S w
end Target
def stdOp (g : Matrix (Fin n) (Fin n) ℂ) : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' g)
end GlobalTheory.SmoothGlob
namespace GlobalTheory.Published
open GlobalTheory.SmoothGlob
def CasselmanWallach : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool)
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), IsURepOn (UJset ε) σ → IsIrredOn (UJset ε) σ →
    ∀ (E : Type) [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E] [T2Space E]
      (p : ℕ → Seminorm ℂ E) (π dπ : Matrix (Fin n) (Fin n) ℂ → (E →L[ℂ] E)), IsSmoothModRep ε p π dπ →
      ∀ T₀ : H →ₗ[ℂ] E, IsGKMap ε σ π dπ T₀ →
        ∃ T : H →ₗ[ℂ] E, (∀ v, IsKFin ε σ v → T v = T₀ v) ∧ IsSmoothGMap ε σ p π T ∧
          (∀ T' : H →ₗ[ℂ] E, (∀ v, IsKFin ε σ v → T' v = T₀ v) → IsSmoothGMap ε σ p π T' →
            ∀ w, SmoothVec (lieSet ε) σ w → T' w = T w) ∧
          IsClosed (T '' {w | SmoothVec (lieSet ε) σ w}) ∧
          ((∃ v, IsKFin ε σ v ∧ T₀ v ≠ 0) →
            ∀ S : List (List (Matrix (Fin n) (Fin n) ℂ)), (∀ l ∈ S, ∀ X ∈ l, X ∈ lieSet ε) →
              ∃ q : Seminorm ℂ E, Continuous q ∧ ∀ w, SmoothVec (lieSet ε) σ w → sobNorm σ S w ≤ q (T w))
end GlobalTheory.Published
end


