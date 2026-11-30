-- Prove2me | Definitions.hex_ec.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T17:43:14.029633+00:00
-- url     : https://prove2.me/theorems/ec3e58fd-1efe-5a29-b78b-68466a067038
-- title:
--   Highest Vectors Regular Line
-- statement:
--   Definitions and structural lemmas for Highest Vectors Regular Line, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/RealDescent/RealLeviDescent/HighestVectorsRegularLine.lean

import Definitions.hex_29.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_IsCoreMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset GlobalTheory.OpTrace GlobalTheory.AutomorphicL2Unitary
open scoped InnerProductSpace ComplexConjugate
namespace PositivityTheory.RgBcC.RealD
open PositivityTheory.RgTw (Mat G th IsThetaOp)
open PositivityTheory.RgBcC.Real
def TrPass : Prop :=
  ∀ (n : ℕ) (lam : Fin n → ℤ) (E : KMod n) (T : E.V →L[ℂ] E.V), IsLefK lam E T →
    ∀ [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure] (U : Type) [NormedAddCommGroup U]
      [InnerProductSpace ℂ U] [CompleteSpace U] (π : G n →* (U →L[ℂ] U)) (A : U →L[ℂ] U), IsUnitaryRep π →
      IsTopIrreducible π → IsThetaOp n π A → A * A = 1 → HasInf π (infOf lam) →
      ∀ k val (T' : ℝ), IsMult μ E k val T' →
        HasTrace (repOp π μ (phiOf E T k) ∘L A) (val (infOf lam) * trInv π E A T)
def Bridge : Prop :=
  ∀ (n : ℕ) (lam : Fin n → ℤ) (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    (π : G n →* (U →L[ℂ] U)) (A : U →L[ℂ] U), IsUnitaryRep π → IsTopIrreducible π → IsThetaOp n π A → A * A = 1 →
    HasInf π (infOf lam) → ∀ (E : KMod n) (T : E.V →L[ℂ] E.V), (∀ k, T * E.ρ k = E.ρ k * T) →
      ∃ (V : Submodule ℂ U) (E1 E2 : Fin n → Fin n → Module.End ℂ V)
        (σ : Matrix.unitaryGroup (Fin n) ℂ →* (V →ₗ[ℂ] V)) (A' : V →ₗ[ℂ] V),
        IsCoreMod (infOf lam) E1 E2 σ A' ∧ FiniteDimensional ℂ (invA σ E) ∧ (invSp π E ≠ ⊥ → invA σ E ≠ ⊥) ∧
          trInv π E A T = trOn (invA σ E) (flipA E A' T)
def Core : Prop :=
  ∀ (n : ℕ) (lam : Fin n → ℤ), StrictAnti lam → ∀ (E : KMod n) (T : E.V →L[ℂ] E.V), IsLefK lam E T →
    ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (E1 E2 : Fin n → Fin n → Module.End ℂ V)
      (σ : Matrix.unitaryGroup (Fin n) ℂ →* (V →ₗ[ℂ] V)) (A : V →ₗ[ℂ] V), IsCoreMod (infOf lam) E1 E2 σ A →
      FiniteDimensional ℂ (invA σ E) → invA σ E ≠ ⊥ →
        ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ trOn (invA σ E) (flipA E A T) = s * 2 ^ n
def CountK : Prop :=
  ∀ (n : ℕ) (lam : Fin n → ℤ), StrictAnti lam → ∀ (E : KMod n) (T : E.V →L[ℂ] E.V), IsLefK lam E T →
    ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (E1 E2 : Fin n → Fin n → Module.End ℂ V)
      (σ : Matrix.unitaryGroup (Fin n) ℂ →* (V →ₗ[ℂ] V)) (A : V →ₗ[ℂ] V), IsCoreMod (infOf lam) E1 E2 σ A →
      FiniteDimensional ℂ (invA σ E) →
        (∀ x ∈ hwSp E1 E2 (m0 lam), A x ∈ hwSp E1 E2 (m0 lam)) ∧ FiniteDimensional ℂ (hwSp E1 E2 (m0 lam)) ∧
          (invA σ E ≠ ⊥ → hwSp E1 E2 (m0 lam) ≠ ⊥) ∧
          trOn (invA σ E) (flipA E A T) = 2 ^ n * trOn (hwSp E1 E2 (m0 lam)) A
def HighestVectorsRegularLine : Prop :=
  ∀ (n : ℕ) (lam : Fin n → ℤ), StrictAnti lam → ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (E1 E2 : Fin n → Fin n → Module.End ℂ V) (σ : Matrix.unitaryGroup (Fin n) ℂ →* (V →ₗ[ℂ] V)) (A : V →ₗ[ℂ] V),
    IsCoreMod (infOf lam) E1 E2 σ A → ∀ v w : V, v ∈ hwSp E1 E2 (m0 lam) → w ∈ hwSp E1 E2 (m0 lam) → v ≠ 0 →
      ∃ c : ℂ, w = c • v
def SignOne : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (S : Submodule ℂ V) (A : V →ₗ[ℂ] V), A * A = 1 → (∀ x ∈ S, A x ∈ S) →
    Module.finrank ℂ S = 1 → ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ trOn S A = s
def CoreG : Prop :=
  ∀ (n : ℕ) (lam : Fin n → ℤ), Antitone lam → ∀ (E : KMod n) (T : E.V →L[ℂ] E.V), IsLefK lam E T →
    ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (E1 E2 : Fin n → Fin n → Module.End ℂ V)
      (σ : Matrix.unitaryGroup (Fin n) ℂ →* (V →ₗ[ℂ] V)) (A : V →ₗ[ℂ] V), IsCoreMod (infOf lam) E1 E2 σ A →
      FiniteDimensional ℂ (invA σ E) → invA σ E ≠ ⊥ →
        ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ trOn (invA σ E) (flipA E A T) = s * 2 ^ n
def CountG : Prop :=
  ∀ (n : ℕ) (lam : Fin n → ℤ), Antitone lam → ∀ (E : KMod n) (T : E.V →L[ℂ] E.V), IsLefK lam E T →
    ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (E1 E2 : Fin n → Fin n → Module.End ℂ V)
      (σ : Matrix.unitaryGroup (Fin n) ℂ →* (V →ₗ[ℂ] V)) (A : V →ₗ[ℂ] V), IsCoreMod (infOf lam) E1 E2 σ A →
      FiniteDimensional ℂ (invA σ E) →
        (∀ μ ∈ harmSet lam, (∀ x ∈ hwSp E1 E2 μ, A x ∈ hwSp E1 E2 μ) ∧ FiniteDimensional ℂ (hwSp E1 E2 μ)) ∧
          (invA σ E ≠ ⊥ → ∃ μ ∈ harmSet lam, hwSp E1 E2 μ ≠ ⊥) ∧
          trOn (invA σ E) (flipA E A T) = 2 ^ n * ∑ μ ∈ harmSet lam, trOn (hwSp E1 E2 μ) A
def MultG : Prop :=
  ∀ (n : ℕ) (lam : Fin n → ℤ), Antitone lam → ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (E1 E2 : Fin n → Fin n → Module.End ℂ V) (σ : Matrix.unitaryGroup (Fin n) ℂ →* (V →ₗ[ℂ] V)) (A : V →ₗ[ℂ] V),
    IsCoreMod (infOf lam) E1 E2 σ A → ∃ μ₀ ∈ harmSet lam, (∀ μ ∈ harmSet lam, μ ≠ μ₀ → hwSp E1 E2 μ = ⊥) ∧
      ∀ v w : V, v ∈ hwSp E1 E2 μ₀ → w ∈ hwSp E1 E2 μ₀ → v ≠ 0 → ∃ c : ℂ, w = c • v
end PositivityTheory.RgBcC.RealD


