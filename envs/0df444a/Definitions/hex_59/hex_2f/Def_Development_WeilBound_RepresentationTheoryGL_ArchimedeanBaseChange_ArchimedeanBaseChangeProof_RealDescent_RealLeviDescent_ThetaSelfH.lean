-- Prove2me | Definitions.hex_59.hex_2f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_ThetaSelfH
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_ThetaSelfH
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T18:14:02.008951+00:00
-- url     : https://prove2.me/theorems/592f71af-c4a1-5628-be78-3b347a045aff
-- title:
--   Theta Self H
-- statement:
--   Definitions and structural lemmas for Theta Self H, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/RealDescent/RealLeviDescent/ThetaSelfH.lean

import Definitions.hex_6e.hex_4a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_FirstSubSecondLeviFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.RgBcC.RealD
open PositivityTheory.RgBcC.Real
def ThetaSelf : Prop :=
  ∀ (n : ℕ) (lam : Fin n → ℤ), Antitone lam → ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (E1 E2 : Fin n → Fin n → Module.End ℂ V), IsPair E1 E2 →
    (∀ m (x : V), gelA E1 m x = GlobalTheory.Dec.gelfVal (infOf lam true) m • x) →
    (∀ m (x : V), gelA (barF E2) m x = GlobalTheory.Dec.gelfVal (infOf lam false) m • x) → Nontrivial V →
    (∀ v w : V, v ≠ 0 → ∃ x ∈ alg E1 E2, x v = w) →
    (∀ x : V, ∃ S : Submodule ℂ V, FiniteDimensional ℂ S ∧ x ∈ S ∧ ∀ a b, ∀ y ∈ S, kF E1 E2 a b y ∈ S) →
      ∃ T : V ≃ₗ[ℂ] V, ∀ a b, T.toLinearMap * E1 a b = E2 a b * T.toLinearMap ∧
        T.toLinearMap * E2 a b = E1 a b * T.toLinearMap
def ThetaSelfH : Prop :=
  ∀ (n : ℕ) (lam : Fin n → ℤ), Antitone lam → ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (E1 E2 : Fin n → Fin n → Module.End ℂ V), IsPair E1 E2 →
    (∀ m (x : V), gelA E1 m x = GlobalTheory.Dec.gelfVal (infOf lam true) m • x) →
    (∀ m (x : V), gelA (barF E2) m x = GlobalTheory.Dec.gelfVal (infOf lam false) m • x) → Nontrivial V →
    (∀ v w : V, v ≠ 0 → ∃ x ∈ alg E1 E2, x v = w) →
    (∀ x : V, ∃ S : Submodule ℂ V, FiniteDimensional ℂ S ∧ x ∈ S ∧ ∀ a b, ∀ y ∈ S, kF E1 E2 a b y ∈ S) →
    (∃ μ ∈ harmSet lam, hwSp E1 E2 μ ≠ ⊥) →
      ∃ T : V ≃ₗ[ℂ] V, ∀ a b, T.toLinearMap * E1 a b = E2 a b * T.toLinearMap ∧
        T.toLinearMap * E2 a b = E1 a b * T.toLinearMap
end PositivityTheory.RgBcC.RealD


