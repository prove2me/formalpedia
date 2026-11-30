-- Prove2me | Definitions.hex_5f.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_NoSecondTypeWeight
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_NoSecondTypeWeight
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T17:51:06.331723+00:00
-- url     : https://prove2.me/theorems/5fd5a970-8bb6-5b5f-ad9a-22c5bc67bb16
-- title:
--   No Second Type Weight
-- statement:
--   Definitions and structural lemmas for No Second Type Weight, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/RealDescent/RealLeviDescent/NoSecondTypeWeight.lean

import Definitions.hex_ec.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
namespace PositivityTheory.RgBcC.RealD
open PositivityTheory.RgBcC.Real
open Formalism.REAL (GlRel)
variable {n : ℕ}
def wtB (B : Finset (Fin n × Fin n)) : Fin n → ℝ := fun c =>
  ((B.filter fun p => p.1 = c).card : ℝ) - ((B.filter fun p => p.2 = c).card : ℝ)
def IsSecondTypeWeight (lam : Fin n → ℤ) (lev : Fin n → ℕ) (ν : Fin n → ℝ) : Prop :=
  ∃ B : Finset (Fin n × Fin n), B.Nonempty ∧ (∀ p ∈ B, lev p.1 < lev p.2) ∧ StrictAnti (ν + rhoV n) ∧
    ∃ w : Equiv.Perm (Fin n), ν + rhoV n = (muQ lam lev + rhoV n - wtB B) ∘ w
structure AdmFor {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (lam : Fin n → ℤ) (lev : Fin n → ℕ)
    (E1 E2 : Fin n → Fin n → Module.End ℂ V) : Prop where
  gl1 : GlRel E1
  gl2 : GlRel E2
  comm : ∀ a b c d, E1 a b * E2 c d = E2 c d * E1 a b
  unitK : ∀ a b (x y : V), ⟪kF E1 E2 a b x, y⟫_ℂ = ⟪x, kF E1 E2 b a y⟫_ℂ
  locFin : ∀ x : V, ∃ S : Submodule ℂ V, FiniteDimensional ℂ S ∧ x ∈ S ∧ ∀ a b, ∀ w ∈ S, kF E1 E2 a b w ∈ S
  ch1 : ∀ m (x : V), gelA E1 m x = GlobalTheory.Dec.gelfVal (infOf lam true) m • x
  ch2 : ∀ m (x : V), gelA (barF E2) m x = GlobalTheory.Dec.gelfVal (infOf lam false) m • x
  no_second_type_weight : ∀ ν, IsSecondTypeWeight lam lev ν → hwSp E1 E2 ν = ⊥
def MultFor : Prop :=
  ∀ (n : ℕ) (lam : Fin n → ℤ), Antitone lam → ∀ lev : Fin n → ℕ, IsLev lam lev →
    ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (E1 E2 : Fin n → Fin n → Module.End ℂ V),
      AdmFor lam lev E1 E2 → ∀ v w : V, v ∈ hwSp E1 E2 (muQ lam lev) → w ∈ hwSp E1 E2 (muQ lam lev) → v ≠ 0 →
        (∃ x ∈ alg E1 E2, x v = w) → ∃ c : ℂ, w = c • v
end PositivityTheory.RgBcC.RealD


