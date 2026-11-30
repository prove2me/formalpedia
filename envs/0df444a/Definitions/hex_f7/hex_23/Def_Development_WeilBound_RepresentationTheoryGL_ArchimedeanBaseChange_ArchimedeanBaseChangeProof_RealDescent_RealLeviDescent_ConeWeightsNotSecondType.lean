-- Prove2me | Definitions.hex_f7.hex_23.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_ConeWeightsNotSecondType
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_ConeWeightsNotSecondType
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T17:59:40.417082+00:00
-- url     : https://prove2.me/theorems/f7236918-70f1-5e55-8481-76a76ba6932c
-- title:
--   Cone Weights Not Second Type
-- statement:
--   Definitions and structural lemmas for Cone Weights Not Second Type, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/RealDescent/RealLeviDescent/ConeWeightsNotSecondType.lean

import Definitions.hex_5f.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_NoSecondTypeWeight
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
def nsq (x : Fin n → ℝ) : ℝ := ∑ a, x a ^ 2
def inCone (lev : Fin n → ℕ) (Q : Fin n → ℝ) : Prop :=
  ∃ c : Fin n → Fin n → ℕ, (∀ a b, c a b ≠ 0 → lev a < lev b) ∧
    ∀ x, Q x = ∑ a, ∑ b, (c a b : ℝ) * ((if x = a then 1 else 0) - (if x = b then 1 else 0))
structure Model (lam : Fin n → ℤ) (lev : Fin n → ℕ) : Type 1 where
  W : Type
  [nacg : NormedAddCommGroup W]
  [ips : InnerProductSpace ℂ W]
  F1 : Fin n → Fin n → Module.End ℂ W
  F2 : Fin n → Fin n → Module.End ℂ W
  f : W
  gl1 : GlRel F1
  gl2 : GlRel F2
  comm : ∀ a b c d, F1 a b * F2 c d = F2 c d * F1 a b
  unitK : ∀ a b (x y : W), ⟪kF F1 F2 a b x, y⟫_ℂ = ⟪x, kF F1 F2 b a y⟫_ℂ
  locFin : ∀ x : W, ∃ S : Submodule ℂ W, FiniteDimensional ℂ S ∧ x ∈ S ∧ ∀ a b, ∀ w ∈ S, kF F1 F2 a b w ∈ S
  ch1 : ∀ m (x : W), gelA F1 m x = GlobalTheory.Dec.gelfVal (infOf lam true) m • x
  ch2 : ∀ m (x : W), gelA (barF F2) m x = GlobalTheory.Dec.gelfVal (infOf lam false) m • x
  hw : f ∈ hwSp F1 F2 (muQ lam lev)
  ne : f ≠ 0
  cone : ∀ (ν : Fin n → ℝ) (x : W), x ∈ hwSp F1 F2 ν → x ≠ 0 → inCone lev (ν - muQ lam lev)
attribute [instance] Model.nacg Model.ips
def N1 : Prop :=
  ∀ (n : ℕ) (lam : Fin n → ℤ), Antitone lam → ∀ lev lev' : Fin n → ℕ, IsLev lam lev → IsLev lam lev' →
    inCone lev (muQ lam lev' - muQ lam lev) → muQ lam lev' = muQ lam lev
def ConeWeightsNotSecondType : Prop :=
  ∀ (n : ℕ) (lam : Fin n → ℤ), Antitone lam → ∀ lev : Fin n → ℕ, IsLev lam lev → ∀ ν : Fin n → ℝ,
    inCone lev (ν - muQ lam lev) → ¬ IsSecondTypeWeight lam lev ν
def ModelEx : Prop := ∀ (n : ℕ) (lam : Fin n → ℤ), Antitone lam → ∀ lev : Fin n → ℕ, IsLev lam lev → Nonempty (Model lam lev)
def AdmLeast : Prop :=
  ∀ (n : ℕ) (lam : Fin n → ℤ), Antitone lam → ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (E1 E2 : Fin n → Fin n → Module.End ℂ V) (σ : Matrix.unitaryGroup (Fin n) ℂ →* (V →ₗ[ℂ] V)) (A : V →ₗ[ℂ] V),
    IsCoreMod (infOf lam) E1 E2 σ A → ∀ lev : Fin n → ℕ, IsLev lam lev → hwSp E1 E2 (muQ lam lev) ≠ ⊥ →
      (∀ lev' : Fin n → ℕ, IsLev lam lev' → hwSp E1 E2 (muQ lam lev') ≠ ⊥ →
        nsq (muQ lam lev + rhoV n) ≤ nsq (muQ lam lev' + rhoV n)) → AdmFor lam lev E1 E2
def KTypeGenerationHighest : Prop :=
  MultFor → ∀ (n : ℕ) (lam : Fin n → ℤ), Antitone lam → ∀ lev : Fin n → ℕ, IsLev lam lev →
    ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (E1 E2 : Fin n → Fin n → Module.End ℂ V),
      IsPair E1 E2 → AdmFor lam lev E1 E2 → ∀ (M : Model lam lev), (∀ ν, IsSecondTypeWeight lam lev ν → hwSp M.F1 M.F2 ν = ⊥) →
      ∀ v : V, v ∈ hwSp E1 E2 (muQ lam lev) → v ≠ 0 → ∀ (ν : Fin n → ℝ) (x : V), x ∈ hwSp E1 E2 ν → x ≠ 0 →
        (∃ a ∈ alg E1 E2, a v = x) → inCone lev (ν - muQ lam lev)
end PositivityTheory.RgBcC.RealD


