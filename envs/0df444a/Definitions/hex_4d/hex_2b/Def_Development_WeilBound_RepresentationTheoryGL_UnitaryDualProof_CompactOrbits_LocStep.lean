-- Prove2me | Definitions.hex_4d.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_LocStep
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_LocStep
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T07:17:43.899163+00:00
-- url     : https://prove2.me/theorems/4d2b5af8-d848-5980-afe0-0ee0c97ef687
-- title:
--   Loc Step
-- statement:
--   Definitions and structural lemmas for Loc Step, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/LocStep.lean

import Mathlib
import Definitions.hex_8f.hex_c9.Def_GroundTheory_AutomorphicForms_WhittakerLSpace
import Definitions.hex_a0.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_BernsteinExponentBounds_IsInvForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker
namespace PositivityTheory.RgUd.T
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
abbrev Sp (k : Type) [Field k] (n : ℕ) : Type := Matrix (Fin n) (Fin n) k × (Fin n → k)
def Bz (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) : Set (Matrix (Fin n) (Fin n) k) := {x | ∀ a ∈ Z, a * x = x * a}
def Gz (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) : Set (GL (Fin n) k) := {g | ∀ a ∈ Z, a * g.val = g.val * a}
def act (g : GL (Fin n) k) (p : Sp k n) : Sp k n := (g.val * p.1 * g⁻¹.val, g.val *ᵥ p.2)
def CR (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) : Prop := (∀ a ∈ Z, ∀ b ∈ Z, a * b = b * a) ∧ IsReduced Z
def Supp (ξ : (Sp k n → ℂ) →ₗ[ℂ] ℂ) (C : Set (Sp k n)) : Prop :=
  ∀ f ∈ supportedIn (Set.univ : Set (Sp k n)), (∀ p ∈ C, f p = 0) → ξ f = 0
def Inv (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (ξ : (Sp k n → ℂ) →ₗ[ℂ] ℂ) : Prop :=
  ∀ g ∈ Gz Z, ∀ f ∈ supportedIn (Set.univ : Set (Sp k n)), ξ (fun p => f (act g p)) = ξ f
def Kills (ξ : (Sp k n → ℂ) →ₗ[ℂ] ℂ) (U : Set (Sp k n)) : Prop := ∀ f ∈ supportedIn U, ξ f = 0
def Van (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) : Prop :=
  ∀ ξ : (Sp k n → ℂ) →ₗ[ℂ] ℂ, Supp ξ (Bz Z ×ˢ Set.univ) → Inv Z ξ → Kills ξ {p | p.2 ≠ 0}
def ZN (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) : Set (Matrix (Fin n) (Fin n) k) := {x | ∃ c ∈ Z, IsNilpotent (x - c)}
def pZ (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (x : Matrix (Fin n) (Fin n) k) :
    Fin (2 * n + 1) × Fin (Module.finrank k Z) → k :=
  fun ij => trace (((Module.finBasis k Z ij.2 : Z) : Matrix (Fin n) (Fin n) k) * x ^ (ij.1 : ℕ))
def adj (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (s : Matrix (Fin n) (Fin n) k) : Subalgebra k (Matrix (Fin n) (Fin n) k) :=
  Algebra.adjoin k (insert s (Z : Set (Matrix (Fin n) (Fin n) k)))
def Dich : Prop :=
  ∀ (n : ℕ) (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)), CR Z → ∀ y,
    (∃ c ∈ Z, ∀ x ∈ Bz Z, pZ Z x = y → IsNilpotent (x - c)) ∨
    ∃ s ∈ Bz Z, s ∉ Z ∧ Module.End.IsSemisimple (Matrix.toLin' s) ∧ ∀ x ∈ Bz Z, pZ Z x = y →
      ∃ g ∈ Gz Z, IsNilpotent (g.val * x * g⁻¹.val - s) ∧ Commute (g.val * x * g⁻¹.val) s
def Adj : Prop :=
  ∀ (n : ℕ) (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)), CR Z → ∀ s ∈ Bz Z, s ∉ Z → Module.End.IsSemisimple (Matrix.toLin' s) →
    CR (adj Z s) ∧
      Module.finrank k (Subalgebra.centralizer k (adj Z s : Set (Matrix (Fin n) (Fin n) k))) <
        Module.finrank k (Subalgebra.centralizer k (Z : Set (Matrix (Fin n) (Fin n) k)))
def LocStep : Prop :=
  ∀ (n : ℕ) (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)), CR Z → ∀ ξ : (Sp k n → ℂ) →ₗ[ℂ] ℂ,
    Supp ξ (Bz Z ×ˢ Set.univ) → Inv Z ξ →
    (∀ y, (∃ c ∈ Z, ∀ x ∈ Bz Z, pZ Z x = y → IsNilpotent (x - c)) ∨
      ∀ ξ' : (Sp k n → ℂ) →ₗ[ℂ] ℂ, Supp ξ' ((Bz Z ∩ pZ Z ⁻¹' {y}) ×ˢ Set.univ) → Inv Z ξ' → Kills ξ' {p | p.2 ≠ 0}) →
    Kills ξ ({p | p.2 ≠ 0} ∩ {p | p.1 ∉ ZN Z})
def DescA : Prop :=
  ∀ (n : ℕ) (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)), CR Z → ∀ s ∈ Bz Z, s ∉ Z → Module.End.IsSemisimple (Matrix.toLin' s) →
    Van (adj Z s) → ∀ y, (∀ x ∈ Bz Z, pZ Z x = y →
      ∃ g ∈ Gz Z, IsNilpotent (g.val * x * g⁻¹.val - s) ∧ Commute (g.val * x * g⁻¹.val) s) →
    ∀ ξ : (Sp k n → ℂ) →ₗ[ℂ] ℂ, Supp ξ ((Bz Z ∩ pZ Z ⁻¹' {y}) ×ˢ Set.univ) → Inv Z ξ → Kills ξ {p | p.2 ≠ 0}
def NilpB : Prop :=
  ∀ (n : ℕ) (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)), CR Z →
    (∀ ξ : (Sp k n → ℂ) →ₗ[ℂ] ℂ, Supp ξ (Bz Z ×ˢ Set.univ) → Inv Z ξ → Kills ξ ({p | p.2 ≠ 0} ∩ {p | p.1 ∉ ZN Z})) →
    Van Z
end PositivityTheory.RgUd.T


