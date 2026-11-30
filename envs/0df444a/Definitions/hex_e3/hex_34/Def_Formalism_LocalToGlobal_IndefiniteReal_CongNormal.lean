-- Prove2me | Definitions.hex_e3.hex_34.Def_Formalism_LocalToGlobal_IndefiniteReal_CongNormal
-- name    : Formalism_LocalToGlobal_IndefiniteReal_CongNormal
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T15:51:53.378467+00:00
-- url     : https://prove2.me/theorems/e334df20-7a36-532d-ab92-2e42bc64a2df
-- title:
--   Cong Normal
-- statement:
--   Definitions and structural lemmas for Cong Normal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CongNormal.lean

import Definitions.hex_0a.hex_9b.Def_Formalism_LocalToGlobal_IndefiniteReal_PrincipalLevelFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
namespace Formalism.IndefR.principalLevelFrame
section SS
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable (L n) in

def CongNormal : Prop :=
  ∀ (N : ℕ) (u κ : Formalism.AUTREP.GAf L n), u ∈ ReciprocityTheory.Aut.Umax L n → Formalism.L2.NG.Cong L n N κ →
    Formalism.L2.NG.Cong L n N (u * κ * u⁻¹)
def fixN (ρ : Formalism.AUTREP.GAf L n →* Module.End ℂ A) (N : ℕ) : Submodule ℂ A where
  carrier := {a | ∀ κ, Formalism.L2.NG.Cong L n N κ → ρ κ a = a}
  zero_mem' := fun κ _ => map_zero _
  add_mem' := fun ha hb κ hκ => by rw [map_add, ha κ hκ, hb κ hκ]
  smul_mem' := fun c a ha κ hκ => by rw [map_smul, ha κ hκ]
structure UAdm (ρ : Formalism.AUTREP.GAf L n →* Module.End ℂ A) (B : A →ₗ⋆[ℂ] A →ₗ[ℂ] ℂ) : Prop where
  smooth : ∀ a, ∃ N : ℕ, 0 < N ∧ a ∈ fixN ρ N
  adm : ∀ N : ℕ, 0 < N → FiniteDimensional ℂ (fixN ρ N)
  herm : ∀ x y, B y x = star (B x y)
  pos : ∀ x, x ≠ 0 → 0 < (B x x).re
  inv : ∀ g x y, B (ρ g x) (ρ g y) = B x y
def IsEqvA (ρ : Formalism.AUTREP.GAf L n →* Module.End ℂ A) (π : Formalism.L2.NG.FinTyp L n) (Φ : π.S →ₗ[ℂ] A) : Prop :=
  ∀ (h : Formalism.AUTREP.GAf L n) (f : π.S), Φ ⟨Formalism.L2.NG.rt L n h f, π.stable h f f.2⟩ = ρ h (Φ f)
def isotA (ρ : Formalism.AUTREP.GAf L n →* Module.End ℂ A) (π : Formalism.L2.NG.FinTyp L n) : Submodule ℂ A :=
  ⨆ (Φ : π.S →ₗ[ℂ] A) (_ : IsEqvA ρ π Φ), LinearMap.range Φ
def SpanIsotA (ρ : Formalism.AUTREP.GAf L n →* Module.End ℂ A) : Prop :=
  ∀ a : A, a ∈ ⨆ π : Formalism.L2.NG.FinTyp L n, isotA ρ π
def OrthIsotA (ρ : Formalism.AUTREP.GAf L n →* Module.End ℂ A) (B : A →ₗ⋆[ℂ] A →ₗ[ℂ] ℂ) : Prop :=
  ∀ π π' : Formalism.L2.NG.FinTyp L n, ¬ π.Iso π' → ∀ x ∈ isotA ρ π, ∀ y ∈ isotA ρ π', B x y = 0
end SS
end Formalism.IndefR.principalLevelFrame


