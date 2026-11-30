-- Prove2me | Definitions.hex_43.hex_f3.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IrreducibleCoverForms
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IrreducibleCoverForms
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T11:40:48.477267+00:00
-- url     : https://prove2.me/theorems/43f328d5-9e1c-4900-811f-d7a385e074c7
-- title:
--   Irreducible Cover Forms
-- statement:
--   Definitions and structural lemmas for Irreducible Cover Forms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IrreducibleCoverForms.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
@[reducible] noncomputable def UpperTheory.Reformulated.B.StronglyIrreducibleFreeRatios.gm :
    {G R : Type} → [inst : Group G] → [inst_1 : CommRing R] → {n : ℕ} → (G →* GL (Fin n) R) → G → Matrix (Fin n) (Fin n) R :=
    fun {G R : Type} [Group G] [CommRing R] {n : ℕ} (r : G →* GL (Fin n) R) (g : G) ↦
      (↑((r : G → GL (Fin n) R) g) : Matrix (Fin n) (Fin n) R)
noncomputable def UpperTheory.Reformulated.B.StronglyIrreducibleFreeRatios.StrongIrr :
    {G κ : Type} → [inst : Group G] → [inst_1 : Field κ] → {n : ℕ} → (G →* GL (Fin n) κ) → Prop :=
    fun {G κ : Type} [Group G] [Field κ] {n : ℕ} (r : G →* GL (Fin n) κ) ↦
      ∀ (W : Submodule κ (Fin n → κ)) (S : Subgroup G),
        S.FiniteIndex → (∀ (g : G), g ∈ S ↔ ∀ v ∈ W, (UpperTheory.Reformulated.B.StronglyIrreducibleFreeRatios.gm r g).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤
noncomputable def UpperTheory.Reformulated.B.StronglyIrreducibleFreeRatios.FreeRatios :
    {κ ι : Type} → [inst : Field κ] → (ι → κˣ) → Prop :=
    fun {κ ι : Type} [Field κ] (α : ι → κˣ) ↦ ∀ (i j : ι), i ≠ j → ∀ (m : ℕ), (0 : ℕ) < m → α i ^ m ≠ α j ^ m
noncomputable def UpperTheory.Reformulated.B.StronglyIrreducibleFreeRatios.Full :
    {κ : Type} → [inst : Field κ] → {n : ℕ} → GL (Fin n) κ → Prop :=
    fun {κ : Type} [Field κ] {n : ℕ} (b : GL (Fin n) κ) ↦
      ∀ (i j : Fin n), (↑b : Matrix (Fin n) (Fin n) κ) i j ≠ (0 : κ) ∧ (↑b⁻¹ : Matrix (Fin n) (Fin n) κ) i j ≠ (0 : κ)
noncomputable def UpperTheory.Reformulated.B.StronglyIrreducibleFreeRatios.FullEx :
    Prop :=
    ∀ (G κ : Type) [inst : Group G] [inst_1 : Field κ] (n : ℕ) (r : G →* GL (Fin n) κ),
      UpperTheory.Reformulated.B.StronglyIrreducibleFreeRatios.StrongIrr r →
        ∀ (u : G) (α : Fin n → κˣ),
          UpperTheory.Reformulated.B.StronglyIrreducibleFreeRatios.FreeRatios α →
            (UpperTheory.Reformulated.B.StronglyIrreducibleFreeRatios.gm r u = Matrix.diagonal fun (i : Fin n) ↦ (↑(α i) : κ)) →
              ∃ (b : G), UpperTheory.Reformulated.B.StronglyIrreducibleFreeRatios.Full ((r : G → GL (Fin n) κ) b)
namespace UpperTheory.Reformulated.B.StronglyIrreducibleFreeRatios
open Pointwise
def Irr {G E : Type} (κ : Type) [Field κ] [AddCommGroup E] [Module κ E]
    (φ : G → E) (A : Set G) : Prop :=
  (∃ W : Submodule κ E, ∀ g, g ∈ A ↔ φ g ∈ W) ∧
    ∀ T : Set (Submodule κ E), T.Finite → (∀ g ∈ A, ∃ B ∈ T, φ g ∈ B) → ∃ B ∈ T, ∀ g ∈ A, φ g ∈ B
end UpperTheory.Reformulated.B.StronglyIrreducibleFreeRatios


