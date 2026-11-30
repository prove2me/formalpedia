-- Prove2me | Definitions.hex_b0.hex_11.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormalizedMatrixSpan
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormalizedMatrixSpan
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:54:59.493879+00:00
-- url     : https://prove2.me/theorems/b0119821-23c8-4a21-ad49-22804596e755
-- title:
--   Normalized Matrix Span
-- statement:
--   Definitions and structural lemmas for Normalized Matrix Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/NormalizedMatrixSpan.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
@[reducible] noncomputable def UpperTheory.Reformulated.B.NormalizedMatrixSpan.Mat :
    Type → ℕ → Type :=
    fun (C : Type) (N : ℕ) ↦ Matrix (Fin N) (Fin N) C
noncomputable def UpperTheory.Reformulated.B.NormalizedMatrixSpan.Normd :
    {C : Type} →
      [inst : Field C] →
        {N : ℕ} → {Γ : Type} → [inst_1 : Group Γ] → (Γ →* GL (Fin N) C) → Subalgebra C (UpperTheory.Reformulated.B.NormalizedMatrixSpan.Mat C N) → Prop :=
    fun {C : Type} [Field C] {N : ℕ} {Γ : Type} [Group Γ] (ρ : Γ →* GL (Fin N) C)
        (A : Subalgebra C (UpperTheory.Reformulated.B.NormalizedMatrixSpan.Mat C N)) ↦
      ∀ (g : Γ),
        ∀ a ∈ A,
          (↑((ρ : Γ → GL (Fin N) C) g) : Matrix (Fin N) (Fin N) C) * a *
              (↑((ρ : Γ → GL (Fin N) C) g⁻¹) : Matrix (Fin N) (Fin N) C) ∈
            A
noncomputable def UpperTheory.Reformulated.B.NormalizedMatrixSpan.gens :
    {Γ C : Type} →
      [inst : Group Γ] →
        [inst_1 : Field C] →
          {N : ℕ} → (Γ →* GL (Fin N) C) → Subalgebra C (UpperTheory.Reformulated.B.NormalizedMatrixSpan.Mat C N) → Set (UpperTheory.Reformulated.B.NormalizedMatrixSpan.Mat C N) :=
    fun {Γ C : Type} [Group Γ] [Field C] {N : ℕ} (ρ : Γ →* GL (Fin N) C) (A : Subalgebra C (UpperTheory.Reformulated.B.NormalizedMatrixSpan.Mat C N)) ↦
      {x : UpperTheory.Reformulated.B.NormalizedMatrixSpan.Mat C N | ∃ a ∈ A, ∃ (g : Γ), x = a * (↑((ρ : Γ → GL (Fin N) C) g) : Matrix (Fin N) (Fin N) C)}


